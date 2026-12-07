module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rembert Daems, Manfred Opper, Guillaume
   Crevecoeur, Tolga Birdal, "Efficient Training of Neural SDEs Using Stochastic Optimal
   Control", arXiv:2505.17150 (v1), https://arxiv.org/abs/2505.17150, DOI:
   https://doi.org/10.14428/esann/2025.es2025-182. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Kernel.DensityFilter
public import PaperLib.Probability.MonteCarlo.Leapfrog.Hamiltonian
public import Mathlib.Probability.HasLaw
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Optimal Posterior Control Term for a Linear Prior SDE

This module formalizes the general linear-Gaussian optimal control results of Section 3.1
(Equation 3 and Proposition 2, Equations 4–6) of Rembert Daems, Manfred Opper, Guillaume
Crevecoeur, and Tolga Birdal, *Efficient Training of Neural SDEs Using Stochastic Optimal
Control* (`arXiv:2505.17150v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_17150.hjbeExactControl`, `hjbeExactControl_apply`,
  `hjbeExactControl_stateIndependent`: exact posterior control from the transformed HJBE
  (Equation 3).
- `Papers.arxiv_2505_17150.gaussianMarginalLikelihood_eq_multivariateGaussianPDFReal`,
  `integral_multivariateGaussian_obsLikelihood_eq`,
  `integral_obsLikelihood_eq_of_hasLaw_multivariateGaussian`: Gaussian marginalization identities
  (Equation 6) for positive-definite density products and arbitrary positive-semidefinite prior
  covariances $\mathbf{C} \succeq 0$ with $\boldsymbol{\Sigma}_0 \succ 0$.
- `Papers.arxiv_2505_17150.log_multivariateGaussianPDFReal_eq`,
  `hasFDerivAt_log_multivariateGaussianPDFReal_comp`,
  `hasGradientAt_log_multivariateGaussianPDFReal_comp`,
  `gradient_log_multivariateGaussianPDFReal_comp`: Fréchet derivative and gradient of the log
  Gaussian marginal likelihood.
- `Papers.arxiv_2505_17150.linearOptimalControlCLM`, `linearOptimalControlCLM_apply`,
  `linearOptimalControlMatrix`, `linearOptimalControlMatrix_apply`,
  `adjoint_toEuclideanLin_apply`: operator and matrix Jacobian forms of the closed-form optimal
  control formula (Equation 5).
- `Papers.arxiv_2505_17150.hjbeExactControl_gaussian_eq_linearOptimalControl`,
  `hjbeExactControl_gaussian_clm_eq`, `hjbeExactControl_gaussian_matrix_eq`,
  `hjbeExactControl_hasLaw_gaussian_matrix_eq`: Proposition 2 (Equations 4–6) for any
  $\mathbf{C} \succeq 0$ and $\boldsymbol{\Sigma}_0 \succ 0$.
- `Papers.arxiv_2505_17150.exists_counterexample_zeroMean_obsLikelihood_hjbe`: counterexample
  to the literal mean-zero observation likelihood
  $\mathcal{N}(\mathbf{O}; 0, \boldsymbol{\Sigma}_0)$ in `main.tex:182`.

## Source correspondence

- `main.tex`:
  - Equation (3): `hjbeExactControl`, `hjbeExactControl_apply`,
    `hjbeExactControl_stateIndependent`.
  - Proposition 2 (Equations 4–6):
    `gaussianMarginalLikelihood_eq_multivariateGaussianPDFReal`,
    `integral_multivariateGaussian_obsLikelihood_eq`,
    `integral_obsLikelihood_eq_of_hasLaw_multivariateGaussian`,
    `log_multivariateGaussianPDFReal_eq`,
    `hasFDerivAt_log_multivariateGaussianPDFReal_comp`,
    `hasGradientAt_log_multivariateGaussianPDFReal_comp`,
    `gradient_log_multivariateGaussianPDFReal_comp`,
    `linearOptimalControlCLM`, `linearOptimalControlMatrix`,
    `hjbeExactControl_gaussian_eq_linearOptimalControl`,
    `hjbeExactControl_gaussian_clm_eq`, `hjbeExactControl_gaussian_matrix_eq`,
    `hjbeExactControl_hasLaw_gaussian_matrix_eq`.
  - Formalization Note 2 (`main.tex:182`): `exists_counterexample_zeroMean_obsLikelihood_hjbe`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real Filter Set InnerProductSpace
open TauCeti.Probability (multivariateGaussianPDFReal multivariateGaussianPDF
  multivariateGaussianPDFReal_def multivariateGaussianPDF_def multivariateGaussianPDFReal_pos
  multivariateGaussianPDFReal_nonneg measurable_multivariateGaussianPDFReal
  multivariateGaussian_eq_withDensity multivariateGaussian_conv_multivariateGaussian)
open scoped NNReal ENNReal Topology Matrix RealInnerProductSpace

namespace Papers.arxiv_2505_17150

/-! ### 1. Exact HJBE Posterior Control Term -/

section HJBEExactControl

variable {D B : Type*} [Fintype D] [DecidableEq D]

/-- Exact posterior control from the transformed Hamilton–Jacobi–Bellman equation:
given diffusion matrix `σ_θ : EuclideanSpace ℝ D → ℝ≥0 → Matrix D B ℝ` and prior conditional
observation likelihood functional $V(x, t)$, the optimal control term is
$$u(x, t) = \sigma_\theta(x, t)^\top \nabla_x \log V(x, t).$$ -/
def hjbeExactControl (σ_θ : EuclideanSpace ℝ D → ℝ≥0 → Matrix D B ℝ)
    (V : EuclideanSpace ℝ D → ℝ≥0 → ℝ) (x : EuclideanSpace ℝ D) (t : ℝ≥0) :
    EuclideanSpace ℝ B :=
  (σ_θ x t)ᵀ.toEuclideanLin (gradient (fun y ↦ Real.log (V y t)) x)

@[simp]
theorem hjbeExactControl_apply (σ_θ : EuclideanSpace ℝ D → ℝ≥0 → Matrix D B ℝ)
    (V : EuclideanSpace ℝ D → ℝ≥0 → ℝ) (x : EuclideanSpace ℝ D) (t : ℝ≥0) :
    hjbeExactControl σ_θ V x t =
      (σ_θ x t)ᵀ.toEuclideanLin (gradient (fun y ↦ Real.log (V y t)) x) := by
  rw [hjbeExactControl]

/-- State-independent diffusion specialization of `hjbeExactControl`: when `σ_θ(x, t) = σ(t)`,
$u(x, t) = \sigma(t)^\top \nabla_x \log V(x, t)$. -/
theorem hjbeExactControl_stateIndependent (σ : ℝ≥0 → Matrix D B ℝ)
    (V : EuclideanSpace ℝ D → ℝ≥0 → ℝ) (x : EuclideanSpace ℝ D) (t : ℝ≥0) :
    hjbeExactControl (fun _ s ↦ σ s) V x t =
      (σ t)ᵀ.toEuclideanLin (gradient (fun y ↦ Real.log (V y t)) x) := by
  rw [hjbeExactControl_apply]

end HJBEExactControl

/-! ### 2. Gaussian Marginalization and Closed-Form Linear-Gaussian Optimal Control -/

section Proposition2LinearGaussianControl

variable {D B ι : Type*}

private lemma continuous_multivariateGaussianPDFReal_uncurry [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) :
    Continuous fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      multivariateGaussianPDFReal p.1 S p.2 := by
  have hfun : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      multivariateGaussianPDFReal p.1 S p.2) =
      fun p ↦ (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-1 / 2 : ℝ) *
        Real.exp (-⟪p.2 - p.1, S⁻¹.toEuclideanLin.toContinuousLinearMap (p.2 - p.1)⟫ / 2) := by
    ext p
    rw [multivariateGaussianPDFReal_def]
    rfl
  rw [hfun]
  have hdiff : Continuous fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p.2 - p.1 :=
    continuous_snd.sub continuous_fst
  have hlin : Continuous fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      S⁻¹.toEuclideanLin.toContinuousLinearMap (p.2 - p.1) :=
    S⁻¹.toEuclideanLin.toContinuousLinearMap.continuous.comp hdiff
  exact continuous_const.mul (Real.continuous_exp.comp (((hdiff.inner hlin).neg).div_const 2))

private lemma multivariateGaussianPDFReal_le_const [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (m x : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal m S x ≤
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-1 / 2 : ℝ) := by
  rw [multivariateGaussianPDFReal_def]
  have hquad : 0 ≤ ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
      dotProduct_comm]
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hS.inv.posSemidef).2 (x - m).ofLp
  have hexp : Real.exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  have hcoeff : 0 ≤ (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-1 / 2 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hS.det_pos.le _)
  calc
    (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-1 / 2 : ℝ) *
        Real.exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2)
      ≤ (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-1 / 2 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hexp hcoeff
    _ = (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-1 / 2 : ℝ) := mul_one _

private lemma multivariateGaussianPDFReal_eq_zero_sub [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal m S x = multivariateGaussianPDFReal 0 S (x - m) := by
  simp only [multivariateGaussianPDFReal_def, sub_zero]

private lemma conv_multivariateGaussian_eq_withDensity_lintegral [Fintype ι] [DecidableEq ι]
    {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef)
    (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ] :
    μ ∗ multivariateGaussian 0 S₀ =
      volume.withDensity (fun z ↦ ∫⁻ X_T, multivariateGaussianPDF X_T S₀ z ∂μ) := by
  have hcont_joint : Continuous fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      multivariateGaussianPDFReal p.1 S₀ p.2 :=
    continuous_multivariateGaussianPDFReal_uncurry S₀
  have hpdf0_meas : Measurable (multivariateGaussianPDF 0 S₀) := by
    rw [multivariateGaussianPDF_def 0 S₀]
    exact (measurable_multivariateGaussianPDFReal 0 S₀).ennreal_ofReal
  have hpdf_joint_meas : Measurable fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      multivariateGaussianPDF p.1 S₀ p.2 := by
    have hfun : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        multivariateGaussianPDF p.1 S₀ p.2) =
        fun p ↦ ENNReal.ofReal (multivariateGaussianPDFReal p.1 S₀ p.2) := by
      ext p; exact congrArg (· p.2) (multivariateGaussianPDF_def p.1 S₀)
    rw [hfun]
    exact hcont_joint.measurable.ennreal_ofReal
  ext s hs
  rw [withDensity_apply _ hs]
  have hind_meas : Measurable (s.indicator (1 : EuclideanSpace ℝ ι → ℝ≥0∞)) :=
    measurable_const.indicator hs
  have hjoint_meas : Measurable fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      multivariateGaussianPDF p.1 S₀ p.2 *
        s.indicator (1 : EuclideanSpace ℝ ι → ℝ≥0∞) p.2 :=
    hpdf_joint_meas.mul (hind_meas.comp measurable_snd)
  have hconv_step1 : (μ ∗ multivariateGaussian 0 S₀) s =
      ∫⁻ X_T, ∫⁻ y, s.indicator (1 : EuclideanSpace ℝ ι → ℝ≥0∞) (X_T + y)
        ∂(multivariateGaussian 0 S₀) ∂μ := by
    rw [← lintegral_indicator_one hs]
    exact Measure.lintegral_conv hind_meas
  rw [hconv_step1]
  have hinner : ∀ X_T : EuclideanSpace ℝ ι,
      (∫⁻ y, s.indicator (1 : EuclideanSpace ℝ ι → ℝ≥0∞) (X_T + y)
          ∂(multivariateGaussian 0 S₀)) =
        ∫⁻ z, multivariateGaussianPDF X_T S₀ z *
          s.indicator (1 : EuclideanSpace ℝ ι → ℝ≥0∞) z ∂volume := by
    intro X_T
    have hshift_meas : Measurable fun y : EuclideanSpace ℝ ι ↦
        s.indicator (1 : EuclideanSpace ℝ ι → ℝ≥0∞) (X_T + y) :=
      hind_meas.comp (measurable_const.add measurable_id)
    rw [multivariateGaussian_eq_withDensity hS₀ 0,
      lintegral_withDensity_eq_lintegral_mul _ hpdf0_meas hshift_meas]
    simp only [Pi.mul_apply]
    rw [← lintegral_sub_right_eq_self
      (fun y ↦ multivariateGaussianPDF 0 S₀ y * s.indicator 1 (X_T + y)) X_T]
    refine lintegral_congr fun z ↦ ?_
    rw [add_sub_cancel]
    have hpdf_shift : multivariateGaussianPDF 0 S₀ (z - X_T) =
        multivariateGaussianPDF X_T S₀ z := by
      rw [multivariateGaussianPDF_def, multivariateGaussianPDF_def]
      exact congrArg ENNReal.ofReal (multivariateGaussianPDFReal_eq_zero_sub X_T S₀ z).symm
    rw [hpdf_shift]
  simp_rw [hinner]
  rw [lintegral_lintegral_swap hjoint_meas.aemeasurable]
  have hpull : ∀ z : EuclideanSpace ℝ ι,
      (∫⁻ X_T, multivariateGaussianPDF X_T S₀ z *
          s.indicator (1 : EuclideanSpace ℝ ι → ℝ≥0∞) z ∂μ) =
        s.indicator (fun z ↦ ∫⁻ X_T, multivariateGaussianPDF X_T S₀ z ∂μ) z := by
    intro z
    have hz_meas : Measurable fun X_T : EuclideanSpace ℝ ι ↦
        multivariateGaussianPDF X_T S₀ z :=
      hpdf_joint_meas.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_mul_const _ hz_meas]
    by_cases hz : z ∈ s <;> simp [hz]
  simp_rw [hpull]
  rw [lintegral_indicator hs]

/-- Gaussian marginalization identity as a measure expectation for arbitrary positive-semidefinite
prior covariance: when $\mathbf{C} \succeq 0$ and $\boldsymbol{\Sigma}_0 \succ 0$, the expectation
of the Gaussian observation likelihood
$\mathbf{X} \mapsto \mathcal{N}(\mathbf{O}; \mathbf{X}, \boldsymbol{\Sigma}_0)$ under
`multivariateGaussian m_x C` equals
$\mathcal{N}(\mathbf{O}; \mathbf{m}_x, \mathbf{C} + \boldsymbol{\Sigma}_0)$. -/
theorem integral_multivariateGaussian_obsLikelihood_eq [Fintype ι] [DecidableEq ι]
    {C S₀ : Matrix ι ι ℝ} (hC : C.PosSemidef) (hS₀ : S₀.PosDef)
    (m_x O : EuclideanSpace ℝ ι) :
    (∫ X_T : EuclideanSpace ℝ ι,
        multivariateGaussianPDFReal X_T S₀ O ∂(multivariateGaussian m_x C)) =
      multivariateGaussianPDFReal m_x (C + S₀) O := by
  let μ : Measure (EuclideanSpace ℝ ι) := multivariateGaussian m_x C
  let f : EuclideanSpace ℝ ι → ℝ := fun z ↦ ∫ X_T, multivariateGaussianPDFReal X_T S₀ z ∂μ
  let g : EuclideanSpace ℝ ι → ℝ := multivariateGaussianPDFReal m_x (C + S₀)
  let B : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S₀.det ^ (-1 / 2 : ℝ)
  have hCS : (C + S₀).PosDef := by
    rw [add_comm]
    exact hS₀.add_posSemidef hC
  have hcont_joint : Continuous fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      multivariateGaussianPDFReal p.1 S₀ p.2 :=
    continuous_multivariateGaussianPDFReal_uncurry S₀
  have hcont_g : Continuous g :=
    (continuous_multivariateGaussianPDFReal_uncurry (C + S₀)).comp
      (continuous_const.prodMk continuous_id)
  have hcont_X : ∀ z : EuclideanSpace ℝ ι,
      Continuous fun X_T : EuclideanSpace ℝ ι ↦ multivariateGaussianPDFReal X_T S₀ z :=
    fun z ↦ hcont_joint.comp (continuous_id.prodMk continuous_const)
  have hcont_z : ∀ X_T : EuclideanSpace ℝ ι,
      Continuous fun z : EuclideanSpace ℝ ι ↦ multivariateGaussianPDFReal X_T S₀ z :=
    fun X_T ↦ hcont_joint.comp (continuous_const.prodMk continuous_id)
  have hbound : ∀ z X_T : EuclideanSpace ℝ ι,
      ‖multivariateGaussianPDFReal X_T S₀ z‖ ≤ B := by
    intro z X_T
    rw [Real.norm_of_nonneg (multivariateGaussianPDFReal_nonneg X_T S₀ z)]
    exact multivariateGaussianPDFReal_le_const hS₀ X_T z
  have hcont_f : Continuous f :=
    continuous_of_dominated
      (fun z ↦ (hcont_X z).aestronglyMeasurable)
      (fun z ↦ .of_forall (hbound z))
      (integrable_const B)
      (.of_forall hcont_z)
  have h_ofReal_f : ∀ z : EuclideanSpace ℝ ι,
      ENNReal.ofReal (f z) = ∫⁻ X_T, multivariateGaussianPDF X_T S₀ z ∂μ := by
    intro z
    have hint : Integrable (fun X_T ↦ multivariateGaussianPDFReal X_T S₀ z) μ :=
      (integrable_const B).mono' (hcont_X z).aestronglyMeasurable (.of_forall (hbound z))
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun X_T ↦ multivariateGaussianPDFReal_nonneg X_T S₀ z)]
    refine lintegral_congr fun X_T ↦ ?_
    exact (congrArg (· z) (multivariateGaussianPDF_def X_T S₀)).symm
  have hconv : μ ∗ multivariateGaussian 0 S₀ =
      volume.withDensity (multivariateGaussianPDF m_x (C + S₀)) := by
    have hsum := multivariateGaussian_conv_multivariateGaussian m_x 0 hC hS₀.posSemidef
    rw [add_zero] at hsum
    rw [hsum, multivariateGaussian_eq_withDensity hCS m_x]
  have hdens_eq : volume.withDensity (multivariateGaussianPDF m_x (C + S₀)) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (f z)) := by
    rw [← hconv, conv_multivariateGaussian_eq_withDensity_lintegral hS₀ μ]
    congr 1
    ext z
    exact (h_ofReal_f z).symm
  have hg_lt_top : ∫⁻ z, multivariateGaussianPDF m_x (C + S₀) z ∂volume ≠ ∞ := by
    have h1 : (volume.withDensity (multivariateGaussianPDF m_x (C + S₀))) Set.univ = 1 := by
      rw [← multivariateGaussian_eq_withDensity hCS m_x]
      exact measure_univ
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    rw [h1]
    exact ENNReal.one_ne_top
  have hg_aem : AEMeasurable (multivariateGaussianPDF m_x (C + S₀)) volume := by
    rw [multivariateGaussianPDF_def m_x (C + S₀)]
    exact hcont_g.measurable.ennreal_ofReal.aemeasurable
  have hae_enn : multivariateGaussianPDF m_x (C + S₀) =ᵐ[volume]
      fun z ↦ ENNReal.ofReal (f z) :=
    (withDensity_eq_iff hg_aem
      (hcont_f.measurable.ennreal_ofReal).aemeasurable hg_lt_top).mp hdens_eq
  have hae_real : f =ᵐ[volume] g := by
    filter_upwards [hae_enn] with z hz
    have hgz : 0 ≤ g z := multivariateGaussianPDFReal_nonneg m_x (C + S₀) z
    have hfz : 0 ≤ f z :=
      integral_nonneg fun X_T ↦ multivariateGaussianPDFReal_nonneg X_T S₀ z
    have h_eq : ENNReal.ofReal (g z) = ENNReal.ofReal (f z) :=
      (congrArg (· z) (multivariateGaussianPDF_def m_x (C + S₀))).symm.trans hz
    exact ((ENNReal.ofReal_eq_ofReal_iff hgz hfz).mp h_eq).symm
  exact congr_fun ((Continuous.ae_eq_iff_eq volume hcont_f hcont_g).mp hae_real) O

/-- Gaussian marginalization identity in density-product form:
when $\mathbf{C} \succ 0$ and $\boldsymbol{\Sigma}_0 \succ 0$, integrating the product of the
Gaussian prior density $\mathcal{N}(\mathbf{X}; \mathbf{m}_x, \mathbf{C})$ and the observation
likelihood $\mathcal{N}(\mathbf{O}; \mathbf{X}, \boldsymbol{\Sigma}_0)$ over $\mathbb{R}^M$ yields
$\mathcal{N}(\mathbf{O}; \mathbf{m}_x, \mathbf{C} + \boldsymbol{\Sigma}_0)$. -/
theorem gaussianMarginalLikelihood_eq_multivariateGaussianPDFReal [Fintype ι] [DecidableEq ι]
    {C S₀ : Matrix ι ι ℝ} (hC : C.PosDef) (hS₀ : S₀.PosDef)
    (m_x O : EuclideanSpace ℝ ι) :
    (∫ X_T : EuclideanSpace ℝ ι,
        multivariateGaussianPDFReal X_T S₀ O *
          multivariateGaussianPDFReal m_x C X_T ∂volume) =
      multivariateGaussianPDFReal m_x (C + S₀) O := by
  rw [← integral_multivariateGaussian_obsLikelihood_eq hC.posSemidef hS₀ m_x O]
  let B : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S₀.det ^ (-1 / 2 : ℝ)
  have hcont_S₀ : Continuous fun X_T : EuclideanSpace ℝ ι ↦
      multivariateGaussianPDFReal X_T S₀ O :=
    (continuous_multivariateGaussianPDFReal_uncurry S₀).comp
      (continuous_id.prodMk continuous_const)
  have hcont_C : Continuous fun X_T : EuclideanSpace ℝ ι ↦
      multivariateGaussianPDFReal m_x C X_T :=
    (continuous_multivariateGaussianPDFReal_uncurry C).comp
      (continuous_const.prodMk continuous_id)
  have hbound_S₀ : ∀ X_T : EuclideanSpace ℝ ι,
      multivariateGaussianPDFReal X_T S₀ O ≤ B :=
    fun X_T ↦ multivariateGaussianPDFReal_le_const hS₀ X_T O
  have hint_C : Integrable (multivariateGaussianPDFReal m_x C) volume :=
    PaperLib.ProbabilityTheory.integrable_multivariateGaussianPDFReal m_x hC
  have hint_lhs : Integrable (fun X_T : EuclideanSpace ℝ ι ↦
      multivariateGaussianPDFReal X_T S₀ O * multivariateGaussianPDFReal m_x C X_T) volume := by
    refine (hint_C.const_mul B).mono' (hcont_S₀.mul hcont_C).aestronglyMeasurable (.of_forall ?_)
    intro X_T
    have hnn1 := multivariateGaussianPDFReal_nonneg X_T S₀ O
    have hnn2 := multivariateGaussianPDFReal_nonneg m_x C X_T
    rw [Real.norm_of_nonneg (mul_nonneg hnn1 hnn2)]
    exact mul_le_mul_of_nonneg_right (hbound_S₀ X_T) hnn2
  have hint_rhs : Integrable (fun X_T : EuclideanSpace ℝ ι ↦
      multivariateGaussianPDFReal X_T S₀ O) (multivariateGaussian m_x C) := by
    refine (integrable_const B).mono' hcont_S₀.aestronglyMeasurable (.of_forall ?_)
    intro X_T
    rw [Real.norm_of_nonneg (multivariateGaussianPDFReal_nonneg X_T S₀ O)]
    exact hbound_S₀ X_T
  have hnn_lhs : 0 ≤ ∫ X_T : EuclideanSpace ℝ ι,
      multivariateGaussianPDFReal X_T S₀ O * multivariateGaussianPDFReal m_x C X_T ∂volume :=
    integral_nonneg fun X_T ↦ mul_nonneg (multivariateGaussianPDFReal_nonneg X_T S₀ O)
      (multivariateGaussianPDFReal_nonneg m_x C X_T)
  have hnn_rhs : 0 ≤ ∫ X_T : EuclideanSpace ℝ ι,
      multivariateGaussianPDFReal X_T S₀ O ∂(multivariateGaussian m_x C) :=
    integral_nonneg fun X_T ↦ multivariateGaussianPDFReal_nonneg X_T S₀ O
  refine (ENNReal.ofReal_eq_ofReal_iff hnn_lhs hnn_rhs).mp ?_
  rw [ofReal_integral_eq_lintegral_ofReal hint_lhs (.of_forall fun X_T ↦
      mul_nonneg (multivariateGaussianPDFReal_nonneg X_T S₀ O)
        (multivariateGaussianPDFReal_nonneg m_x C X_T)),
    ofReal_integral_eq_lintegral_ofReal hint_rhs (.of_forall fun X_T ↦
      multivariateGaussianPDFReal_nonneg X_T S₀ O)]
  have hpdfC_meas : Measurable (multivariateGaussianPDF m_x C) := by
    rw [multivariateGaussianPDF_def m_x C]
    exact hcont_C.measurable.ennreal_ofReal
  have hpdfS₀_meas : Measurable fun X_T : EuclideanSpace ℝ ι ↦
      ENNReal.ofReal (multivariateGaussianPDFReal X_T S₀ O) :=
    hcont_S₀.measurable.ennreal_ofReal
  rw [multivariateGaussian_eq_withDensity hC m_x,
    lintegral_withDensity_eq_lintegral_mul _ hpdfC_meas hpdfS₀_meas]
  refine lintegral_congr fun X_T ↦ ?_
  simp only [Pi.mul_apply]
  have hpdfC_eq : multivariateGaussianPDF m_x C X_T =
      ENNReal.ofReal (multivariateGaussianPDFReal m_x C X_T) :=
    congrArg (· X_T) (multivariateGaussianPDF_def m_x C)
  rw [hpdfC_eq, ← ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg m_x C X_T), mul_comm]

/-- Direct random-variable formulation of Gaussian marginalization via `HasLaw`:
if $\mathbf{X}(\mathbf{T})$ has law $\mathcal{N}(\mathbf{m}_x, \mathbf{C})$ under $P$ with
$\mathbf{C} \succeq 0$ and $\boldsymbol{\Sigma}_0 \succ 0$, then
$$\mathbb{E}_P\bigl[\mathcal{N}(\mathbf{O}; \mathbf{X}(\mathbf{T}), \boldsymbol{\Sigma}_0)\bigr]
  = \mathcal{N}(\mathbf{O}; \mathbf{m}_x, \mathbf{C} + \boldsymbol{\Sigma}_0).$$ -/
theorem integral_obsLikelihood_eq_of_hasLaw_multivariateGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]
    {X_vec : Ω → EuclideanSpace ℝ ι} {m_x : EuclideanSpace ℝ ι} {C S₀ : Matrix ι ι ℝ}
    (hX : HasLaw X_vec (multivariateGaussian m_x C) P)
    (hC : C.PosSemidef) (hS₀ : S₀.PosDef) (O : EuclideanSpace ℝ ι) :
    (∫ ω, multivariateGaussianPDFReal (X_vec ω) S₀ O ∂P) =
      multivariateGaussianPDFReal m_x (C + S₀) O := by
  have hcont : Continuous fun X_T : EuclideanSpace ℝ ι ↦ multivariateGaussianPDFReal X_T S₀ O :=
    (continuous_multivariateGaussianPDFReal_uncurry S₀).comp
      (continuous_id.prodMk continuous_const)
  change ∫ ω, ((fun X_T ↦ multivariateGaussianPDFReal X_T S₀ O) ∘ X_vec) ω ∂P = _
  rw [hX.integral_comp hcont.aestronglyMeasurable]
  exact integral_multivariateGaussian_obsLikelihood_eq hC hS₀ m_x O

/-- Explicit log-density expansion of
$\log \mathcal{N}(\mathbf{O}; \mathbf{m}_x, \mathbf{S})$ for $\det \mathbf{S} > 0$. -/
theorem log_multivariateGaussianPDFReal_eq [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hdet : 0 < S.det)
    (m_x O : EuclideanSpace ℝ ι) :
    Real.log (multivariateGaussianPDFReal m_x S O) =
      -((Fintype.card ι : ℝ) / 2) * Real.log (2 * Real.pi) -
        (1 / 2 : ℝ) * Real.log S.det -
        hmcKineticEnergy S (O - m_x) := by
  rw [multivariateGaussianPDFReal_eq_zero_sub m_x S O,
    log_multivariateGaussianPDFReal_zero_eq_hmcGaussianLogDensity hdet (O - m_x),
    hmcGaussianLogDensity_def]

/-- Fréchet derivative of the log Gaussian marginal likelihood with respect to $x$:
for symmetric $\mathbf{S}$ with $\det \mathbf{S} > 0$ and $D_x \mathbf{m}_x = J_x$,
$D_x \log \mathcal{N}(\mathbf{O}; \mathbf{m}_x, \mathbf{S})$ is dual to
$J_x^\dagger \mathbf{S}^{-1}(\mathbf{O} - \mathbf{m}_x)$. -/
theorem hasFDerivAt_log_multivariateGaussianPDFReal_comp [Fintype D] [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS_symm : S.IsSymm) (hdet : 0 < S.det)
    {m_x : EuclideanSpace ℝ D → EuclideanSpace ℝ ι}
    {J_x : EuclideanSpace ℝ D →L[ℝ] EuclideanSpace ℝ ι}
    {x : EuclideanSpace ℝ D} (hm : HasFDerivAt m_x J_x x) (O : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun y ↦ Real.log (multivariateGaussianPDFReal (m_x y) S O))
      (toDual ℝ (EuclideanSpace ℝ D)
        (ContinuousLinearMap.adjoint J_x (S⁻¹.toEuclideanLin (O - m_x x)))) x := by
  have hfun : (fun y ↦ Real.log (multivariateGaussianPDFReal (m_x y) S O)) =
      fun y ↦ (-((Fintype.card ι : ℝ) / 2) * Real.log (2 * Real.pi) -
        (1 / 2 : ℝ) * Real.log S.det) - hmcKineticEnergy S (O - m_x y) := by
    ext y; rw [log_multivariateGaussianPDFReal_eq hdet (m_x y) O]
  rw [hfun]
  have hsub : HasFDerivAt (fun y ↦ O - m_x y) (0 - J_x) x :=
    (hasFDerivAt_const O x).sub hm
  have hkin : HasFDerivAt ((hmcKineticEnergy S) ∘ (fun y ↦ O - m_x y))
      ((toDual ℝ (EuclideanSpace ℝ ι) (S⁻¹.toEuclideanLin (O - m_x x))).comp (0 - J_x)) x :=
    (hasFDerivAt_hmcKineticEnergy hS_symm (O - m_x x)).comp x hsub
  change HasFDerivAt (fun y ↦ hmcKineticEnergy S (O - m_x y))
      ((toDual ℝ (EuclideanSpace ℝ ι) (S⁻¹.toEuclideanLin (O - m_x x))).comp (0 - J_x)) x at hkin
  have hconst_sub := (hasFDerivAt_const
    (-((Fintype.card ι : ℝ) / 2) * Real.log (2 * Real.pi) - (1 / 2 : ℝ) * Real.log S.det) x).sub
    hkin
  refine hconst_sub.congr_fderiv ?_
  ext h
  simp [toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left]

/-- Gradient of the log Gaussian marginal likelihood:
$\nabla_x \log \mathcal{N}(\mathbf{O}; \mathbf{m}_x, \mathbf{S})
  = J_x^\dagger \mathbf{S}^{-1}(\mathbf{O} - \mathbf{m}_x)$. -/
theorem hasGradientAt_log_multivariateGaussianPDFReal_comp [Fintype D] [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS_symm : S.IsSymm) (hdet : 0 < S.det)
    {m_x : EuclideanSpace ℝ D → EuclideanSpace ℝ ι}
    {J_x : EuclideanSpace ℝ D →L[ℝ] EuclideanSpace ℝ ι}
    {x : EuclideanSpace ℝ D} (hm : HasFDerivAt m_x J_x x) (O : EuclideanSpace ℝ ι) :
    HasGradientAt (fun y ↦ Real.log (multivariateGaussianPDFReal (m_x y) S O))
      (ContinuousLinearMap.adjoint J_x (S⁻¹.toEuclideanLin (O - m_x x))) x :=
  hasGradientAt_iff_hasFDerivAt.mpr
    (hasFDerivAt_log_multivariateGaussianPDFReal_comp hS_symm hdet hm O)

/-- Value of `gradient (fun y ↦ Real.log (multivariateGaussianPDFReal (m_x y) S O)) x`. -/
theorem gradient_log_multivariateGaussianPDFReal_comp [Fintype D] [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS_symm : S.IsSymm) (hdet : 0 < S.det)
    {m_x : EuclideanSpace ℝ D → EuclideanSpace ℝ ι}
    {J_x : EuclideanSpace ℝ D →L[ℝ] EuclideanSpace ℝ ι}
    {x : EuclideanSpace ℝ D} (hm : HasFDerivAt m_x J_x x) (O : EuclideanSpace ℝ ι) :
    gradient (fun y ↦ Real.log (multivariateGaussianPDFReal (m_x y) S O)) x =
      ContinuousLinearMap.adjoint J_x (S⁻¹.toEuclideanLin (O - m_x x)) :=
  (hasGradientAt_log_multivariateGaussianPDFReal_comp hS_symm hdet hm O).gradient

/-- Closed-form linear-Gaussian optimal control in operator form:
$u(x, t) = \sigma(t)^\top J_x^\dagger (\mathbf{C} + \boldsymbol{\Sigma}_0)^{-1}
  (\mathbf{O} - \mathbf{m}_x)$. -/
def linearOptimalControlCLM [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]
    (σ : ℝ≥0 → Matrix D B ℝ)
    (m_x : EuclideanSpace ℝ D → EuclideanSpace ℝ ι)
    (J_x : EuclideanSpace ℝ D → EuclideanSpace ℝ D →L[ℝ] EuclideanSpace ℝ ι)
    (C S₀ : Matrix ι ι ℝ) (O : EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ D) (t : ℝ≥0) : EuclideanSpace ℝ B :=
  (σ t)ᵀ.toEuclideanLin
    (ContinuousLinearMap.adjoint (J_x x) ((C + S₀)⁻¹.toEuclideanLin (O - m_x x)))

@[simp]
theorem linearOptimalControlCLM_apply [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]
    (σ : ℝ≥0 → Matrix D B ℝ)
    (m_x : EuclideanSpace ℝ D → EuclideanSpace ℝ ι)
    (J_x : EuclideanSpace ℝ D → EuclideanSpace ℝ D →L[ℝ] EuclideanSpace ℝ ι)
    (C S₀ : Matrix ι ι ℝ) (O : EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ D) (t : ℝ≥0) :
    linearOptimalControlCLM σ m_x J_x C S₀ O x t =
      (σ t)ᵀ.toEuclideanLin
        (ContinuousLinearMap.adjoint (J_x x) ((C + S₀)⁻¹.toEuclideanLin (O - m_x x))) := by
  rw [linearOptimalControlCLM]

/-- Closed-form linear-Gaussian optimal control in matrix Jacobian form:
$u(x, t) = \sigma(t)^\top (\nabla_x \mathbf{m}_x)^\top (\mathbf{C} + \boldsymbol{\Sigma}_0)^{-1}
  (\mathbf{O} - \mathbf{m}_x)$. -/
def linearOptimalControlMatrix [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]
    (σ : ℝ≥0 → Matrix D B ℝ)
    (m_x : EuclideanSpace ℝ D → EuclideanSpace ℝ ι)
    (grad_m_x : EuclideanSpace ℝ D → Matrix ι D ℝ)
    (C S₀ : Matrix ι ι ℝ) (O : EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ D) (t : ℝ≥0) : EuclideanSpace ℝ B :=
  (σ t)ᵀ.toEuclideanLin
    ((grad_m_x x)ᵀ.toEuclideanLin ((C + S₀)⁻¹.toEuclideanLin (O - m_x x)))

@[simp]
theorem linearOptimalControlMatrix_apply [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]
    (σ : ℝ≥0 → Matrix D B ℝ)
    (m_x : EuclideanSpace ℝ D → EuclideanSpace ℝ ι)
    (grad_m_x : EuclideanSpace ℝ D → Matrix ι D ℝ)
    (C S₀ : Matrix ι ι ℝ) (O : EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ D) (t : ℝ≥0) :
    linearOptimalControlMatrix σ m_x grad_m_x C S₀ O x t =
      (σ t)ᵀ.toEuclideanLin
        ((grad_m_x x)ᵀ.toEuclideanLin ((C + S₀)⁻¹.toEuclideanLin (O - m_x x))) := by
  rw [linearOptimalControlMatrix]

/-- For any matrix $A \in \mathbb{R}^{M \times D}$, the Hilbert adjoint of
`A.toEuclideanLin.toContinuousLinearMap` is `Aᵀ.toEuclideanLin`. -/
theorem adjoint_toEuclideanLin_apply [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι D ℝ) (v : EuclideanSpace ℝ ι) :
    ContinuousLinearMap.adjoint A.toEuclideanLin.toContinuousLinearMap v =
      Aᵀ.toEuclideanLin v := by
  apply ext_inner_right ℝ
  intro h
  rw [ContinuousLinearMap.adjoint_inner_left, LinearMap.coe_toContinuousLinearMap',
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    Matrix.ofLp_toLpLin, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.toLin'_apply,
    star_trivial, star_trivial, dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Closed-form optimal control for a marginal Gaussian likelihood in operator form:
for symmetric $\mathbf{C}, \boldsymbol{\Sigma}_0$ with $\det(\mathbf{C} + \boldsymbol{\Sigma}_0)
> 0$ and Fréchet derivative $D_x \mathbf{m}_x = J_x(x)$, the exact HJBE posterior control for
$\mathcal{N}(\mathbf{O}; \mathbf{m}_x, \mathbf{C} + \boldsymbol{\Sigma}_0)$ equals
`linearOptimalControlCLM σ m_x J_x C S₀ O x t`. -/
theorem hjbeExactControl_gaussian_eq_linearOptimalControl
    [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]
    (σ : ℝ≥0 → Matrix D B ℝ)
    {m_x : EuclideanSpace ℝ D → EuclideanSpace ℝ ι}
    {J_x : EuclideanSpace ℝ D → EuclideanSpace ℝ D →L[ℝ] EuclideanSpace ℝ ι}
    {C S₀ : Matrix ι ι ℝ} (hC_symm : C.IsSymm) (hS₀_symm : S₀.IsSymm)
    (hdet : 0 < (C + S₀).det) (O : EuclideanSpace ℝ ι)
    {x : EuclideanSpace ℝ D} (hm : HasFDerivAt m_x (J_x x) x) (t : ℝ≥0) :
    hjbeExactControl (fun _ s ↦ σ s)
        (fun y _ ↦ multivariateGaussianPDFReal (m_x y) (C + S₀) O) x t =
      linearOptimalControlCLM σ m_x J_x C S₀ O x t := by
  rw [hjbeExactControl_stateIndependent,
    gradient_log_multivariateGaussianPDFReal_comp (hC_symm.add hS₀_symm) hdet hm O,
    linearOptimalControlCLM_apply]

/-- Closed-form optimal control for a Gaussian prior expectation in operator Jacobian form:
when $\mathbf{C} \succeq 0$, $\boldsymbol{\Sigma}_0 \succ 0$, and $D_x \mathbf{m}_x = J_x(x)$,
the exact HJBE control for the prior Gaussian expectation satisfies both closed-form identities. -/
theorem hjbeExactControl_gaussian_clm_eq
    [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]
    (σ : ℝ≥0 → Matrix D B ℝ)
    {m_x : EuclideanSpace ℝ D → EuclideanSpace ℝ ι}
    {J_x : EuclideanSpace ℝ D → EuclideanSpace ℝ D →L[ℝ] EuclideanSpace ℝ ι}
    {C S₀ : Matrix ι ι ℝ} (hC : C.PosSemidef) (hS₀ : S₀.PosDef)
    (O : EuclideanSpace ℝ ι) {x : EuclideanSpace ℝ D}
    (hm : HasFDerivAt m_x (J_x x) x) (t : ℝ≥0) :
    hjbeExactControl (fun _ s ↦ σ s)
        (fun y _ ↦ ∫ X_T : EuclideanSpace ℝ ι,
          multivariateGaussianPDFReal X_T S₀ O ∂(multivariateGaussian (m_x y) C)) x t =
      (σ t)ᵀ.toEuclideanLin
        (gradient (fun y ↦ Real.log (multivariateGaussianPDFReal (m_x y) (C + S₀) O)) x) ∧
    (σ t)ᵀ.toEuclideanLin
        (gradient (fun y ↦ Real.log (multivariateGaussianPDFReal (m_x y) (C + S₀) O)) x) =
      linearOptimalControlCLM σ m_x J_x C S₀ O x t := by
  have hCS : (C + S₀).PosDef := by
    rw [add_comm]
    exact hS₀.add_posSemidef hC
  refine ⟨?_, ?_⟩
  · rw [hjbeExactControl_stateIndependent]
    simp_rw [integral_multivariateGaussian_obsLikelihood_eq hC hS₀ _ O]
  · rw [gradient_log_multivariateGaussianPDFReal_comp
      (hC.isHermitian.isSymm.add hS₀.isHermitian.isSymm) hCS.det_pos hm O,
      linearOptimalControlCLM_apply]

/-- Closed-form optimal control for a Gaussian prior expectation in matrix Jacobian form:
when $\mathbf{C} \succeq 0$, $\boldsymbol{\Sigma}_0 \succ 0$, and $x \mapsto \mathbf{m}_x$ has
Jacobian matrix $\nabla_x \mathbf{m}_x$, the exact HJBE control for the prior Gaussian expectation
equals $\sigma(t)^\top (\nabla_x \mathbf{m}_x)^\top (\mathbf{C} + \boldsymbol{\Sigma}_0)^{-1}
(\mathbf{O} - \mathbf{m}_x)$. -/
theorem hjbeExactControl_gaussian_matrix_eq
    [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]
    (σ : ℝ≥0 → Matrix D B ℝ)
    {m_x : EuclideanSpace ℝ D → EuclideanSpace ℝ ι}
    {grad_m_x : EuclideanSpace ℝ D → Matrix ι D ℝ}
    {C S₀ : Matrix ι ι ℝ} (hC : C.PosSemidef) (hS₀ : S₀.PosDef)
    (O : EuclideanSpace ℝ ι) {x : EuclideanSpace ℝ D}
    (hm : HasFDerivAt m_x (grad_m_x x).toEuclideanLin.toContinuousLinearMap x) (t : ℝ≥0) :
    hjbeExactControl (fun _ s ↦ σ s)
        (fun y _ ↦ ∫ X_T : EuclideanSpace ℝ ι,
          multivariateGaussianPDFReal X_T S₀ O ∂(multivariateGaussian (m_x y) C)) x t =
      (σ t)ᵀ.toEuclideanLin
        (gradient (fun y ↦ Real.log (multivariateGaussianPDFReal (m_x y) (C + S₀) O)) x) ∧
    (σ t)ᵀ.toEuclideanLin
        (gradient (fun y ↦ Real.log (multivariateGaussianPDFReal (m_x y) (C + S₀) O)) x) =
      linearOptimalControlMatrix σ m_x grad_m_x C S₀ O x t := by
  have hclm := hjbeExactControl_gaussian_clm_eq σ hC hS₀ O
    (J_x := fun y ↦ (grad_m_x y).toEuclideanLin.toContinuousLinearMap) hm t
  refine ⟨hclm.1, ?_⟩
  rw [hclm.2, linearOptimalControlCLM_apply, adjoint_toEuclideanLin_apply,
    linearOptimalControlMatrix_apply]

/-- Random-variable (`HasLaw`) formulation of Proposition 2 (Equations 4–6):
if for each initial state $y \in \mathbb{R}^D$ the prior observation-time vector
$\mathbf{X}_y(\mathbf{T}) : \Omega \to \mathbb{R}^M$ has law
$\mathcal{N}(\mathbf{m}_x(y), \mathbf{C})$ under $P$ with $\mathbf{C} \succeq 0$ and
$\boldsymbol{\Sigma}_0 \succ 0$, and $D_x \mathbf{m}_x = \nabla_x \mathbf{m}_x$, then the exact
HJBE control of the prior expectation
$V(y, t) = \mathbb{E}_P\bigl[\mathcal{N}(\mathbf{O}; \mathbf{X}_y(\mathbf{T}),
\boldsymbol{\Sigma}_0)\bigr]$ satisfies both closed-form identities (Equations 4–5). -/
theorem hjbeExactControl_hasLaw_gaussian_matrix_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]
    (σ : ℝ≥0 → Matrix D B ℝ)
    {X_vec : EuclideanSpace ℝ D → Ω → EuclideanSpace ℝ ι}
    {m_x : EuclideanSpace ℝ D → EuclideanSpace ℝ ι}
    {grad_m_x : EuclideanSpace ℝ D → Matrix ι D ℝ}
    {C S₀ : Matrix ι ι ℝ}
    (hX : ∀ y, HasLaw (X_vec y) (multivariateGaussian (m_x y) C) P)
    (hC : C.PosSemidef) (hS₀ : S₀.PosDef)
    (O : EuclideanSpace ℝ ι) {x : EuclideanSpace ℝ D}
    (hm : HasFDerivAt m_x (grad_m_x x).toEuclideanLin.toContinuousLinearMap x) (t : ℝ≥0) :
    hjbeExactControl (fun _ s ↦ σ s)
        (fun y _ ↦ ∫ ω, multivariateGaussianPDFReal (X_vec y ω) S₀ O ∂P) x t =
      (σ t)ᵀ.toEuclideanLin
        (gradient (fun y ↦ Real.log (multivariateGaussianPDFReal (m_x y) (C + S₀) O)) x) ∧
    (σ t)ᵀ.toEuclideanLin
        (gradient (fun y ↦ Real.log (multivariateGaussianPDFReal (m_x y) (C + S₀) O)) x) =
      linearOptimalControlMatrix σ m_x grad_m_x C S₀ O x t := by
  have hmain := hjbeExactControl_gaussian_matrix_eq σ hC hS₀ O hm t
  have hfun : (fun (y : EuclideanSpace ℝ D) (_ : ℝ≥0) ↦
        ∫ ω, multivariateGaussianPDFReal (X_vec y ω) S₀ O ∂P) =
      fun y _ ↦ ∫ X_T : EuclideanSpace ℝ ι,
        multivariateGaussianPDFReal X_T S₀ O ∂(multivariateGaussian (m_x y) C) := by
    ext y _
    rw [integral_obsLikelihood_eq_of_hasLaw_multivariateGaussian (hX y) hC hS₀ O,
      integral_multivariateGaussian_obsLikelihood_eq hC hS₀ (m_x y) O]
  rw [hfun]
  exact hmain

end Proposition2LinearGaussianControl

/-! ### 3. Counterexample to the Literal Mean-Zero Observation Likelihood -/

section ZeroMeanObservationCounterexample

/-- Counterexample showing that taking the literal mean-zero observation likelihood
$\mathcal{N}(\mathbf{O}; 0, \boldsymbol{\Sigma}_0)$ (independent of $\mathbf{X}(\mathbf{T})$)
instead of $\mathcal{N}(\mathbf{O}; \mathbf{X}(\mathbf{T}), \boldsymbol{\Sigma}_0)$ violates
both the Gaussian convolution identity and the closed-form HJBE optimal control formula:
for $D = B = M = 1$, $\sigma(t) = 1$, $\mathbf{m}_x(y) = y$, $\mathbf{C} = \boldsymbol{\Sigma}_0
= 1$, $\mathbf{O} = 1$, and $x = 0$, the marginal expectation equals
$\mathcal{N}(\mathbf{O}; 0, \boldsymbol{\Sigma}_0) \ne
\mathcal{N}(\mathbf{O}; \mathbf{m}_x, \mathbf{C} + \boldsymbol{\Sigma}_0)$ and the resulting
HJBE optimal control is $0 \ne \frac{1}{2}$. -/
theorem exists_counterexample_zeroMean_obsLikelihood_hjbe :
    ∃ (σ : ℝ≥0 → Matrix (Fin 1) (Fin 1) ℝ)
      (m_x : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (grad_m_x : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (C S₀ : Matrix (Fin 1) (Fin 1) ℝ)
      (O x : EuclideanSpace ℝ (Fin 1)) (t : ℝ≥0),
      C.PosDef ∧ S₀.PosDef ∧
      HasFDerivAt m_x (grad_m_x x).toEuclideanLin.toContinuousLinearMap x ∧
      (∫ _X_T : EuclideanSpace ℝ (Fin 1),
          multivariateGaussianPDFReal 0 S₀ O ∂(multivariateGaussian (m_x x) C)) =
        multivariateGaussianPDFReal 0 S₀ O ∧
      (∫ _X_T : EuclideanSpace ℝ (Fin 1),
          multivariateGaussianPDFReal 0 S₀ O ∂(multivariateGaussian (m_x x) C)) ≠
        multivariateGaussianPDFReal (m_x x) (C + S₀) O ∧
      hjbeExactControl (fun _ s ↦ σ s)
          (fun y _ ↦ ∫ _X_T : EuclideanSpace ℝ (Fin 1),
            multivariateGaussianPDFReal 0 S₀ O ∂(multivariateGaussian (m_x y) C)) x t = 0 ∧
      hjbeExactControl (fun _ s ↦ σ s)
          (fun y _ ↦ ∫ _X_T : EuclideanSpace ℝ (Fin 1),
            multivariateGaussianPDFReal 0 S₀ O ∂(multivariateGaussian (m_x y) C)) x t ≠
        linearOptimalControlMatrix σ m_x grad_m_x C S₀ O x t := by
  let σ : ℝ≥0 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let m_x : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
  let grad_m_x : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let C : Matrix (Fin 1) (Fin 1) ℝ := 1
  let S₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let O : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let x : EuclideanSpace ℝ (Fin 1) := 0
  let t : ℝ≥0 := 0
  have hinv2 : (C + S₀ : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ =
      (2 : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i; fin_cases j
    simp [C, S₀, Matrix.mul_apply]
    norm_num
  have hzero : hjbeExactControl (fun _ s ↦ σ s)
      (fun y _ ↦ ∫ _X_T : EuclideanSpace ℝ (Fin 1),
        multivariateGaussianPDFReal 0 S₀ O ∂(multivariateGaussian (m_x y) C)) x t = 0 := by
    rw [hjbeExactControl_apply]
    have hconst : (fun y : EuclideanSpace ℝ (Fin 1) ↦
        Real.log (∫ _X_T : EuclideanSpace ℝ (Fin 1),
          multivariateGaussianPDFReal 0 S₀ O ∂(multivariateGaussian (m_x y) C))) =
        fun _ ↦ Real.log (multivariateGaussianPDFReal 0 S₀ O) := by
      ext y; simp [integral_const]
    rw [hconst, (hasGradientAt_const x (Real.log (multivariateGaussianPDFReal 0 S₀ O))).gradient,
      map_zero]
  refine ⟨σ, m_x, grad_m_x, C, S₀, O, x, t, Matrix.PosDef.one, Matrix.PosDef.one, ?_, ?_, ?_,
    hzero, ?_⟩
  · have hid : (grad_m_x x).toEuclideanLin.toContinuousLinearMap =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
      ext v i; simp [grad_m_x]
    rw [hid]
    exact hasFDerivAt_id x
  · simp [integral_const]
  · rw [integral_const, probReal_univ, one_smul]
    intro heq
    have hdet1 : (S₀ : Matrix (Fin 1) (Fin 1) ℝ).det = 1 := by simp [S₀]
    have hdet2 : (C + S₀ : Matrix (Fin 1) (Fin 1) ℝ).det = 2 := by
      simp [C, S₀]; norm_num
    have hinv1 : (S₀ : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 1 := by simp [S₀]
    have hinner1 : ⟪O - 0, S₀⁻¹.toEuclideanLin (O - 0)⟫ = 1 := by
      rw [sub_zero, hinv1, EuclideanSpace.inner_eq_star_dotProduct]
      simp [O, dotProduct]
    have hinner2 : ⟪O - 0, (C + S₀)⁻¹.toEuclideanLin (O - 0)⟫ = (1 / 2 : ℝ) := by
      rw [sub_zero, hinv2, EuclideanSpace.inner_eq_star_dotProduct]
      simp [O, dotProduct]
    rw [multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def] at heq
    dsimp [m_x, x] at heq
    rw [hdet1, hdet2, hinner1, hinner2] at heq
    have hpi_ne : (2 * Real.pi) ^ (-(Fintype.card (Fin 1) : ℝ) / 2) ≠ 0 := by positivity
    have h1 : Real.exp (-1 / 2) = (2 : ℝ) ^ (-1 / 2 : ℝ) * Real.exp (-1 / 4) := by
      have hmul := mul_left_cancel₀ hpi_ne (by simpa only [mul_assoc] using heq)
      have hdiv : -(1 / 2 : ℝ) / 2 = -1 / 4 := by norm_num
      rw [hdiv, one_rpow, one_mul] at hmul
      exact hmul
    have h2 : Real.exp (-1 / 2) ^ 2 = ((2 : ℝ) ^ (-1 / 2 : ℝ) * Real.exp (-1 / 4)) ^ 2 := by
      rw [h1]
    have hpow2 : ((2 : ℝ) ^ (-1 / 2 : ℝ)) ^ 2 = (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hexp_eq : Real.exp (1 / 2) = 2 := by
      rw [mul_pow, hpow2, ← Real.exp_nat_mul, ← Real.exp_nat_mul] at h2
      have h2' : Real.exp (-1) = (1 / 2 : ℝ) * Real.exp (-1 / 2) := by
        have harg1 : ((2 : ℕ) : ℝ) * (-1 / 2 : ℝ) = -1 := by norm_num
        have harg2 : ((2 : ℕ) : ℝ) * (-1 / 4 : ℝ) = -1 / 2 := by norm_num
        rw [harg1, harg2] at h2
        exact h2
      have hmul := congrArg (Real.exp 1 * ·) h2'
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      have hrhs : Real.exp 1 * ((1 / 2 : ℝ) * Real.exp (-1 / 2)) =
          (1 / 2 : ℝ) * Real.exp (1 / 2) := by
        calc
          Real.exp 1 * ((1 / 2 : ℝ) * Real.exp (-1 / 2))
            = (1 / 2 : ℝ) * (Real.exp 1 * Real.exp (-1 / 2)) := by ring
          _ = (1 / 2 : ℝ) * Real.exp (1 + -1 / 2) := by rw [Real.exp_add]
          _ = (1 / 2 : ℝ) * Real.exp (1 / 2) := by norm_num
      rw [hrhs] at hmul
      linarith
    have hexp1 : Real.exp 1 = 4 := by
      calc
        Real.exp 1 = Real.exp (1 / 2 + 1 / 2) := by norm_num
        _ = Real.exp (1 / 2) * Real.exp (1 / 2) := Real.exp_add _ _
        _ = 4 := by rw [hexp_eq]; norm_num
    have hlt := Real.exp_one_lt_d9
    linarith
  · rw [hzero]
    intro heq
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) heq
    simp [linearOptimalControlMatrix_apply, σ, grad_m_x, m_x, x, O, hinv2] at hcoord

end ZeroMeanObservationCounterexample

end Papers.arxiv_2505_17150
