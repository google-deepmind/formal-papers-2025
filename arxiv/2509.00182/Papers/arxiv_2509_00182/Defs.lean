module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uwe D. Hanebeck, "Newton-Flow Particle
   Filters based on Generalized Cramér Distance", arXiv:2509.00182 (v2),
   https://arxiv.org/abs/2509.00182. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Core Definitions for Newton-Flow Particle Filters

Canonical definitions for Uwe D. Hanebeck, *Newton-Flow Particle Filters based on Generalized
Cramér Distance* (`arXiv:2509.00182v2`):

- **Section 2 (`ProbForm.tex`)**: Continuous Bayesian measurement update (`normConst`,
  `posteriorDensity`), Dirac Mixture Densities (`DiracMixture`) as finite convex combinations of
  Dirac measures on `EuclideanSpace ℝ (Fin N)`, and the one-shot Bayesian update for Dirac
  mixtures (`unnormPosteriorWeight`, `normPosteriorWeight`, `bayesPosteriorDM`).
- **Section 3 (`Homotopy.tex`)**: Homotopy continuation progressive likelihoods
  (`IsProgressiveLikelihood`, `powerProgressiveLikelihood`, `generalizedPowerLikelihood`,
  `gaussianProgressiveLikelihood`).
- **Section 5 & Appendix (`DistanceMeasure.tex`, `Appendix.tex`)**: Generalized Cramér distance
  kernel `cramerKernel`, gradient vector field `cramerKernelGrad`, Hessian matrix
  `cramerKernelHess`, generalized Cramér distance `generalizedCramerDist` and `√D` form
  `generalizedCramerDistSqrt`, block gradient `cramerGradBlock`, and block Hessian
  `cramerHessMatrix`.
-/

namespace Papers.arxiv_2509_00182

open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory

public section

/-! ### Section 2: Bayesian Filter Step for Continuous and Dirac Mixture Densities -/

/-- Normalization constant `c_e = ∫ f_p(x) * f_L(x) dμ(x)` for the continuous Bayesian filter
step (`ProbForm.tex`, Eq. `Eq_NormConst`). -/
@[expose] noncomputable def normConst {N : ℕ} [MeasurableSpace (EuclideanSpace ℝ (Fin N))]
    (μ : Measure (EuclideanSpace ℝ (Fin N)))
    (f_p f_L : EuclideanSpace ℝ (Fin N) → ℝ) : ℝ :=
  ∫ x, f_p x * f_L x ∂μ

theorem normConst_def {N : ℕ} [MeasurableSpace (EuclideanSpace ℝ (Fin N))]
    (μ : Measure (EuclideanSpace ℝ (Fin N)))
    (f_p f_L : EuclideanSpace ℝ (Fin N) → ℝ) :
    normConst μ f_p f_L = ∫ x, f_p x * f_L x ∂μ := rfl

/-- Exact continuous Bayesian posterior density `f_e(x) = (1 / c_e) * f_p(x) * f_L(x)`
(`ProbForm.tex`, Eq. `Eq_FilterStepContinuous`). -/
@[expose] noncomputable def posteriorDensity {N : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin N))]
    (μ : Measure (EuclideanSpace ℝ (Fin N)))
    (f_p f_L : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (normConst μ f_p f_L)⁻¹ * (f_p x * f_L x)

@[simp]
theorem posteriorDensity_apply {N : ℕ} [MeasurableSpace (EuclideanSpace ℝ (Fin N))]
    (μ : Measure (EuclideanSpace ℝ (Fin N)))
    (f_p f_L : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    posteriorDensity μ f_p f_L x = (normConst μ f_p f_L)⁻¹ * (f_p x * f_L x) := rfl

/-- Normalization property `∫ f_e(x) dμ(x) = 1` of the continuous Bayesian posterior density
(`ProbForm.tex`, line 123). -/
theorem integral_posteriorDensity_eq_one {N : ℕ} [MeasurableSpace (EuclideanSpace ℝ (Fin N))]
    (μ : Measure (EuclideanSpace ℝ (Fin N)))
    {f_p f_L : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc : normConst μ f_p f_L ≠ 0) :
    ∫ x, posteriorDensity μ f_p f_L x ∂μ = 1 := by
  simp only [posteriorDensity_apply]
  rw [integral_const_mul, ← normConst_def]
  exact inv_mul_cancel₀ hc

/-- A Dirac Mixture Density (DMD) with `L` components on `ℝ^N`, consisting of strictly positive
normalized weights `w_i > 0`, `∑ i, w_i = 1`, and sample locations `x_i ∈ ℝ^N`
(`ProbForm.tex`, Eq. `Eq_PriorDM`). -/
@[ext]
structure DiracMixture (N L : ℕ) where
  /-- Component weights `w_i > 0`. -/
  weights : Fin L → ℝ
  /-- Component sample locations `x_i ∈ ℝ^N`. -/
  locations : Fin L → EuclideanSpace ℝ (Fin N)
  /-- Positivity of every component weight. -/
  weights_pos : ∀ i, 0 < weights i
  /-- Normalization of the weights to total mass `1`. -/
  weights_sum : ∑ i, weights i = 1

/-- Canonical representation of a `DiracMixture N L` as a finite weighted sum of Dirac measures
on `EuclideanSpace ℝ (Fin N)` (`ProbForm.tex`, Eq. `Eq_PriorDM`). -/
@[expose] noncomputable def DiracMixture.toMeasure {N L : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin N))] (dm : DiracMixture N L) :
    Measure (EuclideanSpace ℝ (Fin N)) :=
  ∑ i : Fin L, ENNReal.ofReal (dm.weights i) • Measure.dirac (dm.locations i)

theorem DiracMixture.toMeasure_def {N L : ℕ} [MeasurableSpace (EuclideanSpace ℝ (Fin N))]
    (dm : DiracMixture N L) :
    dm.toMeasure =
      ∑ i : Fin L, ENNReal.ofReal (dm.weights i) • Measure.dirac (dm.locations i) :=
  rfl

/-- Every `DiracMixture` defines a probability measure on `EuclideanSpace ℝ (Fin N)`. -/
theorem DiracMixture.isProbabilityMeasure {N L : ℕ} [MeasurableSpace (EuclideanSpace ℝ (Fin N))]
    (dm : DiracMixture N L) :
    IsProbabilityMeasure dm.toMeasure := by
  refine ⟨?_⟩
  simp only [DiracMixture.toMeasure_def, sum_apply, smul_apply, measure_univ, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => le_of_lt (dm.weights_pos i)), dm.weights_sum,
    ENNReal.ofReal_one]

/-- Unnormalized one-shot posterior weight `w̄_{e,i} = w_{p,i} * f_L(x_{p,i})` for a Dirac mixture
(`ProbForm.tex`, Eq. `Eq_OneShotPosteriorDM`). -/
@[expose] def unnormPosteriorWeight {N L : ℕ} (f_p : DiracMixture N L)
    (f_L : EuclideanSpace ℝ (Fin N) → ℝ) (i : Fin L) : ℝ :=
  f_p.weights i * f_L (f_p.locations i)

@[simp]
theorem unnormPosteriorWeight_apply {N L : ℕ} (f_p : DiracMixture N L)
    (f_L : EuclideanSpace ℝ (Fin N) → ℝ) (i : Fin L) :
    unnormPosteriorWeight f_p f_L i = f_p.weights i * f_L (f_p.locations i) := rfl

/-- Normalized one-shot posterior weight `w̃_{e,i} = w̄_{e,i} / ∑_j w̄_{e,j}`
(`ProbForm.tex`, Eq. (223)). -/
@[expose] noncomputable def normPosteriorWeight {N L : ℕ} (f_p : DiracMixture N L)
    (f_L : EuclideanSpace ℝ (Fin N) → ℝ) (i : Fin L) : ℝ :=
  unnormPosteriorWeight f_p f_L i / ∑ j : Fin L, unnormPosteriorWeight f_p f_L j

@[simp]
theorem normPosteriorWeight_apply {N L : ℕ} (f_p : DiracMixture N L)
    (f_L : EuclideanSpace ℝ (Fin N) → ℝ) (i : Fin L) :
    normPosteriorWeight f_p f_L i =
      unnormPosteriorWeight f_p f_L i / ∑ j : Fin L, unnormPosteriorWeight f_p f_L j := rfl

theorem sum_unnormPosteriorWeight_pos {N L : ℕ} [Nonempty (Fin L)]
    (f_p : DiracMixture N L) {f_L : EuclideanSpace ℝ (Fin N) → ℝ}
    (hL : ∀ i, 0 < f_L (f_p.locations i)) :
    0 < ∑ j : Fin L, unnormPosteriorWeight f_p f_L j := by
  refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
  exact mul_pos (f_p.weights_pos i) (hL i)

theorem normPosteriorWeight_pos {N L : ℕ} [Nonempty (Fin L)]
    (f_p : DiracMixture N L) {f_L : EuclideanSpace ℝ (Fin N) → ℝ}
    (hL : ∀ i, 0 < f_L (f_p.locations i)) (i : Fin L) :
    0 < normPosteriorWeight f_p f_L i :=
  div_pos (mul_pos (f_p.weights_pos i) (hL i)) (sum_unnormPosteriorWeight_pos f_p hL)

theorem sum_normPosteriorWeight_eq_one {N L : ℕ} [Nonempty (Fin L)]
    (f_p : DiracMixture N L) {f_L : EuclideanSpace ℝ (Fin N) → ℝ}
    (hL : ∀ i, 0 < f_L (f_p.locations i)) :
    ∑ i : Fin L, normPosteriorWeight f_p f_L i = 1 := by
  simp only [normPosteriorWeight_apply, ← Finset.sum_div]
  exact div_self (ne_of_gt (sum_unnormPosteriorWeight_pos f_p hL))

/-- Exact one-shot Bayesian posterior Dirac mixture
`f̃_e(x) = ∑_i w̃_{e,i} δ(x - x̃_{e,i})` with unchanged locations `x̃_{e,i} = x_{p,i}`
(`ProbForm.tex`, Eq. `Eq_ExactPosteriorDM`). -/
@[expose] noncomputable def bayesPosteriorDM {N L : ℕ} [Nonempty (Fin L)]
    (f_p : DiracMixture N L) {f_L : EuclideanSpace ℝ (Fin N) → ℝ}
    (hL : ∀ i, 0 < f_L (f_p.locations i)) : DiracMixture N L where
  weights := normPosteriorWeight f_p f_L
  locations := f_p.locations
  weights_pos := normPosteriorWeight_pos f_p hL
  weights_sum := sum_normPosteriorWeight_eq_one f_p hL

@[simp]
theorem bayesPosteriorDM_locations {N L : ℕ} [Nonempty (Fin L)]
    (f_p : DiracMixture N L) {f_L : EuclideanSpace ℝ (Fin N) → ℝ}
    (hL : ∀ i, 0 < f_L (f_p.locations i)) :
    (bayesPosteriorDM f_p hL).locations = f_p.locations := rfl

@[simp]
theorem bayesPosteriorDM_weights {N L : ℕ} [Nonempty (Fin L)]
    (f_p : DiracMixture N L) {f_L : EuclideanSpace ℝ (Fin N) → ℝ}
    (hL : ∀ i, 0 < f_L (f_p.locations i)) :
    (bayesPosteriorDM f_p hL).weights = normPosteriorWeight f_p f_L := rfl

/-- When the prior Dirac mixture has equal weights `w_{p,i} = 1 / L`, the normalized posterior
weights simplify to `w̃_{e,i} = f_L(x_{p,i}) / ∑_j f_L(x_{p,j})`
(`DistanceMeasure.tex`, Eq. `Eq_normalizedWeightfromLikelihood`). -/
theorem normPosteriorWeight_of_uniform {N L : ℕ}
    (f_p : DiracMixture N L) (f_L : EuclideanSpace ℝ (Fin N) → ℝ)
    (hunif : ∀ i, f_p.weights i = 1 / (L : ℝ)) (hL : (L : ℝ) ≠ 0) (i : Fin L) :
    normPosteriorWeight f_p f_L i =
      f_L (f_p.locations i) / ∑ j : Fin L, f_L (f_p.locations j) := by
  have hf_p : ∀ j, f_p.weights j = 1 / (L : ℝ) := hunif
  simp only [normPosteriorWeight_apply, unnormPosteriorWeight_apply, hf_p, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (one_div_ne_zero hL)

/-! ### Section 3: Homotopy Continuation Progressive Likelihoods -/

/-- A homotopy-parametrized likelihood `f_L(x, γ)` interpolates between the uninformative constant
likelihood `1` at `γ = 0` and the original likelihood `f_L(x)` at `γ = 1`
(`Homotopy.tex`, Eq. (22)). -/
@[expose] def IsProgressiveLikelihood {N : ℕ}
    (f_L : EuclideanSpace ℝ (Fin N) → ℝ)
    (f_L_prog : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) : Prop :=
  (∀ x, f_L_prog x 0 = 1) ∧ (∀ x, f_L_prog x 1 = f_L x)

theorem isProgressiveLikelihood_iff {N : ℕ}
    (f_L : EuclideanSpace ℝ (Fin N) → ℝ)
    (f_L_prog : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) :
    IsProgressiveLikelihood f_L f_L_prog ↔
      (∀ x, f_L_prog x 0 = 1) ∧ (∀ x, f_L_prog x 1 = f_L x) := Iff.rfl

/-- Simple power progression schedule `f_L(x, γ) = (f_L(x)) ^ γ` (`Homotopy.tex`, Eq. (53)). -/
@[expose] noncomputable def powerProgressiveLikelihood {N : ℕ}
    (f_L : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) (γ : ℝ) : ℝ :=
  (f_L x) ^ γ

@[simp]
theorem powerProgressiveLikelihood_apply {N : ℕ}
    (f_L : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) (γ : ℝ) :
    powerProgressiveLikelihood f_L x γ = (f_L x) ^ γ := rfl

/-- Generalized nonlinear power progression schedule `f_L(x, γ) = (f_L(x)) ^ g(γ)`
(`Homotopy.tex`, Eq. (64)). -/
@[expose] noncomputable def generalizedPowerLikelihood {N : ℕ}
    (f_L : EuclideanSpace ℝ (Fin N) → ℝ) (g : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (γ : ℝ) : ℝ :=
  (f_L x) ^ (g γ)

@[simp]
theorem generalizedPowerLikelihood_apply {N : ℕ}
    (f_L : EuclideanSpace ℝ (Fin N) → ℝ) (g : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (γ : ℝ) :
    generalizedPowerLikelihood f_L g x γ = (f_L x) ^ (g γ) := rfl

/-- Additive zero-mean Gaussian measurement likelihood under linear progression `g(γ) = γ`
(`Homotopy.tex`, Eq. (91)):
`f_L(x, γ) = exp(-γ * (1/2) * (y - h(x))ᵀ C_v⁻¹ (y - h(x)))`. -/
@[expose] noncomputable def gaussianProgressiveLikelihood {N M : ℕ}
    (h : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (C_inv : Matrix (Fin M) (Fin M) ℝ)
    (y : EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin N)) (γ : ℝ) : ℝ :=
  Real.exp (-γ * (1 / 2) * inner ℝ (y - h x) (Matrix.toEuclideanLin C_inv (y - h x)))

@[simp]
theorem gaussianProgressiveLikelihood_apply {N M : ℕ}
    (h : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (C_inv : Matrix (Fin M) (Fin M) ℝ)
    (y : EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin N)) (γ : ℝ) :
    gaussianProgressiveLikelihood h C_inv y x γ =
      Real.exp (-γ * (1 / 2) * inner ℝ (y - h x) (Matrix.toEuclideanLin C_inv (y - h x))) := rfl

/-! ### Section 5 & Appendix: Generalized Cramér Distance, Gradient, and Hessian -/

/-- Regularized generalized Cramér distance kernel `𝒟(d) = ‖d‖² * log(d_min² + ‖d‖²)`
(`Appendix.tex`, Eq. (86)). -/
@[expose] noncomputable def cramerKernel {N : ℕ} (d_min : ℝ)
    (d : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ‖d‖ ^ 2 * Real.log (d_min ^ 2 + ‖d‖ ^ 2)

@[simp]
theorem cramerKernel_apply {N : ℕ} (d_min : ℝ) (d : EuclideanSpace ℝ (Fin N)) :
    cramerKernel d_min d = ‖d‖ ^ 2 * Real.log (d_min ^ 2 + ‖d‖ ^ 2) := rfl

/-- Half-gradient vector field
`𝒢(d) = (‖d‖² / (d_min² + ‖d‖²) + log(d_min² + ‖d‖²)) • d`
(`Appendix.tex`, Eq. (133)), satisfying `∇𝒟(d) = 2 • 𝒢(d)`. -/
@[expose] noncomputable def cramerKernelGrad {N : ℕ} (d_min : ℝ)
    (d : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  (‖d‖ ^ 2 / (d_min ^ 2 + ‖d‖ ^ 2) + Real.log (d_min ^ 2 + ‖d‖ ^ 2)) • d

@[simp]
theorem cramerKernelGrad_apply {N : ℕ} (d_min : ℝ) (d : EuclideanSpace ℝ (Fin N)) :
    cramerKernelGrad d_min d =
      (‖d‖ ^ 2 / (d_min ^ 2 + ‖d‖ ^ 2) + Real.log (d_min ^ 2 + ‖d‖ ^ 2)) • d := rfl

/-- Jacobian / Hessian matrix `ℋ(d) ∈ ℝ^{N × N}` of `𝒢(d)` (`Appendix.tex`, Eq. (187)):
`ℋ(d) = 2 * ((2 d_min² + ‖d‖²) / (d_min² + ‖d‖²)²) • d dᵀ`
`+ (‖d‖² / (d_min² + ‖d‖²) + log(d_min² + ‖d‖²)) I_N`. -/
@[expose] noncomputable def cramerKernelHess {N : ℕ} (d_min : ℝ)
    (d : EuclideanSpace ℝ (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  (2 * ((2 * d_min ^ 2 + ‖d‖ ^ 2) / (d_min ^ 2 + ‖d‖ ^ 2) ^ 2)) •
      Matrix.vecMulVec d.ofLp d.ofLp +
    (‖d‖ ^ 2 / (d_min ^ 2 + ‖d‖ ^ 2) + Real.log (d_min ^ 2 + ‖d‖ ^ 2)) •
      (1 : Matrix (Fin N) (Fin N) ℝ)

theorem cramerKernelHess_def {N : ℕ} (d_min : ℝ) (d : EuclideanSpace ℝ (Fin N)) :
    cramerKernelHess d_min d =
      (2 * ((2 * d_min ^ 2 + ‖d‖ ^ 2) / (d_min ^ 2 + ‖d‖ ^ 2) ^ 2)) •
          Matrix.vecMulVec d.ofLp d.ofLp +
        (‖d‖ ^ 2 / (d_min ^ 2 + ‖d‖ ^ 2) + Real.log (d_min ^ 2 + ‖d‖ ^ 2)) •
          (1 : Matrix (Fin N) (Fin N) ℝ) := rfl

/-- Cross-interaction term `D_{xx̃} = ∑_{i=1}^L ∑_{j=1}^M w_i w̃_j 𝒟(x_i - x̃_j)`
(`Appendix.tex`, Eq. (71)). -/
@[expose] noncomputable def cramerDistCross {N L M : ℕ} (d_min : ℝ)
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N))
    (w_ref : Fin M → ℝ) (x_ref : Fin M → EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ i : Fin L, ∑ j : Fin M, w i * w_ref j * cramerKernel d_min (x i - x_ref j)

theorem cramerDistCross_def {N L M : ℕ} (d_min : ℝ)
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N))
    (w_ref : Fin M → ℝ) (x_ref : Fin M → EuclideanSpace ℝ (Fin N)) :
    cramerDistCross d_min w x w_ref x_ref =
      ∑ i : Fin L, ∑ j : Fin M, w i * w_ref j * cramerKernel d_min (x i - x_ref j) := rfl

/-- Mean-difference penalty term `D_E = ‖∑_{i=1}^L w_i x_i - ∑_{j=1}^M w̃_j x̃_j‖²`
(`Appendix.tex`, Eq. (93)). -/
@[expose] noncomputable def cramerMeanPenalty {N L M : ℕ}
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N))
    (w_ref : Fin M → ℝ) (x_ref : Fin M → EuclideanSpace ℝ (Fin N)) : ℝ :=
  ‖(∑ i : Fin L, w i • x i) - (∑ j : Fin M, w_ref j • x_ref j)‖ ^ 2

theorem cramerMeanPenalty_def {N L M : ℕ}
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N))
    (w_ref : Fin M → ℝ) (x_ref : Fin M → EuclideanSpace ℝ (Fin N)) :
    cramerMeanPenalty w x w_ref x_ref =
      ‖(∑ i : Fin L, w i • x i) - (∑ j : Fin M, w_ref j • x_ref j)‖ ^ 2 := rfl

/-- Generalized Cramér-von Mises squared set distance
`D(f̃, f) = D_{x̃x̃} - 2 D_{xx̃} + D_{xx} + K D_E` (`Appendix.tex`, Eq. `Eq_CvD`). -/
@[expose] noncomputable def generalizedCramerDist {N L M : ℕ} (K d_min : ℝ)
    (w_ref : Fin M → ℝ) (x_ref : Fin M → EuclideanSpace ℝ (Fin N))
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N)) : ℝ :=
  cramerDistCross d_min w_ref x_ref w_ref x_ref -
    2 * cramerDistCross d_min w x w_ref x_ref +
    cramerDistCross d_min w x w x +
    K * cramerMeanPenalty w x w_ref x_ref

theorem generalizedCramerDist_def {N L M : ℕ} (K d_min : ℝ)
    (w_ref : Fin M → ℝ) (x_ref : Fin M → EuclideanSpace ℝ (Fin N))
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N)) :
    generalizedCramerDist K d_min w_ref x_ref w x =
      cramerDistCross d_min w_ref x_ref w_ref x_ref -
        2 * cramerDistCross d_min w x w_ref x_ref +
        cramerDistCross d_min w x w x +
        K * cramerMeanPenalty w x w_ref x_ref := rfl

/-- Generalized Cramér-von Mises set distance `√D(f̃, f)` (`Appendix.tex`, line 51 and
Eq. (48)). Because the quadratic expression `D = generalizedCramerDist` can take negative values
for small `K` (see `not_generalizedCramerDist_nonneg_counterexample`), `Real.sqrt` totalizes
negative arguments to `0`; nonnegativity of `D` holds once `K` is sufficiently large relative to
particle separation, and `Appendix.tex` (line 111, fn. 1) minimizes `D` directly. -/
@[expose] noncomputable def generalizedCramerDistSqrt {N L M : ℕ} (K d_min : ℝ)
    (w_ref : Fin M → ℝ) (x_ref : Fin M → EuclideanSpace ℝ (Fin N))
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N)) : ℝ :=
  Real.sqrt (generalizedCramerDist K d_min w_ref x_ref w x)

theorem generalizedCramerDistSqrt_def {N L M : ℕ} (K d_min : ℝ)
    (w_ref : Fin M → ℝ) (x_ref : Fin M → EuclideanSpace ℝ (Fin N))
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N)) :
    generalizedCramerDistSqrt K d_min w_ref x_ref w x =
      Real.sqrt (generalizedCramerDist K d_min w_ref x_ref w x) := rfl

/-- Partial gradient block `G_k = ∂D / ∂x_k` (`Appendix.tex`, Eq. `Eq_Gradient`):
`G_k = 4 w_k (∑_{i ≠ k} w_i 𝒢(x_k - x_i) - ∑_{j=1}^M w̃_j 𝒢(x_k - x̃_j))`
`+ 2 K w_k (∑_i w_i x_i - ∑_j w̃_j x̃_j)`. -/
@[expose] noncomputable def cramerGradBlock {N L M : ℕ} (K d_min : ℝ)
    (w_ref : Fin M → ℝ) (x_ref : Fin M → EuclideanSpace ℝ (Fin N))
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N))
    (k : Fin L) : EuclideanSpace ℝ (Fin N) :=
  (4 * w k) •
      ((∑ i ∈ Finset.univ.erase k, w i • cramerKernelGrad d_min (x k - x i)) -
        (∑ j : Fin M, w_ref j • cramerKernelGrad d_min (x k - x_ref j))) +
    (2 * K * w k) • ((∑ i : Fin L, w i • x i) - (∑ j : Fin M, w_ref j • x_ref j))

theorem cramerGradBlock_def {N L M : ℕ} (K d_min : ℝ)
    (w_ref : Fin M → ℝ) (x_ref : Fin M → EuclideanSpace ℝ (Fin N))
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N))
    (k : Fin L) :
    cramerGradBlock K d_min w_ref x_ref w x k =
      (4 * w k) •
          ((∑ i ∈ Finset.univ.erase k, w i • cramerKernelGrad d_min (x k - x i)) -
            (∑ j : Fin M, w_ref j • cramerKernelGrad d_min (x k - x_ref j))) +
        (2 * K * w k) •
          ((∑ i : Fin L, w i • x i) - (∑ j : Fin M, w_ref j • x_ref j)) := rfl

/-- Diagonal Hessian block `H_{kk} = ∂G_k / ∂x_kᵀ` (`Appendix.tex`, Eq. (171)). -/
@[expose] noncomputable def cramerHessDiagBlock {N L M : ℕ} (K d_min : ℝ)
    (w_ref : Fin M → ℝ) (x_ref : Fin M → EuclideanSpace ℝ (Fin N))
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N))
    (k : Fin L) : Matrix (Fin N) (Fin N) ℝ :=
  (2 * K * w k ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ) +
    (4 * w k) •
      ((∑ i ∈ Finset.univ.erase k, w i • cramerKernelHess d_min (x k - x i)) -
        (∑ j : Fin M, w_ref j • cramerKernelHess d_min (x k - x_ref j)))

theorem cramerHessDiagBlock_def {N L M : ℕ} (K d_min : ℝ)
    (w_ref : Fin M → ℝ) (x_ref : Fin M → EuclideanSpace ℝ (Fin N))
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N))
    (k : Fin L) :
    cramerHessDiagBlock K d_min w_ref x_ref w x k =
      (2 * K * w k ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ) +
        (4 * w k) •
          ((∑ i ∈ Finset.univ.erase k, w i • cramerKernelHess d_min (x k - x i)) -
            (∑ j : Fin M, w_ref j • cramerKernelHess d_min (x k - x_ref j))) := rfl

/-- Off-diagonal Hessian block `H_{kl} = ∂G_k / ∂x_lᵀ` for `l ≠ k`
(`Appendix.tex`, Eq. (205)). -/
@[expose] noncomputable def cramerHessOffDiagBlock {N L : ℕ} (K d_min : ℝ)
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N))
    (k l : Fin L) : Matrix (Fin N) (Fin N) ℝ :=
  (2 * w k * w l) •
    (K • (1 : Matrix (Fin N) (Fin N) ℝ) - 2 • cramerKernelHess d_min (x k - x l))

theorem cramerHessOffDiagBlock_def {N L : ℕ} (K d_min : ℝ)
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N))
    (k l : Fin L) :
    cramerHessOffDiagBlock K d_min w x k l =
      (2 * w k * w l) •
        (K • (1 : Matrix (Fin N) (Fin N) ℝ) - 2 • cramerKernelHess d_min (x k - x l)) := rfl

/-- `(k, l)`-th `N × N` block of the Hessian matrix `H` (`Appendix.tex`, Eqs. (148), (171),
(205)). -/
@[expose] noncomputable def cramerHessBlock {N L M : ℕ} (K d_min : ℝ)
    (w_ref : Fin M → ℝ) (x_ref : Fin M → EuclideanSpace ℝ (Fin N))
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N))
    (k l : Fin L) : Matrix (Fin N) (Fin N) ℝ :=
  if k = l then cramerHessDiagBlock K d_min w_ref x_ref w x k
  else cramerHessOffDiagBlock K d_min w x k l

@[simp]
theorem cramerHessBlock_self {N L M : ℕ} (K d_min : ℝ)
    (w_ref : Fin M → ℝ) (x_ref : Fin M → EuclideanSpace ℝ (Fin N))
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N))
    (k : Fin L) :
    cramerHessBlock K d_min w_ref x_ref w x k k =
      cramerHessDiagBlock K d_min w_ref x_ref w x k := by
  simp [cramerHessBlock]

@[simp]
theorem cramerHessBlock_of_ne {N L M : ℕ} (K d_min : ℝ)
    (w_ref : Fin M → ℝ) (x_ref : Fin M → EuclideanSpace ℝ (Fin N))
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N))
    {k l : Fin L} (hkl : k ≠ l) :
    cramerHessBlock K d_min w_ref x_ref w x k l =
      cramerHessOffDiagBlock K d_min w x k l := by
  simp [cramerHessBlock, hkl]

/-- Full `(L * N) × (L * N)` block Hessian matrix `H` (`Appendix.tex`, Eq. `Eq_Hessian`). -/
@[expose] noncomputable def cramerHessMatrix {N L M : ℕ} (K d_min : ℝ)
    (w_ref : Fin M → ℝ) (x_ref : Fin M → EuclideanSpace ℝ (Fin N))
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N)) :
    Matrix (Fin L × Fin N) (Fin L × Fin N) ℝ :=
  Matrix.of fun p q => cramerHessBlock K d_min w_ref x_ref w x p.1 q.1 p.2 q.2

@[simp]
theorem cramerHessMatrix_apply {N L M : ℕ} (K d_min : ℝ)
    (w_ref : Fin M → ℝ) (x_ref : Fin M → EuclideanSpace ℝ (Fin N))
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N))
    (p q : Fin L × Fin N) :
    cramerHessMatrix K d_min w_ref x_ref w x p q =
      cramerHessBlock K d_min w_ref x_ref w x p.1 q.1 p.2 q.2 := rfl

end

end Papers.arxiv_2509_00182
