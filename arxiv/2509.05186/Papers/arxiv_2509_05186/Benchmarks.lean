module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin J. Zhang, Siting Liu, Stanley J.
   Osher, Markos A. Katsoulakis, "Probabilistic operator learning: generative modeling and
   uncertainty quantification for foundation models of differential equations", arXiv:2509.05186
   (v2), https://arxiv.org/abs/2509.05186v2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2509_05186.ProbabilisticICON
public import Papers.arxiv_2509_05186.RandomDE
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Benchmark Analysis of In-Context and Generative Operator Learning on Random Differential Equations

This module formalizes the analytical benchmark problems, parameter identifiability and
non-identifiability characterizations, Bayesian posterior predictive equivalence, conditional
expectation denoising identities, and one-dimensional elliptic Poisson boundary value problem
uncertainty quantification from Section 5 of Benjamin J. Zhang, Siting Liu, Stanley J. Osher, and
Markos A. Katsoulakis, *"Probabilistic operator learning: generative modeling and uncertainty
quantification for foundation models of differential equations"* (`arXiv:2509.05186v2`),
under standard Lean axioms.

The formalization covers the four benchmark studies of the paper:
1. **Robustness of ICON to degenerate posteriors and model non-identifiability**:
   comparison of the identifiable two-parameter random linear ODE
   $\frac{\mathrm{d}}{\mathrm{d}t} u(t, \omega) = \gamma_1(\omega) c(t, \omega) u(t, \omega) +
   \gamma_2(\omega)$ and the non-identifiable three-parameter parametrization
   $\frac{\mathrm{d}}{\mathrm{d}t} u(t, \omega) =
   \eta_1(\omega) \eta_3(\omega) c(t, \omega) u(t, \omega) + \eta_2(\omega)$; exact single-demo
   linear parameter identification $\mathcal{F}$ for $(\gamma_1, \gamma_2)$; the non-identifiable
   hyperbolic parameter fiber manifold
   $\{(\eta_1, \eta_2, \eta_3) \in \mathbb{R}^3 \mid \eta_1 \eta_3 = \gamma_1^\star,\;
   \eta_2 = \gamma_2^\star\}$ and distinct parameter curves producing identical ODE dynamics; and
   exact equality between the Dirac posterior predictive distribution of the identifiable
   two-parameter posterior $\delta_{(\gamma_1^\star, \gamma_2^\star)}$ and the posterior predictive
   distribution of any probability measure supported on the non-identifiable three-parameter fiber
   manifold.
2. **Robustness of ICON to partial and noisy observations**:
   the conditional expectation denoising identity
   $\mathbb{E}[u + \epsilon \mid \Sigma] = \mathbb{E}[u \mid \Sigma]$ for additive noise with
   vanishing conditional mean, for independent zero-mean additive noise on a probability space, and
   for convoluted noisy predictive kernels under `iconRegressionOp`.
3. **Generative ICON on one-dimensional elliptic Poisson PDEs with additive spatial offset noise**:
   the closed-form Dirichlet boundary value problem solution operator `poissonDirichletSol` for
   $-u''(x) = k(x)$ on $[0, 1]$ with $u(0) = u_0$ and $u(1) = u_1$, classical second-derivative
   verification via the fundamental theorem of calculus, embedding into
   `IsReactionDiffusionBVPSol`, and recovery of the clean solution mean and spatially uniform
   predictive variance $\sigma^2$ under spatially constant zero-mean offset noise.
4. **Generative ICON on one-dimensional elliptic Poisson PDEs with random right boundary
   conditions**:
   vanishing predictive variance at the left boundary $x = 0$, alignment of the predictive mean
   with the expected right boundary parameter $u_r$, the quadratic spatial variance profile
   $x^2 \mathrm{Var}(u_1 \mid u_r)$, the bias-variance decomposition and irreducible positive
   lower bound on the expected squared QoI prediction error for any deterministic point predictor,
   and the explicit uniform distribution moments $\mathbb{E}[u_1 \mid u_r] = u_r$,
   $\mathrm{Var}(u_1 \mid u_r) = \delta^2 / 3$, and integrated spatial variance $\delta^2 / 9$ for
   $u_1 \mid u_r \sim \mathcal{U}[u_r - \delta, u_r + \delta]$.

## Main declarations

* `Papers.arxiv_2509_05186.threeParamODEVectorField`,
  `Papers.arxiv_2509_05186.threeToTwoParam`,
  `Papers.arxiv_2509_05186.threeParamODEVectorField_eq_example1VectorField`,
  `Papers.arxiv_2509_05186.isRandomODESol_threeParam_iff_twoParam`: three-parameter random ODE
  vector field, parameter reduction map $(\eta_1, \eta_2, \eta_3) \mapsto (\eta_1 \eta_3, \eta_2)$,
  and equivalence of `IsRandomODESol` trajectories.
* `Papers.arxiv_2509_05186.twoParamIdentify`,
  `Papers.arxiv_2509_05186.eq_twoParamIdentify_of_linear_system`,
  `Papers.arxiv_2509_05186.eq_twoParamIdentify_of_example1VectorField`,
  `Papers.arxiv_2509_05186.twoParamIdentify_spec`: single-demonstration linear parameter
  identification map $\mathcal{F}$ and unique recovery of $(\gamma_1, \gamma_2)$.
* `Papers.arxiv_2509_05186.nonIdentifiableManifold`,
  `Papers.arxiv_2509_05186.nonIdentifiableFiberPoint`,
  `Papers.arxiv_2509_05186.threeParamODEVectorField_of_mem_nonIdentifiableManifold`,
  `Papers.arxiv_2509_05186.exists_distinct_threeParam_same_vectorField`: the non-identifiable
  parameter manifold in $\mathbb{R}^3$ and distinct parameter realizations with identical ODE
  dynamics.
* `Papers.arxiv_2509_05186.detLikelihood2`, `Papers.arxiv_2509_05186.detLikelihood3`,
  `Papers.arxiv_2509_05186.bayesPredictiveOfPosterior_detLikelihood2_dirac`,
  `Papers.arxiv_2509_05186.iconRegressionOp_detLikelihood2_dirac`,
  `Papers.arxiv_2509_05186.bayesPredictiveOfPosterior_detLikelihood3_of_manifold_support`,
  `Papers.arxiv_2509_05186.bayesPredictiveOfPosterior_detLikelihood3_eq_detLikelihood2`,
  `Papers.arxiv_2509_05186.iconRegressionOp_detLikelihood3_of_manifold_support`: deterministic
  ODE solution likelihood kernels and exact equality of the Bayesian posterior predictive
  distributions and conditional expectation operators for identifiable Dirac posteriors and
  non-identifiable manifold posteriors.
* `Papers.arxiv_2509_05186.condExp_add_noise_ae_eq`,
  `Papers.arxiv_2509_05186.condExp_indep_ae_eq_const`,
  `Papers.arxiv_2509_05186.condExp_add_indep_zero_mean_noise_ae_eq`,
  `Papers.arxiv_2509_05186.noisyPredictiveKernel`,
  `Papers.arxiv_2509_05186.iconRegressionOp_noisyPredictiveKernel_eq`: conditional expectation
  denoising identities at the sample-space and predictive-kernel levels.
* `Papers.arxiv_2509_05186.poissonHomogeneousSol`,
  `Papers.arxiv_2509_05186.poissonDirichletSol`,
  `Papers.arxiv_2509_05186.deriv_poissonDirichletSol`,
  `Papers.arxiv_2509_05186.neg_deriv_deriv_poissonDirichletSol`,
  `Papers.arxiv_2509_05186.isReactionDiffusionBVPSol_poissonDirichletSol`: exact classical
  solution operator for the one-dimensional Poisson Dirichlet problem $-u''(x) = k(x)$ on $[0, 1]$
  and its specialization of `IsReactionDiffusionBVPSol`.
* `Papers.arxiv_2509_05186.integral_poissonDirichletSol_add_offset_noise`,
  `Papers.arxiv_2509_05186.variance_poissonDirichletSol_add_offset_noise`: pointwise predictive
  mean and spatially constant predictive variance $\sigma^2$ under additive scalar offset noise.
* `Papers.arxiv_2509_05186.variance_poissonDirichletSol_randomRightBC_zero`,
  `Papers.arxiv_2509_05186.integral_poissonDirichletSol_randomRightBC`,
  `Papers.arxiv_2509_05186.variance_poissonDirichletSol_randomRightBC`,
  `Papers.arxiv_2509_05186.mse_poissonDirichletSol_randomRightBC_decomp`,
  `Papers.arxiv_2509_05186.mse_poissonDirichletSol_randomRightBC_ge`,
  `Papers.arxiv_2509_05186.mse_poissonDirichletSol_randomRightBC_pos`,
  `Papers.arxiv_2509_05186.uniformRightBC_mean`,
  `Papers.arxiv_2509_05186.uniformRightBC_variance`,
  `Papers.arxiv_2509_05186.integrated_uniformRightBC_spatial_variance`: boundary uncertainty
  profile, irreducible QoI prediction error lower bound, and explicit uniform boundary moments.

## Source correspondence

* Section 5, Subsection 5.1 (`\label{sec:numerical}`,
  eqs. (615)–(621), eqs. (683)–(690), lines 600–718):
  `threeParamODEVectorField`, `threeToTwoParam`,
  `threeParamODEVectorField_eq_example1VectorField`, `isRandomODESol_threeParam_iff_twoParam`,
  `twoParamIdentify`, `eq_twoParamIdentify_of_linear_system`,
  `eq_twoParamIdentify_of_example1VectorField`, `twoParamIdentify_spec`,
  `nonIdentifiableManifold`, `nonIdentifiableFiberPoint`,
  `threeParamODEVectorField_of_mem_nonIdentifiableManifold`,
  `exists_distinct_threeParam_same_vectorField`, `detLikelihood2`, `detLikelihood3`,
  `detLikelihood3_eq_comap_detLikelihood2`, `bayesPredictiveOfPosterior_detLikelihood2_dirac`,
  `iconRegressionOp_detLikelihood2_dirac`,
  `bayesPredictiveOfPosterior_detLikelihood3_of_manifold_support`,
  `bayesPredictiveOfPosterior_detLikelihood3_eq_detLikelihood2`,
  `iconRegressionOp_detLikelihood3_of_manifold_support`.
* Section 5, Subsection 5.2 (`\label{sec:partialobs}`, eqs. (726)–(731), lines 720–766):
  `condExp_add_noise_ae_eq`, `condExp_indep_ae_eq_const`,
  `condExp_add_indep_zero_mean_noise_ae_eq`, `noisyPredictiveKernel`,
  `iconRegressionOp_noisyPredictiveKernel_eq`.
* Section 5, Subsection 5.3 (`\label{sec:genICONnoisyobs}`, eqs. (772)–(775), Table 2, lines
  768–843):
  `poissonHomogeneousSol`, `poissonDirichletSol`, `poissonDirichletSol_zero`,
  `poissonDirichletSol_one`, `poissonDirichletSol_sub_right`, `deriv_poissonDirichletSol`,
  `neg_deriv_deriv_poissonDirichletSol`, `isReactionDiffusionBVPSol_poissonDirichletSol`,
  `integral_poissonDirichletSol_add_offset_noise`,
  `variance_poissonDirichletSol_add_offset_noise`,
  `variance_poissonDirichletSol_add_offset_noise_strictMono`.
* Section 5, Subsection 5.4 (`\label{sec:genICONrandombvp}`, eqs. (850)–(853), lines 845–900):
  `variance_poissonDirichletSol_randomRightBC_zero`,
  `integral_poissonDirichletSol_randomRightBC`,
  `variance_poissonDirichletSol_randomRightBC`,
  `variance_poissonDirichletSol_randomRightBC_one`,
  `mse_poissonDirichletSol_randomRightBC_decomp`,
  `mse_poissonDirichletSol_randomRightBC_ge`,
  `mse_poissonDirichletSol_randomRightBC_pos`,
  `uniformRightBC_mean`, `uniformRightBC_variance`, `uniformRightBC_variance_pos`,
  `integrated_uniformRightBC_spatial_variance`,
  `integrated_uniformRightBC_spatial_variance_pos`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology ProbabilityTheory

namespace Papers.arxiv_2509_05186

/-! ### Subsection 5.1: Degenerate Posteriors and Non-Identifiability in Random ODEs -/

/-- Three-parameter non-identifiable random linear ODE vector field
$a(t, u) = \eta_1 \eta_3 c(t) u + \eta_2$. -/
def threeParamODEVectorField (η₁ η₂ η₃ : ℝ) (c : ℝ → ℝ) (t u : ℝ) : ℝ :=
  η₁ * η₃ * c t * u + η₂

theorem threeParamODEVectorField_def (η₁ η₂ η₃ : ℝ) (c : ℝ → ℝ) (t u : ℝ) :
    threeParamODEVectorField η₁ η₂ η₃ c t u = η₁ * η₃ * c t * u + η₂ := by
  rfl

@[simp, grind =]
theorem threeParamODEVectorField_apply (η₁ η₂ η₃ : ℝ) (c : ℝ → ℝ) (t u : ℝ) :
    threeParamODEVectorField η₁ η₂ η₃ c t u = η₁ * η₃ * c t * u + η₂ := by
  rfl

/-- Parameter reduction map $(\eta_1, \eta_2, \eta_3) \mapsto (\eta_1 \eta_3, \eta_2)$ projecting
the three-parameter ODE coefficient space $\mathbb{R}^3$ onto the two-parameter identifiable
coefficient space $\mathbb{R}^2$. -/
def threeToTwoParam (η : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (η.1 * η.2.2, η.2.1)

theorem threeToTwoParam_def (η : ℝ × ℝ × ℝ) :
    threeToTwoParam η = (η.1 * η.2.2, η.2.1) := by
  rfl

@[simp, grind =]
theorem threeToTwoParam_fst (η : ℝ × ℝ × ℝ) :
    (threeToTwoParam η).1 = η.1 * η.2.2 := by
  rfl

@[simp, grind =]
theorem threeToTwoParam_snd (η : ℝ × ℝ × ℝ) :
    (threeToTwoParam η).2 = η.2.1 := by
  rfl

/-- The parameter reduction map `threeToTwoParam` is continuous. -/
theorem continuous_threeToTwoParam : Continuous threeToTwoParam :=
  (continuous_fst.mul (continuous_snd.comp continuous_snd)).prodMk
    (continuous_fst.comp continuous_snd)

/-- The parameter reduction map `threeToTwoParam` is measurable. -/
theorem measurable_threeToTwoParam : Measurable threeToTwoParam :=
  continuous_threeToTwoParam.measurable

/-- The three-parameter ODE vector field with parameters $\eta = (\eta_1, \eta_2, \eta_3)$ coincides
pointwise with the two-parameter vector field `example1VectorField` under `threeToTwoParam`. -/
theorem threeParamODEVectorField_eq_example1VectorField
    (η : ℝ × ℝ × ℝ) (c : ℝ → ℝ) (t u : ℝ) :
    threeParamODEVectorField η.1 η.2.1 η.2.2 c t u =
      example1VectorField (threeToTwoParam η).1 (threeToTwoParam η).2 c t u := by
  rw [threeParamODEVectorField_apply, example1VectorField_apply, threeToTwoParam_fst,
    threeToTwoParam_snd]

/-- Realization-wise equivalence of `IsRandomODESol` between the three-parameter random ODE and the
two-parameter random ODE pushed forward along `threeToTwoParam`. -/
theorem isRandomODESol_threeParam_iff_twoParam {Ω : Type*}
    (η : Ω → ℝ × ℝ × ℝ) (c : ℝ → Ω → ℝ) (u₀ : Ω → ℝ) (T : ℝ) (u : ℝ → Ω → ℝ) (ω : Ω) :
    IsRandomODESol
      (fun t v ω' ↦ threeParamODEVectorField (η ω').1 (η ω').2.1 (η ω').2.2
        (fun s ↦ c s ω') t v) u₀ T u ω ↔
    IsRandomODESol
      (fun t v ω' ↦ example1VectorField (threeToTwoParam (η ω')).1
        (threeToTwoParam (η ω')).2 (fun s ↦ c s ω') t v) u₀ T u ω := by
  simp only [isRandomODESol_iff, threeParamODEVectorField_eq_example1VectorField]

/-- Almost-sure equivalence of `IsAERandomODESol` between the three-parameter random ODE and the
two-parameter random ODE pushed forward along `threeToTwoParam`. -/
theorem isAERandomODESol_threeParam_iff_twoParam {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (η : Ω → ℝ × ℝ × ℝ) (c : ℝ → Ω → ℝ) (u₀ : Ω → ℝ) (T : ℝ)
    (u : ℝ → Ω → ℝ) :
    IsAERandomODESol P
      (fun t v ω' ↦ threeParamODEVectorField (η ω').1 (η ω').2.1 (η ω').2.2
        (fun s ↦ c s ω') t v) u₀ T u ↔
    IsAERandomODESol P
      (fun t v ω' ↦ example1VectorField (threeToTwoParam (η ω')).1
        (threeToTwoParam (η ω')).2 (fun s ↦ c s ω') t v) u₀ T u := by
  simp only [isAERandomODESol_iff, isRandomODESol_threeParam_iff_twoParam]

/-- Linear two-point parameter identification map $\mathcal{F}$ recovering $(\gamma_1, \gamma_2)$
from a single demonstration trajectory evaluated at $t = 0$ and $t = 1$ by solving
$u'(0) = \gamma_1 c(0) u(0) + \gamma_2$ and $u'(1) = \gamma_1 c(1) u(1) + \gamma_2$. -/
noncomputable def twoParamIdentify (c0 u0 c1 u1 uDeriv0 uDeriv1 : ℝ) : ℝ × ℝ :=
  ((uDeriv0 - uDeriv1) / (c0 * u0 - c1 * u1),
   (c0 * u0 * uDeriv1 - c1 * u1 * uDeriv0) / (c0 * u0 - c1 * u1))

theorem twoParamIdentify_def (c0 u0 c1 u1 uDeriv0 uDeriv1 : ℝ) :
    twoParamIdentify c0 u0 c1 u1 uDeriv0 uDeriv1 =
      ((uDeriv0 - uDeriv1) / (c0 * u0 - c1 * u1),
       (c0 * u0 * uDeriv1 - c1 * u1 * uDeriv0) / (c0 * u0 - c1 * u1)) := by
  rfl

@[simp, grind =]
theorem twoParamIdentify_fst (c0 u0 c1 u1 uDeriv0 uDeriv1 : ℝ) :
    (twoParamIdentify c0 u0 c1 u1 uDeriv0 uDeriv1).1 =
      (uDeriv0 - uDeriv1) / (c0 * u0 - c1 * u1) := by
  rfl

@[simp, grind =]
theorem twoParamIdentify_snd (c0 u0 c1 u1 uDeriv0 uDeriv1 : ℝ) :
    (twoParamIdentify c0 u0 c1 u1 uDeriv0 uDeriv1).2 =
      (c0 * u0 * uDeriv1 - c1 * u1 * uDeriv0) / (c0 * u0 - c1 * u1) := by
  rfl

/-- Unique identifiability of the two-parameter linear ODE from a single demonstration trajectory:
if $u'(0) = \gamma_1 c(0) u(0) + \gamma_2$ and $u'(1) = \gamma_1 c(1) u(1) + \gamma_2$ with
non-degenerate coefficient determinant $c(0) u(0) \neq c(1) u(1)$, then $(\gamma_1, \gamma_2)$ is
uniquely determined by `twoParamIdentify`. -/
theorem eq_twoParamIdentify_of_linear_system
    {γ₁ γ₂ c0 u0 c1 u1 uDeriv0 uDeriv1 : ℝ}
    (h0 : uDeriv0 = γ₁ * c0 * u0 + γ₂)
    (h1 : uDeriv1 = γ₁ * c1 * u1 + γ₂)
    (hne : c0 * u0 ≠ c1 * u1) :
    (γ₁, γ₂) = twoParamIdentify c0 u0 c1 u1 uDeriv0 uDeriv1 := by
  have hsub : c0 * u0 - c1 * u1 ≠ 0 := sub_ne_zero.mpr hne
  ext
  · rw [twoParamIdentify_fst, h0, h1]
    have hnum : γ₁ * c0 * u0 + γ₂ - (γ₁ * c1 * u1 + γ₂) = γ₁ * (c0 * u0 - c1 * u1) := by ring
    rw [hnum, mul_div_cancel_right₀ _ hsub]
  · rw [twoParamIdentify_snd, h0, h1]
    have hnum :
        c0 * u0 * (γ₁ * c1 * u1 + γ₂) - c1 * u1 * (γ₁ * c0 * u0 + γ₂) =
          γ₂ * (c0 * u0 - c1 * u1) := by ring
    rw [hnum, mul_div_cancel_right₀ _ hsub]

/-- Single-demonstration parameter identifiability stated directly in terms of
`example1VectorField` at $t = 0$ and $t = 1$. -/
theorem eq_twoParamIdentify_of_example1VectorField
    {γ₁ γ₂ : ℝ} {c u : ℝ → ℝ} {uDeriv0 uDeriv1 : ℝ}
    (h0 : uDeriv0 = example1VectorField γ₁ γ₂ c 0 (u 0))
    (h1 : uDeriv1 = example1VectorField γ₁ γ₂ c 1 (u 1))
    (hne : c 0 * u 0 ≠ c 1 * u 1) :
    (γ₁, γ₂) = twoParamIdentify (c 0) (u 0) (c 1) (u 1) uDeriv0 uDeriv1 := by
  rw [example1VectorField_apply] at h0 h1
  exact eq_twoParamIdentify_of_linear_system h0 h1 hne

/-- Converse specification of `twoParamIdentify`: whenever $c_0 u_0 \neq c_1 u_1$, the recovered
parameter pair $(\gamma_1, \gamma_2) = \mathrm{twoParamIdentify}\;c_0\;u_0\;c_1\;u_1\;u'_0\;u'_1$
satisfies both linear identification equations at $t = 0$ and $t = 1$. -/
theorem twoParamIdentify_spec {c0 u0 c1 u1 uDeriv0 uDeriv1 : ℝ}
    (hne : c0 * u0 ≠ c1 * u1) :
    (twoParamIdentify c0 u0 c1 u1 uDeriv0 uDeriv1).1 * c0 * u0 +
      (twoParamIdentify c0 u0 c1 u1 uDeriv0 uDeriv1).2 = uDeriv0 ∧
    (twoParamIdentify c0 u0 c1 u1 uDeriv0 uDeriv1).1 * c1 * u1 +
      (twoParamIdentify c0 u0 c1 u1 uDeriv0 uDeriv1).2 = uDeriv1 := by
  have hsub : c0 * u0 - c1 * u1 ≠ 0 := sub_ne_zero.mpr hne
  rw [twoParamIdentify_fst, twoParamIdentify_snd]
  constructor
  · calc
      (uDeriv0 - uDeriv1) / (c0 * u0 - c1 * u1) * c0 * u0 +
          (c0 * u0 * uDeriv1 - c1 * u1 * uDeriv0) / (c0 * u0 - c1 * u1)
        = (uDeriv0 * (c0 * u0 - c1 * u1)) / (c0 * u0 - c1 * u1) := by ring
      _ = uDeriv0 := mul_div_cancel_right₀ uDeriv0 hsub
  · calc
      (uDeriv0 - uDeriv1) / (c0 * u0 - c1 * u1) * c1 * u1 +
          (c0 * u0 * uDeriv1 - c1 * u1 * uDeriv0) / (c0 * u0 - c1 * u1)
        = (uDeriv1 * (c0 * u0 - c1 * u1)) / (c0 * u0 - c1 * u1) := by ring
      _ = uDeriv1 := mul_div_cancel_right₀ uDeriv1 hsub

/-- Non-identifiable parameter fiber manifold
$\{(\eta_1, \eta_2, \eta_3) \in \mathbb{R}^3 \mid \eta_1 \eta_3 = \gamma_1^\star \wedge
\eta_2 = \gamma_2^\star\}$ on which the three-parameter Bayesian posterior concentrates. -/
def nonIdentifiableManifold (γ₁Star γ₂Star : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {η | η.1 * η.2.2 = γ₁Star ∧ η.2.1 = γ₂Star}

theorem nonIdentifiableManifold_def (γ₁Star γ₂Star : ℝ) :
    nonIdentifiableManifold γ₁Star γ₂Star =
      {η | η.1 * η.2.2 = γ₁Star ∧ η.2.1 = γ₂Star} := by
  rfl

@[simp, grind =]
theorem mem_nonIdentifiableManifold_iff (γ₁Star γ₂Star : ℝ) (η : ℝ × ℝ × ℝ) :
    η ∈ nonIdentifiableManifold γ₁Star γ₂Star ↔
      threeToTwoParam η = (γ₁Star, γ₂Star) := by
  simp [nonIdentifiableManifold_def, Prod.ext_iff]

/-- `nonIdentifiableManifold γ₁Star γ₂Star` is the preimage of
$\{(\gamma_1^\star, \gamma_2^\star)\}$ under `threeToTwoParam`. -/
theorem nonIdentifiableManifold_eq_preimage (γ₁Star γ₂Star : ℝ) :
    nonIdentifiableManifold γ₁Star γ₂Star =
      threeToTwoParam ⁻¹' {(γ₁Star, γ₂Star)} := by
  ext η
  simp

/-- The non-identifiable parameter manifold `nonIdentifiableManifold γ₁Star γ₂Star` is a closed
(and hence Borel-measurable) subset of $\mathbb{R}^3$. -/
theorem isClosed_nonIdentifiableManifold (γ₁Star γ₂Star : ℝ) :
    IsClosed (nonIdentifiableManifold γ₁Star γ₂Star) := by
  rw [nonIdentifiableManifold_eq_preimage]
  exact isClosed_singleton.preimage continuous_threeToTwoParam

theorem measurableSet_nonIdentifiableManifold (γ₁Star γ₂Star : ℝ) :
    MeasurableSet (nonIdentifiableManifold γ₁Star γ₂Star) :=
  (isClosed_nonIdentifiableManifold γ₁Star γ₂Star).measurableSet

/-- Every parameter triple $\eta$ on `nonIdentifiableManifold γ₁Star γ₂Star` generates the exact
same ODE vector field as the true two-parameter pair $(\gamma_1^\star, \gamma_2^\star)$. -/
theorem threeParamODEVectorField_of_mem_nonIdentifiableManifold
    {γ₁Star γ₂Star : ℝ} {η : ℝ × ℝ × ℝ}
    (hη : η ∈ nonIdentifiableManifold γ₁Star γ₂Star) (c : ℝ → ℝ) (t u : ℝ) :
    threeParamODEVectorField η.1 η.2.1 η.2.2 c t u =
      example1VectorField γ₁Star γ₂Star c t u := by
  rw [mem_nonIdentifiableManifold_iff] at hη
  rw [threeParamODEVectorField_eq_example1VectorField, hη]

/-- Hyperbolic curve parametrization $s \mapsto (s, \gamma_2^\star, \gamma_1^\star / s)$ of the
non-identifiable parameter fiber manifold for $s \neq 0$. -/
noncomputable def nonIdentifiableFiberPoint (γ₁Star γ₂Star s : ℝ) : ℝ × ℝ × ℝ :=
  (s, γ₂Star, γ₁Star / s)

theorem nonIdentifiableFiberPoint_def (γ₁Star γ₂Star s : ℝ) :
    nonIdentifiableFiberPoint γ₁Star γ₂Star s = (s, γ₂Star, γ₁Star / s) := by
  rfl

/-- For every $s \neq 0$, `nonIdentifiableFiberPoint γ₁Star γ₂Star s` lies on
`nonIdentifiableManifold γ₁Star γ₂Star`. -/
theorem nonIdentifiableFiberPoint_mem (γ₁Star γ₂Star : ℝ) {s : ℝ} (hs : s ≠ 0) :
    nonIdentifiableFiberPoint γ₁Star γ₂Star s ∈
      nonIdentifiableManifold γ₁Star γ₂Star := by
  rw [mem_nonIdentifiableManifold_iff, nonIdentifiableFiberPoint_def]
  ext
  · exact mul_div_cancel₀ γ₁Star hs
  · rfl

/-- Distinct scale parameters $s_1 \neq s_2$ yield distinct points on the three-parameter fiber. -/
theorem nonIdentifiableFiberPoint_ne_of_ne (γ₁Star γ₂Star : ℝ) {s₁ s₂ : ℝ} (hne : s₁ ≠ s₂) :
    nonIdentifiableFiberPoint γ₁Star γ₂Star s₁ ≠
      nonIdentifiableFiberPoint γ₁Star γ₂Star s₂ := by
  intro h
  exact hne (congrArg Prod.fst h)

/-- Non-identifiability of the three-parameter ODE: for every true parameter pair
$(\gamma_1^\star, \gamma_2^\star) \in \mathbb{R}^2$, there exist distinct parameter triples
$\eta^{(1)} \neq \eta^{(2)}$ in `nonIdentifiableManifold γ₁Star γ₂Star` that induce identical ODE
vector fields across all inputs $c$, times $t$, and states $u$. -/
theorem exists_distinct_threeParam_same_vectorField (γ₁Star γ₂Star : ℝ) :
    ∃ η₁ η₂ : ℝ × ℝ × ℝ,
      η₁ ≠ η₂ ∧
      η₁ ∈ nonIdentifiableManifold γ₁Star γ₂Star ∧
      η₂ ∈ nonIdentifiableManifold γ₁Star γ₂Star ∧
      ∀ (c : ℝ → ℝ) (t u : ℝ),
        threeParamODEVectorField η₁.1 η₁.2.1 η₁.2.2 c t u =
          threeParamODEVectorField η₂.1 η₂.2.1 η₂.2.2 c t u := by
  refine ⟨nonIdentifiableFiberPoint γ₁Star γ₂Star 1,
    nonIdentifiableFiberPoint γ₁Star γ₂Star 2,
    nonIdentifiableFiberPoint_ne_of_ne γ₁Star γ₂Star (by norm_num),
    nonIdentifiableFiberPoint_mem γ₁Star γ₂Star one_ne_zero,
    nonIdentifiableFiberPoint_mem γ₁Star γ₂Star two_ne_zero, fun c t u ↦ ?_⟩
  rw [threeParamODEVectorField_of_mem_nonIdentifiableManifold
      (nonIdentifiableFiberPoint_mem γ₁Star γ₂Star one_ne_zero),
    threeParamODEVectorField_of_mem_nonIdentifiableManifold
      (nonIdentifiableFiberPoint_mem γ₁Star γ₂Star two_ne_zero)]

/-! ### Bayesian Posterior Predictive Equivalence for Identifiable vs Non-Identifiable Models -/

section NonIdentifiablePosteriorPredictive

variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]

/-- Deterministic likelihood kernel
$\mathbb{P}_{\tilde{u} \mid \tilde{y}, (\gamma_1, \gamma_2)} =
\delta_{\mathcal{L}((\gamma_1, \gamma_2), \tilde{y})}$ associated with a measurable two-parameter
solution operator $\mathcal{L} : (\mathbb{R} \times \mathbb{R}) \to Y \to Z$. -/
noncomputable def detLikelihood2
    (L : (ℝ × ℝ) → Y → Z) (hL : Measurable (fun p : (ℝ × ℝ) × Y ↦ L p.1 p.2)) :
    Kernel ((ℝ × ℝ) × Y) Z :=
  Kernel.deterministic (fun p ↦ L p.1 p.2) hL

theorem detLikelihood2_def
    (L : (ℝ × ℝ) → Y → Z) (hL : Measurable (fun p : (ℝ × ℝ) × Y ↦ L p.1 p.2)) :
    detLikelihood2 L hL = Kernel.deterministic (fun p ↦ L p.1 p.2) hL := by
  rfl

@[simp, grind =]
theorem detLikelihood2_apply
    (L : (ℝ × ℝ) → Y → Z) (hL : Measurable (fun p : (ℝ × ℝ) × Y ↦ L p.1 p.2))
    (p : (ℝ × ℝ) × Y) :
    detLikelihood2 L hL p = Measure.dirac (L p.1 p.2) :=
  Kernel.deterministic_apply hL p

instance isMarkovKernel_detLikelihood2
    (L : (ℝ × ℝ) → Y → Z) (hL : Measurable (fun p : (ℝ × ℝ) × Y ↦ L p.1 p.2)) :
    IsMarkovKernel (detLikelihood2 L hL) := by
  rw [detLikelihood2_def]; infer_instance

/-- Deterministic likelihood kernel
$\mathbb{P}_{\tilde{u} \mid \tilde{y}, (\eta_1, \eta_2, \eta_3)} =
\delta_{\mathcal{L}((\eta_1 \eta_3, \eta_2), \tilde{y})}$ for the three-parameter ODE, factoring
through `threeToTwoParam`. -/
noncomputable def detLikelihood3
    (L : (ℝ × ℝ) → Y → Z) (hL : Measurable (fun p : (ℝ × ℝ) × Y ↦ L p.1 p.2)) :
    Kernel ((ℝ × ℝ × ℝ) × Y) Z :=
  Kernel.deterministic (fun p ↦ L (threeToTwoParam p.1) p.2)
    (hL.comp (measurable_threeToTwoParam.prodMap measurable_id))

theorem detLikelihood3_def
    (L : (ℝ × ℝ) → Y → Z) (hL : Measurable (fun p : (ℝ × ℝ) × Y ↦ L p.1 p.2)) :
    detLikelihood3 L hL =
      Kernel.deterministic (fun p ↦ L (threeToTwoParam p.1) p.2)
        (hL.comp (measurable_threeToTwoParam.prodMap measurable_id)) := by
  rfl

@[simp, grind =]
theorem detLikelihood3_apply
    (L : (ℝ × ℝ) → Y → Z) (hL : Measurable (fun p : (ℝ × ℝ) × Y ↦ L p.1 p.2))
    (p : (ℝ × ℝ × ℝ) × Y) :
    detLikelihood3 L hL p = Measure.dirac (L (threeToTwoParam p.1) p.2) :=
  Kernel.deterministic_apply _ p

instance isMarkovKernel_detLikelihood3
    (L : (ℝ × ℝ) → Y → Z) (hL : Measurable (fun p : (ℝ × ℝ) × Y ↦ L p.1 p.2)) :
    IsMarkovKernel (detLikelihood3 L hL) := by
  rw [detLikelihood3_def]; infer_instance

/-- The three-parameter likelihood kernel `detLikelihood3 L hL` is the pullback of
`detLikelihood2 L hL` along `Prod.map threeToTwoParam id`. -/
theorem detLikelihood3_eq_comap_detLikelihood2
    (L : (ℝ × ℝ) → Y → Z) (hL : Measurable (fun p : (ℝ × ℝ) × Y ↦ L p.1 p.2)) :
    detLikelihood3 L hL =
      (detLikelihood2 L hL).comap (Prod.map threeToTwoParam id)
        (measurable_threeToTwoParam.prodMap measurable_id) := by
  ext p s hs
  rw [detLikelihood3_apply, Kernel.comap_apply, Prod.map_apply, id_eq, detLikelihood2_apply]

/-- Pushing any three-parameter prior $P_\eta$ on $\mathbb{R}^3$ forward along `threeToTwoParam`
produces the exact same ICON joint prompt-target distribution `iconJointMeasure` under
`detLikelihood2` as $P_\eta$ produces under `detLikelihood3`. -/
theorem iconJointMeasure_threeParam_eq_twoParam {N : ℕ}
    (P_η : Measure (ℝ × ℝ × ℝ)) [SFinite P_η]
    (P_y : Measure Y) [IsFiniteMeasure P_y]
    (L : (ℝ × ℝ) → Y → Z) (hL : Measurable (fun p : (ℝ × ℝ) × Y ↦ L p.1 p.2)) :
    iconJointMeasure (P_η.map threeToTwoParam) P_y (detLikelihood2 L hL) N =
      iconJointMeasure P_η P_y (detLikelihood3 L hL) N :=
  iconJointMeasure_map_of_factor P_η P_y (detLikelihood3 L hL) (detLikelihood2 L hL)
    measurable_threeToTwoParam (detLikelihood3_eq_comap_detLikelihood2 L hL) N

/-- **Dirac Posterior Predictive of the Identifiable Two-Parameter Model**:
when the two-parameter posterior at context `w.2` is the Dirac measure
$\delta_{(\gamma_1^\star, \gamma_2^\star)}$, the Bayesian posterior predictive distribution at
prompt $w = (\tilde{y}, c)$ is the Dirac measure
$\delta_{\mathcal{L}((\gamma_1^\star, \gamma_2^\star), \tilde{y})}$. -/
theorem bayesPredictiveOfPosterior_detLikelihood2_dirac {N : ℕ}
    (post2 : Kernel (Fin N → Y × Z) (ℝ × ℝ)) [IsSFiniteKernel post2]
    (L : (ℝ × ℝ) → Y → Z) (hL : Measurable (fun p : (ℝ × ℝ) × Y ↦ L p.1 p.2))
    (γ₁Star γ₂Star : ℝ) (w : Y × (Fin N → Y × Z))
    (hpost : post2 w.2 = Measure.dirac (γ₁Star, γ₂Star)) :
    bayesPredictiveOfPosterior post2 (detLikelihood2 L hL) w =
      Measure.dirac (L (γ₁Star, γ₂Star) w.1) := by
  ext B hB
  have hm : Measurable (fun α : ℝ × ℝ ↦ detLikelihood2 L hL (α, w.1) B) :=
    (Kernel.measurable_coe (detLikelihood2 L hL) hB).comp measurable_prodMk_right
  rw [bayesPredictiveOfPosterior_apply' post2 (detLikelihood2 L hL) w hB, hpost,
    lintegral_dirac' (γ₁Star, γ₂Star) hm, detLikelihood2_apply]

/-- When the two-parameter posterior at context `w.2` is
$\delta_{(\gamma_1^\star, \gamma_2^\star)}$, the ICON conditional expectation operator
`iconRegressionOp` evaluates to the exact solution
$\mathcal{L}((\gamma_1^\star, \gamma_2^\star), \tilde{y})$. -/
theorem iconRegressionOp_detLikelihood2_dirac
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [BorelSpace Z] [SecondCountableTopology Z] {N : ℕ}
    (post2 : Kernel (Fin N → Y × Z) (ℝ × ℝ)) [IsSFiniteKernel post2]
    (L : (ℝ × ℝ) → Y → Z) (hL : Measurable (fun p : (ℝ × ℝ) × Y ↦ L p.1 p.2))
    (γ₁Star γ₂Star : ℝ) (w : Y × (Fin N → Y × Z))
    (hpost : post2 w.2 = Measure.dirac (γ₁Star, γ₂Star)) :
    iconRegressionOp (bayesPredictiveOfPosterior post2 (detLikelihood2 L hL)) w =
      L (γ₁Star, γ₂Star) w.1 := by
  rw [iconRegressionOp_apply,
    bayesPredictiveOfPosterior_detLikelihood2_dirac post2 L hL γ₁Star γ₂Star w hpost,
    integral_dirac]

/-- **Posterior Predictive of the Non-Identifiable Three-Parameter Model**:
when the three-parameter posterior `post3 w.2` is any probability measure supported on the
non-identifiable manifold `nonIdentifiableManifold γ₁Star γ₂Star`, the Bayesian posterior predictive
distribution at $w = (\tilde{y}, c)$ collapses to the exact Dirac measure
$\delta_{\mathcal{L}((\gamma_1^\star, \gamma_2^\star), \tilde{y})}$, independent of how the prior
distributes mass along the manifold. -/
theorem bayesPredictiveOfPosterior_detLikelihood3_of_manifold_support {N : ℕ}
    (post3 : Kernel (Fin N → Y × Z) (ℝ × ℝ × ℝ)) [IsSFiniteKernel post3]
    (L : (ℝ × ℝ) → Y → Z) (hL : Measurable (fun p : (ℝ × ℝ) × Y ↦ L p.1 p.2))
    (γ₁Star γ₂Star : ℝ) (w : Y × (Fin N → Y × Z))
    [IsProbabilityMeasure (post3 w.2)]
    (hsupp : post3 w.2 (nonIdentifiableManifold γ₁Star γ₂Star)ᶜ = 0) :
    bayesPredictiveOfPosterior post3 (detLikelihood3 L hL) w =
      Measure.dirac (L (γ₁Star, γ₂Star) w.1) := by
  ext B hB
  rw [bayesPredictiveOfPosterior_apply' post3 (detLikelihood3 L hL) w hB]
  have hae : ∀ᵐ η ∂(post3 w.2), η ∈ nonIdentifiableManifold γ₁Star γ₂Star :=
    ae_iff.mpr hsupp
  have hcongr :
      ∀ᵐ η ∂(post3 w.2),
        detLikelihood3 L hL (η, w.1) B =
          Measure.dirac (L (γ₁Star, γ₂Star) w.1) B := by
    filter_upwards [hae] with η hη
    rw [mem_nonIdentifiableManifold_iff] at hη
    rw [detLikelihood3_apply, hη]
  rw [lintegral_congr_ae hcongr, lintegral_const, measure_univ, mul_one]

/-- **Exact Posterior Predictive Equivalence of the Identifiable and Non-Identifiable ODEs**:
any three-parameter posterior supported on `nonIdentifiableManifold γ₁Star γ₂Star` and the
identifiable two-parameter Dirac posterior $\delta_{(\gamma_1^\star, \gamma_2^\star)}$ yield
identical Bayesian posterior predictive distributions. -/
theorem bayesPredictiveOfPosterior_detLikelihood3_eq_detLikelihood2 {N : ℕ}
    (post2 : Kernel (Fin N → Y × Z) (ℝ × ℝ)) [IsSFiniteKernel post2]
    (post3 : Kernel (Fin N → Y × Z) (ℝ × ℝ × ℝ)) [IsSFiniteKernel post3]
    (L : (ℝ × ℝ) → Y → Z) (hL : Measurable (fun p : (ℝ × ℝ) × Y ↦ L p.1 p.2))
    (γ₁Star γ₂Star : ℝ) (w : Y × (Fin N → Y × Z))
    (hpost2 : post2 w.2 = Measure.dirac (γ₁Star, γ₂Star))
    [IsProbabilityMeasure (post3 w.2)]
    (hsupp3 : post3 w.2 (nonIdentifiableManifold γ₁Star γ₂Star)ᶜ = 0) :
    bayesPredictiveOfPosterior post3 (detLikelihood3 L hL) w =
      bayesPredictiveOfPosterior post2 (detLikelihood2 L hL) w := by
  rw [bayesPredictiveOfPosterior_detLikelihood3_of_manifold_support post3 L hL γ₁Star γ₂Star w
      hsupp3,
    bayesPredictiveOfPosterior_detLikelihood2_dirac post2 L hL γ₁Star γ₂Star w hpost2]

/-- **Robustness of ICON to Non-Identifiability and Degenerate Manifold Posteriors**:
for any three-parameter posterior probability measure supported on
`nonIdentifiableManifold γ₁Star γ₂Star`, the ICON conditional expectation operator
`iconRegressionOp` recovers the exact true solution
$\mathcal{L}((\gamma_1^\star, \gamma_2^\star), \tilde{y})$ without sampling from the degenerate
posterior manifold. -/
theorem iconRegressionOp_detLikelihood3_of_manifold_support
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [BorelSpace Z] [SecondCountableTopology Z] {N : ℕ}
    (post3 : Kernel (Fin N → Y × Z) (ℝ × ℝ × ℝ)) [IsSFiniteKernel post3]
    (L : (ℝ × ℝ) → Y → Z) (hL : Measurable (fun p : (ℝ × ℝ) × Y ↦ L p.1 p.2))
    (γ₁Star γ₂Star : ℝ) (w : Y × (Fin N → Y × Z))
    [IsProbabilityMeasure (post3 w.2)]
    (hsupp : post3 w.2 (nonIdentifiableManifold γ₁Star γ₂Star)ᶜ = 0) :
    iconRegressionOp (bayesPredictiveOfPosterior post3 (detLikelihood3 L hL)) w =
      L (γ₁Star, γ₂Star) w.1 := by
  rw [iconRegressionOp_apply,
    bayesPredictiveOfPosterior_detLikelihood3_of_manifold_support post3 L hL γ₁Star γ₂Star w hsupp,
    integral_dirac]

end NonIdentifiablePosteriorPredictive

/-! ### Subsection 5.2: Robustness of ICON to Partial and Noisy Observations -/

section DenoisingConditionalExpectation

/-- **Conditional Expectation Denoising Identity**:
for any integrable clean signal $u : \Omega \to Z$ and integrable additive observation noise
$\epsilon : \Omega \to Z$ whose conditional expectation given a sub-$\sigma$-algebra $m$ vanishes
almost everywhere ($\mu[\epsilon \mid m] =^{\mathrm{a.e.}}_\mu 0$), the conditional expectation of
the noisy observation $z = u + \epsilon$ coincides almost everywhere with the conditional
expectation of the clean signal $u$. -/
theorem condExp_add_noise_ae_eq {Ω Z : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {u ε : Ω → Z} (hu : Integrable u μ) (hε : Integrable ε μ)
    (hε_zero : μ[ε | m] =ᵐ[μ] 0) :
    μ[u + ε | m] =ᵐ[μ] μ[u | m] := by
  refine (condExp_add hu hε m).trans ?_
  filter_upwards [hε_zero] with ω hω
  simp [hω]

/-- On a probability space, if an integrable random variable $\epsilon : \Omega \to Z$ is
independent of a sub-$\sigma$-algebra $m \le m_0$, then its conditional expectation
$\mu[\epsilon \mid m]$ is almost everywhere equal to the constant function
$\int \epsilon\,\mathrm{d}\mu$. -/
theorem condExp_indep_ae_eq_const {Ω Z : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [mZ : MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    (hm : m ≤ m₀) {ε : Ω → Z} (hε : Integrable ε μ)
    (hindep : Indep m (mZ.comap ε) μ) :
    μ[ε | m] =ᵐ[μ] fun _ ↦ ∫ ω, ε ω ∂μ := by
  have : SigmaFinite (μ.trim hm) := isFiniteMeasure_trim hm |>.toSigmaFinite
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hε
    (fun s _ _ ↦ (integrable_const _).integrableOn) (fun s hs _ ↦ ?_)
    stronglyMeasurable_const.aestronglyMeasurable
  rw [setIntegral_const]
  exact (hindep.setIntegral_eq_smul hm hε.aestronglyMeasurable.aemeasurable hs
    aestronglyMeasurable_id).symm

/-- **Independent Zero-Mean Additive Noise Denoising Theorem**:
on a probability space $(\Omega, \mathcal{F}, \mu)$, if the additive query noise
$\epsilon : \Omega \to Z$ is integrable, independent of the conditioning prompt
sub-$\sigma$-algebra $m \le \mathcal{F}$, and has mean zero ($\int \epsilon\,\mathrm{d}\mu = 0$),
then $\mu[u + \epsilon \mid m] =^{\mathrm{a.e.}}_\mu \mu[u \mid m]$. -/
theorem condExp_add_indep_zero_mean_noise_ae_eq {Ω Z : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [mZ : MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    (hm : m ≤ m₀) {u ε : Ω → Z} (hu : Integrable u μ) (hε : Integrable ε μ)
    (hindep : Indep m (mZ.comap ε) μ) (hmean : ∫ ω, ε ω ∂μ = 0) :
    μ[u + ε | m] =ᵐ[μ] μ[u | m] := by
  refine condExp_add_noise_ae_eq hu hε ?_
  refine (condExp_indep_ae_eq_const hm hε hindep).trans ?_
  rw [hmean]
  rfl

/-- Predictive kernel of noisy observations $z = u + \epsilon$ obtained by convolving a clean
predictive kernel $\kappa_u : \mathrm{Kernel}\;(Y \times (\mathrm{Fin}\;N \to Y \times Z))\;Z$ with
an independent additive noise distribution $\nu_\epsilon$ on $Z$. -/
noncomputable def noisyPredictiveKernel {Y Z : Type*} [MeasurableSpace Y]
    [Add Z] [MeasurableSpace Z] {N : ℕ}
    (κ_u : Kernel (Y × (Fin N → Y × Z)) Z) (ν_ε : Measure Z) :
    Kernel (Y × (Fin N → Y × Z)) Z :=
  (κ_u ×ₖ Kernel.const (Y × (Fin N → Y × Z)) ν_ε).map (fun p : Z × Z ↦ p.1 + p.2)

theorem noisyPredictiveKernel_def {Y Z : Type*} [MeasurableSpace Y]
    [Add Z] [MeasurableSpace Z] {N : ℕ}
    (κ_u : Kernel (Y × (Fin N → Y × Z)) Z) (ν_ε : Measure Z) :
    noisyPredictiveKernel κ_u ν_ε =
      (κ_u ×ₖ Kernel.const (Y × (Fin N → Y × Z)) ν_ε).map (fun p : Z × Z ↦ p.1 + p.2) := by
  rfl

@[simp]
theorem noisyPredictiveKernel_apply {Y Z : Type*} [MeasurableSpace Y]
    [Add Z] [MeasurableSpace Z] [MeasurableAdd₂ Z] {N : ℕ}
    (κ_u : Kernel (Y × (Fin N → Y × Z)) Z) [IsSFiniteKernel κ_u]
    (ν_ε : Measure Z) [SFinite ν_ε] (w : Y × (Fin N → Y × Z)) :
    noisyPredictiveKernel κ_u ν_ε w =
      ((κ_u w).prod ν_ε).map (fun p : Z × Z ↦ p.1 + p.2) := by
  rw [noisyPredictiveKernel_def, Kernel.map_apply _ measurable_add, Kernel.prod_apply,
    Kernel.const_apply]

/-- **Kernel-Level ICON Denoising Identity**:
when the noisy observation predictive kernel is `noisyPredictiveKernel κ_u ν_ε` with a zero-mean
noise probability distribution $\nu_\epsilon$ ($\int e\,\mathrm{d}\nu_\epsilon(e) = 0$), the ICON
conditional expectation operator `iconRegressionOp` on the noisy predictive kernel equals the clean
conditional expectation operator `iconRegressionOp κ_u w`. -/
theorem iconRegressionOp_noisyPredictiveKernel_eq {Y Z : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z] {N : ℕ}
    (κ_u : Kernel (Y × (Fin N → Y × Z)) Z) [IsSFiniteKernel κ_u]
    (ν_ε : Measure Z) [IsProbabilityMeasure ν_ε]
    (w : Y × (Fin N → Y × Z)) [IsProbabilityMeasure (κ_u w)]
    (hu_int : Integrable (fun z : Z ↦ z) (κ_u w))
    (hε_int : Integrable (fun e : Z ↦ e) ν_ε)
    (hε_mean : ∫ e, e ∂ν_ε = 0) :
    iconRegressionOp (noisyPredictiveKernel κ_u ν_ε) w = iconRegressionOp κ_u w := by
  rw [iconRegressionOp_apply, iconRegressionOp_apply, noisyPredictiveKernel_apply]
  have h_fst : Integrable (fun p : Z × Z ↦ p.1) ((κ_u w).prod ν_ε) :=
    hu_int.comp_fst ν_ε
  have h_snd : Integrable (fun p : Z × Z ↦ p.2) ((κ_u w).prod ν_ε) :=
    hε_int.comp_snd (κ_u w)
  have h_map := integral_map (φ := fun p : Z × Z ↦ p.1 + p.2) (μ := (κ_u w).prod ν_ε)
    (f := fun z : Z ↦ z) measurable_add.aemeasurable aestronglyMeasurable_id
  rw [h_map, integral_add h_fst h_snd,
    integral_fun_fst (f := fun z : Z ↦ z), integral_fun_snd (f := fun e : Z ↦ e),
    probReal_univ, probReal_univ, one_smul, one_smul, hε_mean, add_zero]

end DenoisingConditionalExpectation

/-! ### Subsections 5.3 & 5.4: 1D Elliptic Poisson Dirichlet BVP and Uncertainty Quantification -/

/-- Homogeneous Dirichlet solution operator for the one-dimensional elliptic Poisson equation
$-u''(x) = k(x)$ on $x \in [0, 1]$ with $u(0) = 0$ and $u(1) = 0$, given by
$u_{\mathrm{hom}}(x) = x \int_0^1 \left(\int_0^s k(t)\,\mathrm{d}t\right)\mathrm{d}s -
\int_0^x \left(\int_0^s k(t)\,\mathrm{d}t\right)\mathrm{d}s$. -/
noncomputable def poissonHomogeneousSol (k : ℝ → ℝ) (x : ℝ) : ℝ :=
  x * (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..s, k t) -
    ∫ s in (0 : ℝ)..x, ∫ t in (0 : ℝ)..s, k t

theorem poissonHomogeneousSol_def (k : ℝ → ℝ) (x : ℝ) :
    poissonHomogeneousSol k x =
      x * (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..s, k t) -
        ∫ s in (0 : ℝ)..x, ∫ t in (0 : ℝ)..s, k t := by
  rfl

@[simp, grind =]
theorem poissonHomogeneousSol_zero (k : ℝ → ℝ) :
    poissonHomogeneousSol k 0 = 0 := by
  simp [poissonHomogeneousSol_def]

@[simp, grind =]
theorem poissonHomogeneousSol_one (k : ℝ → ℝ) :
    poissonHomogeneousSol k 1 = 0 := by
  simp [poissonHomogeneousSol_def]

/-- Exact Dirichlet solution operator for the one-dimensional elliptic Poisson boundary value
problem $-u''(x) = k(x)$ on $x \in [0, 1]$ with boundary conditions $u(0) = u_0$ and
$u(1) = u_1$. -/
noncomputable def poissonDirichletSol (k : ℝ → ℝ) (u₀ u₁ x : ℝ) : ℝ :=
  poissonHomogeneousSol k x + (1 - x) * u₀ + x * u₁

theorem poissonDirichletSol_def (k : ℝ → ℝ) (u₀ u₁ x : ℝ) :
    poissonDirichletSol k u₀ u₁ x =
      poissonHomogeneousSol k x + (1 - x) * u₀ + x * u₁ := by
  rfl

/-- At the left boundary $x = 0$, `poissonDirichletSol k u₀ u₁ 0` equals $u_0$ for every source term
$k$ and right boundary value $u_1$. -/
@[simp, grind =]
theorem poissonDirichletSol_zero (k : ℝ → ℝ) (u₀ u₁ : ℝ) :
    poissonDirichletSol k u₀ u₁ 0 = u₀ := by
  simp [poissonDirichletSol_def]

/-- At the right boundary $x = 1$, `poissonDirichletSol k u₀ u₁ 1` equals $u_1$ for every source
term $k$ and left boundary value $u_0$. -/
@[simp, grind =]
theorem poissonDirichletSol_one (k : ℝ → ℝ) (u₀ u₁ : ℝ) :
    poissonDirichletSol k u₀ u₁ 1 = u₁ := by
  simp [poissonDirichletSol_def]

/-- Exact linear sensitivity of `poissonDirichletSol` to variations in the right boundary value
$u_1$ while keeping the source term $k$ and left boundary value $u_0$ fixed. -/
theorem poissonDirichletSol_sub_right (k : ℝ → ℝ) (u₀ u₁ u₁' x : ℝ) :
    poissonDirichletSol k u₀ u₁ x - poissonDirichletSol k u₀ u₁' x = x * (u₁ - u₁') := by
  rw [poissonDirichletSol_def, poissonDirichletSol_def]
  ring

/-- Exact linear sensitivity of `poissonDirichletSol` to variations in the left boundary value
$u_0$ while keeping the source term $k$ and right boundary value $u_1$ fixed. -/
theorem poissonDirichletSol_sub_left (k : ℝ → ℝ) (u₀ u₀' u₁ x : ℝ) :
    poissonDirichletSol k u₀ u₁ x - poissonDirichletSol k u₀' u₁ x = (1 - x) * (u₀ - u₀') := by
  rw [poissonDirichletSol_def, poissonDirichletSol_def]
  ring

private lemma continuous_primitive_zero {k : ℝ → ℝ} (hk : Continuous k) :
    Continuous (fun s : ℝ ↦ ∫ t in (0 : ℝ)..s, k t) :=
  continuous_iff_continuousAt.mpr fun s ↦
    (hk.integral_hasStrictDerivAt 0 s).hasDerivAt.continuousAt

/-- First derivative of `poissonHomogeneousSol k` for any continuous source term
$k : \mathbb{R} \to \mathbb{R}$. -/
theorem hasDerivAt_poissonHomogeneousSol {k : ℝ → ℝ} (hk : Continuous k) (x : ℝ) :
    HasDerivAt (poissonHomogeneousSol k)
      ((∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..s, k t) - ∫ t in (0 : ℝ)..x, k t) x := by
  have hK_cont : Continuous (fun s : ℝ ↦ ∫ t in (0 : ℝ)..s, k t) :=
    continuous_primitive_zero hk
  have hd1 : HasDerivAt (fun y : ℝ ↦ y * ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..s, k t)
      (1 * ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..s, k t) x :=
    (hasDerivAt_id x).mul_const _
  rw [one_mul] at hd1
  have hd2 : HasDerivAt (fun y : ℝ ↦ ∫ s in (0 : ℝ)..y, ∫ t in (0 : ℝ)..s, k t)
      (∫ t in (0 : ℝ)..x, k t) x :=
    (hK_cont.integral_hasStrictDerivAt 0 x).hasDerivAt
  exact hd1.sub hd2

/-- First derivative of `poissonDirichletSol k u₀ u₁` for any continuous source term
$k : \mathbb{R} \to \mathbb{R}$. -/
theorem hasDerivAt_poissonDirichletSol {k : ℝ → ℝ} (hk : Continuous k) (u₀ u₁ x : ℝ) :
    HasDerivAt (poissonDirichletSol k u₀ u₁)
      ((∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..s, k t) - (∫ t in (0 : ℝ)..x, k t) - u₀ + u₁) x := by
  have hd_hom := hasDerivAt_poissonHomogeneousSol hk x
  have hd_left : HasDerivAt (fun y : ℝ ↦ (1 - y) * u₀) ((0 - 1) * u₀) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).mul_const u₀
  have hd_right : HasDerivAt (fun y : ℝ ↦ y * u₁) (1 * u₁) x :=
    (hasDerivAt_id x).mul_const u₁
  refine ((hd_hom.add hd_left).add hd_right).congr_deriv ?_
  ring

/-- Closed-form expression for `deriv (poissonDirichletSol k u₀ u₁)` for continuous source $k$. -/
theorem deriv_poissonDirichletSol {k : ℝ → ℝ} (hk : Continuous k) (u₀ u₁ x : ℝ) :
    deriv (poissonDirichletSol k u₀ u₁) x =
      (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..s, k t) - (∫ t in (0 : ℝ)..x, k t) - u₀ + u₁ :=
  (hasDerivAt_poissonDirichletSol hk u₀ u₁ x).deriv

/-- Second derivative of `poissonDirichletSol k u₀ u₁`: for every continuous source term
$k : \mathbb{R} \to \mathbb{R}$ and every $x \in \mathbb{R}$,
$\frac{\mathrm{d}^2}{\mathrm{d}x^2} \mathrm{poissonDirichletSol}(k, u_0, u_1)(x) = -k(x)$. -/
theorem deriv_deriv_poissonDirichletSol {k : ℝ → ℝ} (hk : Continuous k) (u₀ u₁ x : ℝ) :
    deriv (deriv (poissonDirichletSol k u₀ u₁)) x = -k x := by
  have h_eq : deriv (poissonDirichletSol k u₀ u₁) =
      fun y ↦ (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..s, k t) -
        (∫ t in (0 : ℝ)..y, k t) - u₀ + u₁ := by
    ext y
    exact deriv_poissonDirichletSol hk u₀ u₁ y
  rw [h_eq]
  have hd_int : HasDerivAt (fun y : ℝ ↦ ∫ t in (0 : ℝ)..y, k t) (k x) x :=
    (hk.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hd : HasDerivAt
      (fun y : ℝ ↦ (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..s, k t) -
        (∫ t in (0 : ℝ)..y, k t) - u₀ + u₁)
      (0 - k x - 0 + 0) x :=
    (((hasDerivAt_const x _).sub hd_int).sub (hasDerivAt_const x u₀)).add (hasDerivAt_const x u₁)
  rw [hd.deriv]
  ring

/-- The Dirichlet solution operator `poissonDirichletSol k u₀ u₁` satisfies the elliptic Poisson
equation $-u''(x) = k(x)$ pointwise on $\mathbb{R}$. -/
theorem neg_deriv_deriv_poissonDirichletSol {k : ℝ → ℝ} (hk : Continuous k) (u₀ u₁ x : ℝ) :
    -deriv (deriv (poissonDirichletSol k u₀ u₁)) x = k x := by
  rw [deriv_deriv_poissonDirichletSol hk u₀ u₁ x, neg_neg]

/-- `poissonDirichletSol k u₀ u₁` is an exact classical solution of the reaction-diffusion boundary
value problem predicate `IsReactionDiffusionBVPSol` on $[0, 1]$ with diffusion scale $a = 10$
(so $-\frac{1}{10} a u'' = -u''$) and zero reaction coefficient. -/
theorem isReactionDiffusionBVPSol_poissonDirichletSol {k : ℝ → ℝ} (hk : Continuous k)
    (u₀ u₁ : ℝ) :
    IsReactionDiffusionBVPSol 10 (fun _ ↦ 0) k u₀ u₁ (poissonDirichletSol k u₀ u₁) := by
  rw [isReactionDiffusionBVPSol_iff]
  refine ⟨fun x _ ↦ ?_, poissonDirichletSol_zero k u₀ u₁, poissonDirichletSol_one k u₀ u₁⟩
  rw [reactionDiffusionOp_apply, deriv_deriv_poissonDirichletSol hk u₀ u₁ x]
  ring

/-! ### Subsection 5.3: Elliptic Poisson PDE with Additive Spatial Offset Noise -/

/-- Under spatially constant zero-mean additive scalar noise $\epsilon \sim \mu_\epsilon$
($\int e\,\mathrm{d}\mu_\epsilon(e) = 0$), the pointwise predictive mean of the noisy observation
$z(x, e) = \mathrm{poissonDirichletSol}(k, u_0, u_1)(x) + e$ recovers the exact noise-free Poisson
solution $\mathrm{poissonDirichletSol}(k, u_0, u_1)(x)$ at every $x \in \mathbb{R}$. -/
theorem integral_poissonDirichletSol_add_offset_noise
    (k : ℝ → ℝ) (u₀ u₁ x : ℝ) (μ_ε : Measure ℝ) [IsProbabilityMeasure μ_ε]
    (hε_int : Integrable (fun e : ℝ ↦ e) μ_ε) (hε_mean : ∫ e, e ∂μ_ε = 0) :
    ∫ e, (poissonDirichletSol k u₀ u₁ x + e) ∂μ_ε = poissonDirichletSol k u₀ u₁ x := by
  rw [integral_add (integrable_const _) hε_int, integral_const, probReal_univ,
    one_smul, hε_mean, add_zero]

/-- Under spatially constant additive scalar noise $\epsilon \sim \mu_\epsilon$ with second moment
$\int e^2\,\mathrm{d}\mu_\epsilon(e) = \sigma^2$, the pointwise predictive variance of the noisy
Poisson observation around the clean solution is identically $\sigma^2$ at every spatial point
$x \in \mathbb{R}$. -/
theorem variance_poissonDirichletSol_add_offset_noise
    (k : ℝ → ℝ) (u₀ u₁ x σ : ℝ) (μ_ε : Measure ℝ)
    (hε_var : ∫ e, e ^ 2 ∂μ_ε = σ ^ 2) :
    ∫ e, ((poissonDirichletSol k u₀ u₁ x + e) - poissonDirichletSol k u₀ u₁ x) ^ 2 ∂μ_ε =
      σ ^ 2 := by
  simpa only [add_sub_cancel_left] using hε_var

/-- Calibration monotonicity of the spatially uniform predictive variance: as the noise standard
deviation $\sigma \ge 0$ decreases, the predictive variance $\sigma^2$ strictly contracts, and
vanishes at $\sigma = 0$. -/
theorem variance_poissonDirichletSol_add_offset_noise_strictMono
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁) (hlt : σ₁ < σ₂) :
    σ₁ ^ 2 < σ₂ ^ 2 :=
  sq_lt_sq.mpr (by rwa [abs_of_nonneg hσ₁, abs_of_pos (hσ₁.trans_lt hlt)])

/-! ### Subsection 5.4: Elliptic Poisson PDE with Random Right Boundary Condition -/

/-- **Zero Predictive Variance at the Left Boundary $x = 0$**:
because $\mathrm{poissonDirichletSol}(k, u_0, u_1)(0) = u_0$ is independent of the random right
boundary value $u_1$, the predictive variance at $x = 0$ under any right-boundary distribution
$\nu$ is identically zero. -/
theorem variance_poissonDirichletSol_randomRightBC_zero
    (k : ℝ → ℝ) (u₀ u_r : ℝ) (ν : Measure ℝ) :
    ∫ u₁, (poissonDirichletSol k u₀ u₁ 0 - poissonDirichletSol k u₀ u_r 0) ^ 2 ∂ν = 0 := by
  simp

/-- **Alignment of the Predictive Mean with the Expected Right Boundary Value $u_r$**:
if the right boundary value $u_1$ is distributed according to a probability measure $\nu$ with mean
$\int u_1\,\mathrm{d}\nu(u_1) = u_r$, then at every spatial point $x \in \mathbb{R}$ the expected
solution $\int \mathrm{poissonDirichletSol}(k, u_0, u_1)(x)\,\mathrm{d}\nu(u_1)$ equals the Poisson
solution $\mathrm{poissonDirichletSol}(k, u_0, u_r)(x)$ with right boundary condition $u_r$. -/
theorem integral_poissonDirichletSol_randomRightBC
    (k : ℝ → ℝ) (u₀ u_r x : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h_int : Integrable (fun u₁ : ℝ ↦ u₁) ν) (h_mean : ∫ u₁, u₁ ∂ν = u_r) :
    ∫ u₁, poissonDirichletSol k u₀ u₁ x ∂ν = poissonDirichletSol k u₀ u_r x := by
  have h_decomp :
      (fun u₁ : ℝ ↦ poissonDirichletSol k u₀ u₁ x) =
        fun u₁ : ℝ ↦ (poissonHomogeneousSol k x + (1 - x) * u₀) + x * u₁ := by
    ext u₁
    rw [poissonDirichletSol_def]
  rw [h_decomp, integral_add (integrable_const _) (h_int.const_mul x), integral_const,
    probReal_univ, one_smul, integral_const_mul, h_mean, ← poissonDirichletSol_def]

/-- **Quadratic Spatial Variance Profile Under a Random Right Boundary Condition**:
if the right boundary value $u_1$ has variance $\int (u_1 - u_r)^2\,\mathrm{d}\nu(u_1) = v_r$ around
$u_r$, then at every spatial coordinate $x \in \mathbb{R}$ the pointwise predictive variance around
$\mathrm{poissonDirichletSol}(k, u_0, u_r)(x)$ equals $x^2 v_r$. -/
theorem variance_poissonDirichletSol_randomRightBC
    (k : ℝ → ℝ) (u₀ u_r v_r x : ℝ) (ν : Measure ℝ)
    (h_var : ∫ u₁, (u₁ - u_r) ^ 2 ∂ν = v_r) :
    ∫ u₁, (poissonDirichletSol k u₀ u₁ x - poissonDirichletSol k u₀ u_r x) ^ 2 ∂ν =
      x ^ 2 * v_r := by
  have h_integrand :
      (fun u₁ : ℝ ↦ (poissonDirichletSol k u₀ u₁ x - poissonDirichletSol k u₀ u_r x) ^ 2) =
        fun u₁ : ℝ ↦ x ^ 2 * (u₁ - u_r) ^ 2 := by
    ext u₁
    rw [poissonDirichletSol_sub_right, mul_pow]
  rw [h_integrand, integral_const_mul, h_var]

/-- At the right boundary $x = 1$, the predictive variance equals the full right-boundary variance
$v_r = \int (u_1 - u_r)^2\,\mathrm{d}\nu(u_1)$. -/
theorem variance_poissonDirichletSol_randomRightBC_one
    (k : ℝ → ℝ) (u₀ u_r v_r : ℝ) (ν : Measure ℝ)
    (h_var : ∫ u₁, (u₁ - u_r) ^ 2 ∂ν = v_r) :
    ∫ u₁, (poissonDirichletSol k u₀ u₁ 1 - poissonDirichletSol k u₀ u_r 1) ^ 2 ∂ν = v_r := by
  rw [variance_poissonDirichletSol_randomRightBC k u₀ u_r v_r 1 ν h_var, one_pow, one_mul]

/-- **Bias-Variance Decomposition of the Pointwise QoI Prediction Error**:
for any probability distribution $\nu$ of the right boundary condition $u_1$ with mean $u_r$ and
variance $v_r$, and any deterministic point prediction $\hat{u}_x \in \mathbb{R}$ at spatial point
$x$, the expected squared QoI prediction error decomposes as
$\int (\mathrm{poissonDirichletSol}(k, u_0, u_1)(x) - \hat{u}_x)^2\,\mathrm{d}\nu(u_1) =
x^2 v_r + (\mathrm{poissonDirichletSol}(k, u_0, u_r)(x) - \hat{u}_x)^2$. -/
theorem mse_poissonDirichletSol_randomRightBC_decomp
    (k : ℝ → ℝ) (u₀ u_r v_r x uHat : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h_int1 : Integrable (fun u₁ : ℝ ↦ u₁) ν)
    (h_int2 : Integrable (fun u₁ : ℝ ↦ (u₁ - u_r) ^ 2) ν)
    (h_mean : ∫ u₁, u₁ ∂ν = u_r)
    (h_var : ∫ u₁, (u₁ - u_r) ^ 2 ∂ν = v_r) :
    ∫ u₁, (poissonDirichletSol k u₀ u₁ x - uHat) ^ 2 ∂ν =
      x ^ 2 * v_r + (poissonDirichletSol k u₀ u_r x - uHat) ^ 2 := by
  let b : ℝ := poissonDirichletSol k u₀ u_r x - uHat
  have h_sub_mean : ∫ u₁, (u₁ - u_r) ∂ν = 0 := by
    rw [integral_sub h_int1 (integrable_const u_r), h_mean, integral_const,
      probReal_univ, one_smul, sub_self]
  have h_expand :
      (fun u₁ : ℝ ↦ (poissonDirichletSol k u₀ u₁ x - uHat) ^ 2) =
        fun u₁ : ℝ ↦ (x ^ 2 * (u₁ - u_r) ^ 2 + (2 * x * b) * (u₁ - u_r)) + b ^ 2 := by
    ext u₁
    have hsplit :
        poissonDirichletSol k u₀ u₁ x - uHat =
          (poissonDirichletSol k u₀ u₁ x - poissonDirichletSol k u₀ u_r x) + b := by
      simp [b]
    rw [hsplit, poissonDirichletSol_sub_right]
    ring
  have h_int_sub : Integrable (fun u₁ : ℝ ↦ u₁ - u_r) ν :=
    h_int1.sub (integrable_const u_r)
  have h_int_lin : Integrable (fun u₁ : ℝ ↦ (2 * x * b) * (u₁ - u_r)) ν :=
    h_int_sub.const_mul (2 * x * b)
  have h_int_quad : Integrable (fun u₁ : ℝ ↦ x ^ 2 * (u₁ - u_r) ^ 2) ν :=
    h_int2.const_mul (x ^ 2)
  rw [h_expand,
    integral_add (f := fun u₁ : ℝ ↦ x ^ 2 * (u₁ - u_r) ^ 2 + (2 * x * b) * (u₁ - u_r))
      (g := fun _ : ℝ ↦ b ^ 2) (h_int_quad.add h_int_lin) (integrable_const (b ^ 2)),
    integral_add (f := fun u₁ : ℝ ↦ x ^ 2 * (u₁ - u_r) ^ 2)
      (g := fun u₁ : ℝ ↦ (2 * x * b) * (u₁ - u_r)) h_int_quad h_int_lin,
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
    h_var, h_sub_mean, mul_zero, add_zero]

/-- **Irreducible Lower Bound on the Expected Squared QoI Prediction Error**:
under a random right boundary condition with mean $u_r$ and variance $v_r$, the expected squared
prediction error of any deterministic point estimate $\hat{u}_x \in \mathbb{R}$ at $x$ is bounded
below by the output variance $x^2 v_r$. -/
theorem mse_poissonDirichletSol_randomRightBC_ge
    (k : ℝ → ℝ) (u₀ u_r v_r x uHat : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h_int1 : Integrable (fun u₁ : ℝ ↦ u₁) ν)
    (h_int2 : Integrable (fun u₁ : ℝ ↦ (u₁ - u_r) ^ 2) ν)
    (h_mean : ∫ u₁, u₁ ∂ν = u_r)
    (h_var : ∫ u₁, (u₁ - u_r) ^ 2 ∂ν = v_r) :
    x ^ 2 * v_r ≤ ∫ u₁, (poissonDirichletSol k u₀ u₁ x - uHat) ^ 2 ∂ν := by
  rw [mse_poissonDirichletSol_randomRightBC_decomp k u₀ u_r v_r x uHat ν h_int1 h_int2 h_mean
    h_var]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- **Strict Positivity of the Saturated QoI Prediction Error**:
whenever the right-boundary distribution has positive variance $v_r > 0$ and $x \neq 0$, the
expected squared QoI prediction error of every deterministic point predictor $\hat{u}_x$ is
strictly positive ($\ge x^2 v_r > 0$) and cannot converge to zero. -/
theorem mse_poissonDirichletSol_randomRightBC_pos
    (k : ℝ → ℝ) (u₀ u_r v_r x uHat : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h_int1 : Integrable (fun u₁ : ℝ ↦ u₁) ν)
    (h_int2 : Integrable (fun u₁ : ℝ ↦ (u₁ - u_r) ^ 2) ν)
    (h_mean : ∫ u₁, u₁ ∂ν = u_r)
    (h_var : ∫ u₁, (u₁ - u_r) ^ 2 ∂ν = v_r)
    (hv_r : 0 < v_r) (hx : x ≠ 0) :
    0 < ∫ u₁, (poissonDirichletSol k u₀ u₁ x - uHat) ^ 2 ∂ν :=
  lt_of_lt_of_le (mul_pos (sq_pos_of_ne_zero hx) hv_r)
    (mse_poissonDirichletSol_randomRightBC_ge k u₀ u_r v_r x uHat ν h_int1 h_int2 h_mean h_var)

/-- Mean of the uniform right-boundary distribution $\mathcal{U}[u_r - \delta, u_r + \delta]$ on
$[u_r - \delta, u_r + \delta]$ for $\delta \neq 0$:
$\frac{1}{2\delta} \int_{u_r - \delta}^{u_r + \delta} u_1\,\mathrm{d}u_1 = u_r$. -/
theorem uniformRightBC_mean (u_r : ℝ) {δ : ℝ} (hδ : δ ≠ 0) :
    (2 * δ)⁻¹ * (∫ u₁ in (u_r - δ)..(u_r + δ), u₁) = u_r := by
  have hderiv : ∀ x ∈ uIcc (u_r - δ) (u_r + δ), HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
    intro x _
    have hd : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) (((2 : ℕ) * x ^ (2 - 1)) / 2) x :=
      (hasDerivAt_pow 2 x).div_const 2
    refine hd.congr_deriv ?_
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (continuous_id.intervalIntegrable _ _)]
  have h2δ : 2 * δ ≠ 0 := mul_ne_zero two_ne_zero hδ
  calc
    (2 * δ)⁻¹ * ((u_r + δ) ^ 2 / 2 - (u_r - δ) ^ 2 / 2)
      = (2 * δ)⁻¹ * ((2 * δ) * u_r) := by ring
    _ = u_r := inv_mul_cancel_left₀ h2δ u_r

/-- Variance of the uniform right-boundary distribution $\mathcal{U}[u_r - \delta, u_r + \delta]$
for $\delta \neq 0$:
$\frac{1}{2\delta} \int_{u_r - \delta}^{u_r + \delta} (u_1 - u_r)^2\,\mathrm{d}u_1 =
\frac{\delta^2}{3}$. -/
theorem uniformRightBC_variance (u_r : ℝ) {δ : ℝ} (hδ : δ ≠ 0) :
    (2 * δ)⁻¹ * (∫ u₁ in (u_r - δ)..(u_r + δ), (u₁ - u_r) ^ 2) = δ ^ 2 / 3 := by
  have hderiv : ∀ x ∈ uIcc (u_r - δ) (u_r + δ),
      HasDerivAt (fun y : ℝ ↦ (y - u_r) ^ 3 / 3) ((x - u_r) ^ 2) x := by
    intro x _
    have hsub : HasDerivAt (fun y : ℝ ↦ y - u_r) (1 - 0) x :=
      (hasDerivAt_id x).sub (hasDerivAt_const x u_r)
    have hpow : HasDerivAt (fun y : ℝ ↦ (y - u_r) ^ 3 / 3)
        (((3 : ℕ) * (x - u_r) ^ (3 - 1) * (1 - 0)) / 3) x :=
      (hsub.pow 3).div_const 3
    refine hpow.congr_deriv ?_
    push_cast
    ring
  have hcont : Continuous (fun y : ℝ ↦ (y - u_r) ^ 2) :=
    (continuous_id.sub continuous_const).pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have h2δ : 2 * δ ≠ 0 := mul_ne_zero two_ne_zero hδ
  calc
    (2 * δ)⁻¹ * (((u_r + δ - u_r) ^ 3 / 3) - ((u_r - δ - u_r) ^ 3 / 3))
      = (2 * δ)⁻¹ * ((2 * δ) * (δ ^ 2 / 3)) := by ring
    _ = δ ^ 2 / 3 := inv_mul_cancel_left₀ h2δ (δ ^ 2 / 3)

/-- For $\delta \neq 0$, the uniform right-boundary variance $\delta^2 / 3$ is strictly positive. -/
theorem uniformRightBC_variance_pos (u_r : ℝ) {δ : ℝ} (hδ : δ ≠ 0) :
    0 < (2 * δ)⁻¹ * (∫ u₁ in (u_r - δ)..(u_r + δ), (u₁ - u_r) ^ 2) := by
  rw [uniformRightBC_variance u_r hδ]
  exact div_pos (sq_pos_of_ne_zero hδ) (by norm_num)

/-- Integrated $L^2(0, 1)$ spatial predictive variance across the domain $[0, 1]$ under a uniform
right boundary condition $u_1 \mid u_r \sim \mathcal{U}[u_r - \delta, u_r + \delta]$:
$\int_0^1 x^2 \frac{\delta^2}{3}\,\mathrm{d}x = \frac{\delta^2}{9}$. -/
theorem integrated_uniformRightBC_spatial_variance (δ : ℝ) :
    (∫ x in (0 : ℝ)..1, x ^ 2 * (δ ^ 2 / 3)) = δ ^ 2 / 9 := by
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ ↦ y ^ 3 * (δ ^ 2 / 9)) (x ^ 2 * (δ ^ 2 / 3)) x := by
    intro x _
    have hd : HasDerivAt (fun y : ℝ ↦ y ^ 3 * (δ ^ 2 / 9))
        (((3 : ℕ) * x ^ (3 - 1)) * (δ ^ 2 / 9)) x :=
      (hasDerivAt_pow 3 x).mul_const (δ ^ 2 / 9)
    refine hd.congr_deriv ?_
    push_cast
    ring
  have hcont : Continuous (fun x : ℝ ↦ x ^ 2 * (δ ^ 2 / 3)) :=
    (continuous_pow 2).mul continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  ring

/-- For $\delta \neq 0$, the integrated $L^2(0, 1)$ spatial predictive variance $\delta^2 / 9$ is
strictly positive. -/
theorem integrated_uniformRightBC_spatial_variance_pos {δ : ℝ} (hδ : δ ≠ 0) :
    0 < ∫ x in (0 : ℝ)..1, x ^ 2 * (δ ^ 2 / 3) := by
  rw [integrated_uniformRightBC_spatial_variance δ]
  exact div_pos (sq_pos_of_ne_zero hδ) (by norm_num)

end Papers.arxiv_2509_05186
