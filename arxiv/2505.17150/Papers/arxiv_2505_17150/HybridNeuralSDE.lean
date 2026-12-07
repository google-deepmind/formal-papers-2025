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

public import Papers.arxiv_2505_17150.LinearPriorOU
public import Papers.arxiv_2505_17150.VariationalInference
public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

/-!
# Hybrid Linear + Non-Linear Residual Neural SDEs, MA-fBM Extension, and Experimental Architecture

This module formalizes Section 3.2 and the mathematical components of
Section 4 (*Experiments*) of Rembert Daems, Manfred Opper, Guillaume Crevecoeur, and Tolga Birdal,
*Efficient Training of Neural SDEs Using Stochastic Optimal Control* (`arXiv:2505.17150v1`), under
standard Lean axioms:

1. **Hybrid prior SDE with linear + residual non-linear drift and diffusion
   (Section 3.2, Eq. (12))**:
   $$\mathrm{d}X(t) = \bigl(-\lambda_\theta X(t) + \eta_\theta + b_\theta(X(t))\bigr)\,\mathrm{d}t
     + \bigl(\varsigma_\theta + \sigma_\theta(X(t))\bigr)\,\mathrm{d}B(t)$$
   (`Papers.arxiv_2505_17150.hybridPriorDrift1D`,
   `Papers.arxiv_2505_17150.hybridPriorDiffusion1D`,
   `Papers.arxiv_2505_17150.IsHybridPriorBMSDE1D`), and its exact reduction to the linear
   Ornstein–Uhlenbeck prior SDE when the residual terms vanish ($b_\theta = 0, \sigma_\theta = 0$).
2. **Hybrid control decomposition (Section 3.2, Eq. (13))**:
   $$u(\tilde{X}(t), t) = u_c(\tilde{X}(t), t) + u_\phi(\tilde{X}(t), t)$$
   where $u_c$ is the future-filtered analytical linear optimal control
   (`linearOptimalControl1DFutureVec`, Eq. (3), Proposition 2, Eqs. (4)–(5)) depending on
   $(\lambda_\theta, \eta_\theta, \varsigma_\theta)$ (Eqs. (9) and (11)) over the active future
   observations $\{i \in \iota \mid T_i > t\}$, and $u_\phi$ is a residual non-linear control term
   (`Papers.arxiv_2505_17150.hybridControl`, `Papers.arxiv_2505_17150.hybridControl1DVec`,
   `Papers.arxiv_2505_17150.hybridControl1DVec_eq_of_lt`,
   `Papers.arxiv_2505_17150.hybridControl1DVec_eq_residual_of_le`,
   `Papers.arxiv_2505_17150.IsHybridPosteriorBMSDE1D`):
   - Coordinate decomposition of the controlled hybrid posterior drift
     (`Papers.arxiv_2505_17150.hybridPosteriorDrift1D_ofLp`).
   - Reduction of the hybrid posterior SDE at zero residuals ($b_\theta = 0, \sigma_\theta = 0,
     u_\phi = 0$) to the linear prior SDE steered by the analytical optimal control $u_c$
     (`Papers.arxiv_2505_17150.isHybridPosteriorBMSDE1D_zero_residual_iff`).
   - Quadratic control energy decomposition for $u = u_c + u_\phi$
     (`Papers.arxiv_2505_17150.norm_sq_hybridControl_eq`,
     `Papers.arxiv_2505_17150.bmsdeControlEnergy_hybridControl_zero_residual`) and initialization
     of the hybrid ELBO at the closed-form linear optimal control when $u_\phi = 0$
     (`Papers.arxiv_2505_17150.bmsdeELBO_hybridControl_zero_residual`).
3. **Tractable linear marginal log-likelihood and variational optimality of the linear component
   (Section 3.2, lines 235–244)**:
   - Closed-form tractable log-likelihood objective
     $\log \mathcal{N}(\mathbf{O}; \mathbf{m}_x(\lambda_\theta, \eta_\theta),
     \mathbf{C}(\lambda_\theta, \varsigma_\theta) + \boldsymbol{\Sigma}_0)$ for initializing
     $(\lambda_\theta, \eta_\theta, \varsigma_\theta)$ without solving SDEs
     (`Papers.arxiv_2505_17150.linearMarginalLogLikelihood1D`,
     `Papers.arxiv_2505_17150.linearMarginalLogLikelihood1D_eq_closedForm`).
   - Variational optimality of the exact Bayes-tilted posterior in the ELBO gap identity for any
     upper-bounded log-likelihood sum, including $\boldsymbol{\Sigma}_0 = 0.1^2 \mathbf{I}$
     (`Papers.arxiv_2505_17150.bmsdeELBO_tilted_eq_log_marginalLikelihood`).
4. **Extension to Markov-approximated fractional Brownian motion (MA-fBM,
   Section 3.2, lines 245–248) and Section 4 experimental architecture
   (lines 250–261)**:
   - Enlarged $K$-dimensional Markov-approximate fBM state space driven by a shared 1-channel
     Brownian motion (`Papers.arxiv_2505_17150.maFbmHybridPriorDrift`,
     `Papers.arxiv_2505_17150.maFbmHybridPriorDiffusion`,
     `Papers.arxiv_2505_17150.IsMaFbmHybridPriorBMSDE`,
     `Papers.arxiv_2505_17150.IsMaFbmHybridPosteriorBMSDE`).
   - Isotropic observation noise covariance
     $\boldsymbol{\Sigma}_0 = \sigma_{\mathrm{obs}}^2 \mathbf{I}$
     (`Papers.arxiv_2505_17150.isotropicObsCov`,
     `Papers.arxiv_2505_17150.posDef_isotropicObsCov`,
     `Papers.arxiv_2505_17150.posDef_linearPriorCov_add_isotropicObsCov`), canonical three-layer
     $\tanh$ neural network architecture via `TauCeti.Neuromanifold.MLPSpec`
     (`Papers.arxiv_2505_17150.threeLayerTanhMLPSpec`,
     `Papers.arxiv_2505_17150.threeLayerTanhEval1D`,
     `Papers.arxiv_2505_17150.threeLayerTanhEval1D_zero_output`), and a complete joint
     non-vacuity witness on canonical Wiener space together with a continuous fractional Brownian
     motion of Hurst index $H = 0.65$
     (`Papers.arxiv_2505_17150.exists_hybrid_neural_sde_optimal_control_witness`).

## Main declarations

- `Papers.arxiv_2505_17150.hybridPriorDrift1D`,
  `Papers.arxiv_2505_17150.hybridPriorDiffusion1D`,
  `Papers.arxiv_2505_17150.IsHybridPriorBMSDE1D`: Eq. (12) hybrid prior SDE.
- `Papers.arxiv_2505_17150.hybridControl`, `Papers.arxiv_2505_17150.hybridControl1DVec`,
  `Papers.arxiv_2505_17150.hybridControl1DVec_eq_of_lt`,
  `Papers.arxiv_2505_17150.hybridControl1DVec_eq_residual_of_le`,
  `Papers.arxiv_2505_17150.IsHybridPosteriorBMSDE1D`: Eq. (13) hybrid control decomposition with
  dynamic future-observation filtering and controlled posterior SDE.
- `Papers.arxiv_2505_17150.isHybridPosteriorBMSDE1D_zero_residual_iff`,
  `Papers.arxiv_2505_17150.bmsdeELBO_hybridControl_zero_residual`: reduction and initialization
  at the analytical linear optimal control when residual networks vanish.
- `Papers.arxiv_2505_17150.linearMarginalLogLikelihood1D`,
  `Papers.arxiv_2505_17150.linearMarginalLogLikelihood1D_eq_closedForm`: tractable linear
  marginal log-likelihood for initializing $(\lambda_\theta, \eta_\theta, \varsigma_\theta)$.
- `Papers.arxiv_2505_17150.bmsdeELBO_tilted_eq_log_marginalLikelihood`: exact ELBO optimality at
  zero posterior KL gap.
- `Papers.arxiv_2505_17150.IsMaFbmHybridPriorBMSDE`,
  `Papers.arxiv_2505_17150.IsMaFbmHybridPosteriorBMSDE`: Markov-approximated fBM enlarged
  state-space SDEs driven by a shared Brownian motion.
- `Papers.arxiv_2505_17150.isotropicObsCov`, `Papers.arxiv_2505_17150.posDef_isotropicObsCov`,
  `Papers.arxiv_2505_17150.threeLayerTanhMLPSpec`,
  `Papers.arxiv_2505_17150.threeLayerTanhEval1D`,
  `Papers.arxiv_2505_17150.exists_hybrid_neural_sde_optimal_control_witness`: Section 4
  experimental setup and joint non-vacuity theorem.

## Source correspondence

- `main.tex` (Section 3.2 and Section 4):
  - Eq. (12) (line 225): `hybridPriorDrift1D`, `hybridPriorDiffusion1D`,
    `hybridPriorDrift1DVec`, `hybridPriorDiffusion1DMat`, `IsHybridPriorBMSDE1D`.
  - Eq. (13) (line 231): `hybridControl`, `hybridControl1DVec`, `hybridControl1DVec_eq_of_lt`,
    `hybridControl1DVec_eq_residual_of_le`, `IsHybridPosteriorBMSDE1D`,
    `hybridPosteriorDrift1D_ofLp`, `isHybridPosteriorBMSDE1D_zero_residual_iff`,
    `norm_sq_hybridControl_eq`, `bmsdeControlEnergy_hybridControl_zero_residual`,
    `bmsdeELBO_hybridControl_zero_residual`.
  - Tractable linear log-likelihood & ELBO optimality (lines 235–244):
    `linearMarginalLogLikelihood1D`, `linearMarginalLogLikelihood1D_eq_closedForm`,
    `bmsdeELBO_tilted_eq_log_marginalLikelihood`.
  - Extension to MA-fBM (lines 245–248): `maFbmHybridPriorDrift`, `maFbmHybridPriorDiffusion`,
    `IsMaFbmHybridPriorBMSDE`, `IsMaFbmHybridPosteriorBMSDE`.
  - Section 4 experimental architecture (lines 250–261): `isotropicObsCov`,
    `posDef_isotropicObsCov`, `posDef_linearPriorCov_add_isotropicObsCov`,
    `threeLayerTanhMLPSpec`, `threeLayerTanhEval1D`, `threeLayerTanhEval1D_zero_output`,
    `exists_hybrid_neural_sde_optimal_control_witness`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Matrix Real Filter Set Finset TauCeti
  TauCeti.Probability TauCeti.Neuromanifold
open scoped NNReal ENNReal Topology Matrix RealInnerProductSpace

namespace Papers.arxiv_2505_17150

/-! ### 1. Equation 12: Hybrid Prior SDE with Linear and Residual Non-Linear Terms -/

section HybridPriorSDE

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **1D hybrid prior drift (Section 3.2, Eq. (12))**:
$$b_{\mathrm{hyb}}(x) = -\lambda_\theta x + \eta_\theta + b_\theta(x),$$
combining the linear Ornstein–Uhlenbeck drift $-\lambda_\theta x + \eta_\theta$ with a residual
non-linear drift $b_\theta : \mathbb{R} \to \mathbb{R}$. -/
def hybridPriorDrift1D (lam_θ η_θ : ℝ) (b_θ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -lam_θ * x + η_θ + b_θ x

@[simp]
theorem hybridPriorDrift1D_apply (lam_θ η_θ : ℝ) (b_θ : ℝ → ℝ) (x : ℝ) :
    hybridPriorDrift1D lam_θ η_θ b_θ x = -lam_θ * x + η_θ + b_θ x := by
  rw [hybridPriorDrift1D]

/-- Decomposition of `hybridPriorDrift1D` into `linearPriorDrift1D` plus residual `b_θ`. -/
theorem hybridPriorDrift1D_eq_linear_add_residual (lam_θ η_θ : ℝ) (b_θ : ℝ → ℝ) (x : ℝ) :
    hybridPriorDrift1D lam_θ η_θ b_θ x = linearPriorDrift1D lam_θ η_θ x + b_θ x := by
  rw [hybridPriorDrift1D_apply, linearPriorDrift1D_apply]

/-- When the residual drift vanishes ($b_\theta = 0$), `hybridPriorDrift1D` reduces to
`linearPriorDrift1D`. -/
@[simp]
theorem hybridPriorDrift1D_zero_residual (lam_θ η_θ : ℝ) :
    hybridPriorDrift1D lam_θ η_θ 0 = linearPriorDrift1D lam_θ η_θ := by
  ext x; simp

/-- **1D hybrid prior diffusion (Section 3.2, Eq. (12))**:
$$\sigma_{\mathrm{hyb}}(x) = \varsigma_\theta + \sigma_\theta(x),$$
combining the constant linear diffusion $\varsigma_\theta$ with a state-dependent residual
diffusion $\sigma_\theta : \mathbb{R} \to \mathbb{R}$. -/
def hybridPriorDiffusion1D (ς_θ : ℝ) (σ_θ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ς_θ + σ_θ x

@[simp]
theorem hybridPriorDiffusion1D_apply (ς_θ : ℝ) (σ_θ : ℝ → ℝ) (x : ℝ) :
    hybridPriorDiffusion1D ς_θ σ_θ x = ς_θ + σ_θ x := by
  rw [hybridPriorDiffusion1D]

/-- When the residual diffusion vanishes ($\sigma_\theta = 0$), `hybridPriorDiffusion1D` reduces to
the constant diffusion $\varsigma_\theta$. -/
theorem hybridPriorDiffusion1D_zero_residual (ς_θ : ℝ) (x : ℝ) :
    hybridPriorDiffusion1D ς_θ 0 x = ς_θ := by
  simp

/-- `EuclideanSpace ℝ (Fin 1)` vector drift wrapper for the 1D hybrid prior SDE (Eq. (12)). -/
def hybridPriorDrift1DVec (lam_θ η_θ : ℝ) (b_θ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) (_t : ℝ≥0) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ hybridPriorDrift1D lam_θ η_θ b_θ (x.ofLp 0))

@[simp]
theorem hybridPriorDrift1DVec_ofLp (lam_θ η_θ : ℝ) (b_θ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ≥0) (i : Fin 1) :
    (hybridPriorDrift1DVec lam_θ η_θ b_θ x t).ofLp i =
      hybridPriorDrift1D lam_θ η_θ b_θ (x.ofLp 0) := by
  rw [hybridPriorDrift1DVec]

/-- `Matrix (Fin 1) (Fin 1) ℝ` diffusion matrix wrapper for the 1D hybrid prior SDE
(Eq. (12)). -/
def hybridPriorDiffusion1DMat (ς_θ : ℝ) (σ_θ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) (_t : ℝ≥0) : Matrix (Fin 1) (Fin 1) ℝ :=
  fun _ _ ↦ hybridPriorDiffusion1D ς_θ σ_θ (x.ofLp 0)

@[simp]
theorem hybridPriorDiffusion1DMat_apply (ς_θ : ℝ) (σ_θ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ≥0) (i j : Fin 1) :
    hybridPriorDiffusion1DMat ς_θ σ_θ x t i j =
      hybridPriorDiffusion1D ς_θ σ_θ (x.ofLp 0) := by
  rw [hybridPriorDiffusion1DMat]

/-- **Hybrid 1D prior BMSDE predicate (Section 3.2, Eq. (12))**:
$$\mathrm{d}X(t) = \bigl(-\lambda_\theta X(t) + \eta_\theta + b_\theta(X(t))\bigr)\,\mathrm{d}t
  + \bigl(\varsigma_\theta + \sigma_\theta(X(t))\bigr)\,\mathrm{d}W(t).$$ -/
def IsHybridPriorBMSDE1D (ℱ : Filtration ℝ≥0 mΩ) (W : Fin 1 → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (lam_θ η_θ ς_θ : ℝ) (b_θ σ_θ : ℝ → ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)) (X₀ : Ω → EuclideanSpace ℝ (Fin 1)) : Prop :=
  IsPriorBMSDE ℱ W P hW
    (hybridPriorDrift1DVec lam_θ η_θ b_θ)
    (hybridPriorDiffusion1DMat ς_θ σ_θ) X X₀

end HybridPriorSDE

/-! ### 2. Equation 13: Hybrid Control Decomposition and Posterior SDE -/

section HybridControlAndPosterior

variable {Ω D B ι : Type*} {mΩ : MeasurableSpace Ω}

/-- **Hybrid control decomposition (Section 3.2, Eq. (13))**:
$$u(x, t) = u_c(x, t) + u_\phi(x, t),$$
where $u_c$ is the analytical linear optimal control and $u_\phi$ is the residual non-linear
control term. -/
def hybridControl (u_c u_φ : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ B)
    (x : EuclideanSpace ℝ D) (t : ℝ≥0) : EuclideanSpace ℝ B :=
  u_c x t + u_φ x t

@[simp]
theorem hybridControl_apply (u_c u_φ : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ B)
    (x : EuclideanSpace ℝ D) (t : ℝ≥0) :
    hybridControl u_c u_φ x t = u_c x t + u_φ x t := by
  rw [hybridControl]

/-- At zero residual control ($u_\phi = 0$), the hybrid control coincides with the analytical
linear optimal control $u_c$. -/
@[simp]
theorem hybridControl_zero_residual (u_c : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ B) :
    hybridControl u_c 0 = u_c := by
  ext x t i
  simp [hybridControl]

/-- **1D hybrid control vector (Section 3.2, Eq. (13))** combining the dynamically
future-filtered 1D linear optimal control `linearOptimalControl1DFutureVec lam_θ η_θ ς_θ T S₀ O`
(restricting at each time $t$ to observations $\{i \in \iota \mid T_i > t\}$ per Eq. (3)) with a
scalar residual non-linear control `u_φ : ℝ → ℝ≥0 → ℝ`. -/
def hybridControl1DVec [Fintype ι] [DecidableEq ι]
    (lam_θ η_θ ς_θ : ℝ) (T : ι → ℝ) (S₀ : Matrix ι ι ℝ) (O : EuclideanSpace ℝ ι)
    (u_φ : ℝ → ℝ≥0 → ℝ) (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ≥0) :
    EuclideanSpace ℝ (Fin 1) :=
  hybridControl (linearOptimalControl1DFutureVec lam_θ η_θ ς_θ T S₀ O)
    (fun y s ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ u_φ (y.ofLp 0) s)) x t

@[simp]
theorem hybridControl1DVec_ofLp [Fintype ι] [DecidableEq ι]
    (lam_θ η_θ ς_θ : ℝ) (T : ι → ℝ) (S₀ : Matrix ι ι ℝ) (O : EuclideanSpace ℝ ι)
    (u_φ : ℝ → ℝ≥0 → ℝ) (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ≥0) (k : Fin 1) :
    (hybridControl1DVec lam_θ η_θ ς_θ T S₀ O u_φ x t).ofLp k =
      linearOptimalControl1DFuture lam_θ η_θ ς_θ T S₀ O t (x.ofLp 0) +
        u_φ (x.ofLp 0) t := by
  simp [hybridControl1DVec]

/-- Whenever all observations lie strictly in the future ($t < T_i$ for all $i$),
`hybridControl1DVec` agrees with `linearOptimalControl1DVec + u_φ`. -/
theorem hybridControl1DVec_eq_of_lt [Fintype ι] [DecidableEq ι]
    (lam_θ η_θ ς_θ : ℝ) (T : ι → ℝ) (S₀ : Matrix ι ι ℝ) (O : EuclideanSpace ℝ ι)
    (u_φ : ℝ → ℝ≥0 → ℝ) (x : EuclideanSpace ℝ (Fin 1)) {t : ℝ≥0}
    (hT : ∀ i : ι, (t : ℝ) < T i) :
    hybridControl1DVec lam_θ η_θ ς_θ T S₀ O u_φ x t =
      hybridControl (linearOptimalControl1DVec lam_θ η_θ ς_θ T S₀ O)
        (fun y s ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ u_φ (y.ofLp 0) s)) x t := by
  rw [hybridControl1DVec, hybridControl_apply, hybridControl_apply,
    linearOptimalControl1DFutureVec_eq_linearOptimalControl1DVec lam_θ η_θ ς_θ T S₀ O x hT]

/-- Once all observation times have elapsed ($T_i \le t$ for all $i$), the analytical linear
control vanishes and `hybridControl1DVec` reduces to the residual control $u_\phi$. -/
theorem hybridControl1DVec_eq_residual_of_le [Fintype ι] [DecidableEq ι]
    (lam_θ η_θ ς_θ : ℝ) (T : ι → ℝ) (S₀ : Matrix ι ι ℝ) (O : EuclideanSpace ℝ ι)
    (u_φ : ℝ → ℝ≥0 → ℝ) (x : EuclideanSpace ℝ (Fin 1)) {t : ℝ≥0}
    (hT : ∀ i : ι, T i ≤ (t : ℝ)) :
    hybridControl1DVec lam_θ η_θ ς_θ T S₀ O u_φ x t =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ u_φ (x.ofLp 0) t) := by
  rw [hybridControl1DVec, hybridControl_apply,
    linearOptimalControl1DFutureVec_eq_zero_of_le lam_θ η_θ ς_θ T S₀ O x hT, zero_add]

/-- **Hybrid 1D controlled posterior BMSDE (Section 3.2, Eqs. (12)–(13))**:
the variational posterior SDE associated with the hybrid prior (Eq. (12)) steered by the
decomposed hybrid control $u = u_c + u_\phi$ (Eq. (13)). -/
def IsHybridPosteriorBMSDE1D [Fintype ι] [DecidableEq ι]
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin 1 → ℝ≥0 → Ω → ℝ) (Q : Measure Ω)
    (hW : IsFilteredIndepPreBrownian ℱ W Q)
    (lam_θ η_θ ς_θ : ℝ) (b_θ σ_θ : ℝ → ℝ)
    (T : ι → ℝ) (S₀ : Matrix ι ι ℝ) (O : EuclideanSpace ℝ ι)
    (u_φ : ℝ → ℝ≥0 → ℝ)
    (X_tilde : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1))
    (X₀ : Ω → EuclideanSpace ℝ (Fin 1)) : Prop :=
  IsPosteriorBMSDE ℱ W Q hW
    (hybridPriorDrift1DVec lam_θ η_θ b_θ)
    (hybridPriorDiffusion1DMat ς_θ σ_θ)
    (hybridControl1DVec lam_θ η_θ ς_θ T S₀ O u_φ)
    X_tilde X₀

/-- Coordinate formula for the controlled posterior drift of the 1D hybrid neural SDE:
$$\bigl(-\lambda_\theta x + \eta_\theta + b_\theta(x)\bigr)
  + \bigl(\varsigma_\theta + \sigma_\theta(x)\bigr)
    \bigl(u_c(x, t) + u_\phi(x, t)\bigr).$$ -/
theorem hybridPosteriorDrift1D_ofLp [Fintype ι] [DecidableEq ι]
    (lam_θ η_θ ς_θ : ℝ) (b_θ σ_θ : ℝ → ℝ)
    (T : ι → ℝ) (S₀ : Matrix ι ι ℝ) (O : EuclideanSpace ℝ ι)
    (u_φ : ℝ → ℝ≥0 → ℝ) (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ≥0) (i : Fin 1) :
    (bmsdePosteriorDrift
        (hybridPriorDrift1DVec lam_θ η_θ b_θ)
        (hybridPriorDiffusion1DMat ς_θ σ_θ)
        (hybridControl1DVec lam_θ η_θ ς_θ T S₀ O u_φ) x t).ofLp i =
      (-lam_θ * x.ofLp 0 + η_θ + b_θ (x.ofLp 0)) +
        (ς_θ + σ_θ (x.ofLp 0)) *
          (linearOptimalControl1DFuture lam_θ η_θ ς_θ T S₀ O t (x.ofLp 0) +
            u_φ (x.ofLp 0) t) := by
  rw [bmsdePosteriorDrift_ofLp, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  simp

/-- **Zero-residual reduction of the hybrid posterior SDE (Section 3.2)**:
when the residual neural networks vanish ($b_\theta = 0, \sigma_\theta = 0, u_\phi = 0$), the
hybrid posterior SDE reduces to the purely linear Ornstein–Uhlenbeck prior SDE steered by the
future-filtered analytical optimal control $u_c = \mathrm{linearOptimalControl1DFutureVec}$. -/
theorem isHybridPosteriorBMSDE1D_zero_residual_iff [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 1 → ℝ≥0 → Ω → ℝ} {Q : Measure Ω}
    {hW : IsFilteredIndepPreBrownian ℱ W Q}
    {lam_θ η_θ ς_θ : ℝ} {T : ι → ℝ} {S₀ : Matrix ι ι ℝ} {O : EuclideanSpace ℝ ι}
    {X_tilde : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)}
    {X₀ : Ω → EuclideanSpace ℝ (Fin 1)} :
    IsHybridPosteriorBMSDE1D ℱ W Q hW lam_θ η_θ ς_θ 0 0 T S₀ O 0 X_tilde X₀ ↔
      IsPosteriorBMSDE ℱ W Q hW
        (fun x _ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ linearPriorDrift1D lam_θ η_θ (x.ofLp 0)))
        (fun _ _ ↦ (fun _ _ ↦ ς_θ : Matrix (Fin 1) (Fin 1) ℝ))
        (linearOptimalControl1DFutureVec lam_θ η_θ ς_θ T S₀ O)
        X_tilde X₀ := by
  unfold IsHybridPosteriorBMSDE1D
  have hdrift : hybridPriorDrift1DVec lam_θ η_θ 0 =
      fun x _ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ linearPriorDrift1D lam_θ η_θ (x.ofLp 0)) := by
    ext x t i; simp [hybridPriorDrift1DVec]
  have hdiff : hybridPriorDiffusion1DMat ς_θ 0 =
      fun _ _ ↦ (fun _ _ ↦ ς_θ : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext x t i j; simp [hybridPriorDiffusion1DMat]
  have hctrl : hybridControl1DVec lam_θ η_θ ς_θ T S₀ O 0 =
      linearOptimalControl1DFutureVec lam_θ η_θ ς_θ T S₀ O := by
    ext x t i; simp [hybridControl1DVec]
  rw [hdrift, hdiff, hctrl]

/-- Pointwise quadratic control cost expansion for a decomposed hybrid control $u = u_c + u_\phi$:
$$\frac{1}{2}\bigl\|u_c(x, t) + u_\phi(x, t)\bigr\|^2
  = \frac{1}{2}\bigl\|u_c(x, t)\bigr\|^2
    + \bigl\langle u_c(x, t), u_\phi(x, t)\bigr\rangle
    + \frac{1}{2}\bigl\|u_\phi(x, t)\bigr\|^2.$$ -/
theorem norm_sq_hybridControl_eq [Fintype B]
    (u_c u_φ : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ B)
    (x : EuclideanSpace ℝ D) (t : ℝ≥0) :
    (1 / 2 : ℝ) * ‖hybridControl u_c u_φ x t‖ ^ 2 =
      (1 / 2 : ℝ) * ‖u_c x t‖ ^ 2 + ⟪u_c x t, u_φ x t⟫ + (1 / 2 : ℝ) * ‖u_φ x t‖ ^ 2 := by
  rw [hybridControl_apply, @norm_add_sq_real (EuclideanSpace ℝ B)]
  ring

/-- At residual initialization $u_\phi = 0$, the quadratic control energy of the hybrid control
equals the quadratic control energy of the closed-form linear optimal control $u_c$. -/
theorem bmsdeControlEnergy_hybridControl_zero_residual [Fintype B]
    (u_c : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ B)
    (X_tilde : ℝ≥0 → Ω → EuclideanSpace ℝ D) (T : ℝ≥0) (ω : Ω) :
    bmsdeControlEnergy (hybridControl u_c 0) X_tilde T ω =
      bmsdeControlEnergy u_c X_tilde T ω := by
  rw [hybridControl_zero_residual]

/-- **Initialization of the hybrid ELBO at the closed-form linear optimal control
(Section 3.2, lines 110, 235–243)**:
when the residual control network is initialized at zero ($u_\phi = 0$), the Evidence Lower Bound
of the hybrid control $u = u_c + u_\phi$ equals the ELBO of the analytical linear optimal control
$u_c$. -/
theorem bmsdeELBO_hybridControl_zero_residual [Fintype B] [Fintype ι]
    (Q : Measure Ω) (t_obs : ι → ℝ≥0) (lik : ι → EuclideanSpace ℝ D → ℝ)
    (u_c : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ B)
    (X_tilde : ℝ≥0 → Ω → EuclideanSpace ℝ D) (T : ℝ≥0) :
    bmsdeELBO Q t_obs lik (hybridControl u_c 0) X_tilde T =
      bmsdeELBO Q t_obs lik u_c X_tilde T := by
  rw [hybridControl_zero_residual]

end HybridControlAndPosterior

/-! ### 3. Tractable Linear Marginal Log-Likelihood and Variational Optimality -/

section TractableLinearLogLikelihood

variable {Ω D B ι : Type*} {mΩ : MeasurableSpace Ω}

/-- **Tractable linear marginal log-likelihood objective (Section 3.2, line 241)**:
$$\mathcal{L}_{\mathrm{lin}}(\lambda_\theta, \eta_\theta, \varsigma_\theta; x, t, \mathbf{O})
  = \log \mathcal{N}\bigl(\mathbf{O}; \mathbf{m}_x(\lambda_\theta, \eta_\theta),
    \mathbf{C}(\lambda_\theta, \varsigma_\theta) + \boldsymbol{\Sigma}_0\bigr),$$
used to optimize $(\lambda_\theta, \eta_\theta, \varsigma_\theta)$ directly in closed form without
solving SDEs. -/
def linearMarginalLogLikelihood1D [Fintype ι] [DecidableEq ι]
    (lam_θ η_θ ς_θ t : ℝ) (T : ι → ℝ) (S₀ : Matrix ι ι ℝ)
    (O : EuclideanSpace ℝ ι) (x : ℝ) : ℝ :=
  Real.log (multivariateGaussianPDFReal
    (linearPriorMeanVec lam_θ η_θ t T x)
    (linearPriorCov lam_θ ς_θ t T + S₀) O)

@[simp]
theorem linearMarginalLogLikelihood1D_apply [Fintype ι] [DecidableEq ι]
    (lam_θ η_θ ς_θ t : ℝ) (T : ι → ℝ) (S₀ : Matrix ι ι ℝ)
    (O : EuclideanSpace ℝ ι) (x : ℝ) :
    linearMarginalLogLikelihood1D lam_θ η_θ ς_θ t T S₀ O x =
      Real.log (multivariateGaussianPDFReal
        (linearPriorMeanVec lam_θ η_θ t T x)
        (linearPriorCov lam_θ ς_θ t T + S₀) O) := by
  rw [linearMarginalLogLikelihood1D]

/-- **Closed-form expansion of the tractable linear marginal log-likelihood
(Section 3.2, lines 241–243)**:
for $\lambda_\theta \ne 0$, observation times $t \le T_i$, and $\boldsymbol{\Sigma}_0 \succ 0$,
$\mathcal{L}_{\mathrm{lin}}(\lambda_\theta, \eta_\theta, \varsigma_\theta; x, t, \mathbf{O})$
is given in closed form by
$$-\frac{M}{2}\log(2\pi) - \frac{1}{2}\log\det(\mathbf{C} + \boldsymbol{\Sigma}_0)
  - \frac{1}{2}\bigl\langle \mathbf{O} - \mathbf{m}_x,
    (\mathbf{C} + \boldsymbol{\Sigma}_0)^{-1}(\mathbf{O} - \mathbf{m}_x)\bigr\rangle.$$ -/
theorem linearMarginalLogLikelihood1D_eq_closedForm [Fintype ι] [DecidableEq ι]
    {lam_θ : ℝ} (hlam : lam_θ ≠ 0) (η_θ ς_θ t : ℝ) (T : ι → ℝ)
    (hT : ∀ i : ι, t ≤ T i) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef)
    (O : EuclideanSpace ℝ ι) (x : ℝ) :
    linearMarginalLogLikelihood1D lam_θ η_θ ς_θ t T S₀ O x =
      -((Fintype.card ι : ℝ) / 2) * Real.log (2 * Real.pi) -
        (1 / 2 : ℝ) * Real.log (linearPriorCov lam_θ ς_θ t T + S₀).det -
        hmcKineticEnergy (linearPriorCov lam_θ ς_θ t T + S₀)
          (O - linearPriorMeanVec lam_θ η_θ t T x) := by
  have hCS : (linearPriorCov lam_θ ς_θ t T + S₀).PosDef :=
    posDef_linearPriorCov_add hlam ς_θ t T hT hS₀
  exact log_multivariateGaussianPDFReal_eq hCS.det_pos
    (linearPriorMeanVec lam_θ η_θ t T x) O

/-- **Variational optimality of the exact Bayes posterior (Section 3.2, line 235)**:
for any `P`-a.e. upper-bounded log-likelihood sum (including Gaussian likelihoods with arbitrary
noise covariance such as $\boldsymbol{\Sigma}_0 = 0.1^2 \mathbf{I}$), when the controlled
variational posterior $Q$ coincides with the exact Bayes-tilted posterior
`P.tilted (bmsdeLogLikelihoodSum t_obs lik X_tilde)`, the Kullback–Leibler divergence to the exact
posterior vanishes and the ELBO attains the exact joint log marginal likelihood:
$$\mathrm{ELBO}\bigl(P_{\mathrm{Bayes}}\bigr)
  = \log \mathbb{E}_P\left[\prod_{i=1}^M p_\theta\bigl(O_i \mid X(t_i)\bigr)\right].$$ -/
theorem bmsdeELBO_tilted_eq_log_marginalLikelihood [Fintype B] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {t_obs : ι → ℝ≥0} {lik : ι → EuclideanSpace ℝ D → ℝ}
    {u_c : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ B}
    {X_tilde : ℝ≥0 → Ω → EuclideanSpace ℝ D} {T : ℝ≥0}
    [IsProbabilityMeasure (P.tilted (bmsdeLogLikelihoodSum t_obs lik X_tilde))]
    (hkl_fin : klDiv (P.tilted (bmsdeLogLikelihoodSum t_obs lik X_tilde)) P ≠ ⊤)
    (hkl_eq : (klDiv (P.tilted (bmsdeLogLikelihoodSum t_obs lik X_tilde)) P).toReal =
      ∫ ω, bmsdeControlEnergy u_c X_tilde T ω
        ∂(P.tilted (bmsdeLogLikelihoodSum t_obs lik X_tilde)))
    (hpos : ∀ᵐ ω ∂P, ∀ i : ι, 0 < lik i (X_tilde (t_obs i) ω))
    (hbdd : ∃ C : ℝ, ∀ᵐ ω ∂P, bmsdeLogLikelihoodSum t_obs lik X_tilde ω ≤ C)
    (hlog_meas : AEMeasurable (bmsdeLogLikelihoodSum t_obs lik X_tilde) P)
    (hlog_int : Integrable (bmsdeLogLikelihoodSum t_obs lik X_tilde)
      (P.tilted (bmsdeLogLikelihoodSum t_obs lik X_tilde)))
    (hctrl_int : Integrable (bmsdeControlEnergy u_c X_tilde T)
      (P.tilted (bmsdeLogLikelihoodSum t_obs lik X_tilde))) :
    bmsdeELBO (P.tilted (bmsdeLogLikelihoodSum t_obs lik X_tilde))
        t_obs lik u_c X_tilde T =
      Real.log (∫ ω, bmsdeJointLikelihood t_obs lik X_tilde ω ∂P) := by
  rw [bmsdeELBO_eq_log_marginalLikelihood_sub_klDiv hkl_fin hkl_eq hpos hbdd hlog_meas
    hlog_int hctrl_int, klDiv_self, ENNReal.toReal_zero, sub_zero]

end TractableLinearLogLikelihood

/-! ### 4. Extension to Markov-Approximated fBM (MA-fBM) and Section 4 Experimental Setup -/

section MaFbmAndExperiments

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω}

/-- **Markov-approximated fractional Brownian motion (MA-fBM) augmented hybrid prior drift
(Section 3.2, lines 245–248)**:
enlarges the state space to $K$ processes $Y = (Y_0, \dots, Y_{K-1}) \in \mathbb{R}^K$ with linear
coupling matrix $A_\theta \in \mathbb{R}^{K \times K}$ (encoding the mean-reversion rates of the
Markov fBM modes and the linear state drift), constant offset $\eta_\theta \in \mathbb{R}^K$, and
residual non-linear drift $b_\theta : \mathbb{R}^K \to \mathbb{R}^K$. -/
def maFbmHybridPriorDrift {K : ℕ} [Fintype (Fin K)] [DecidableEq (Fin K)]
    (A_θ : Matrix (Fin K) (Fin K) ℝ) (η_θ : EuclideanSpace ℝ (Fin K))
    (b_θ : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
    (y : EuclideanSpace ℝ (Fin K)) (_t : ℝ≥0) : EuclideanSpace ℝ (Fin K) :=
  A_θ.toEuclideanLin y + η_θ + b_θ y

/-- **MA-fBM augmented hybrid prior diffusion (Section 3.2, lines 245–248)**:
all $K$ processes in the enlarged state space are driven by a *shared* 1-channel Brownian motion
(`B = Fin 1`) with linear mode diffusion weights $\varsigma_\theta \in \mathbb{R}^K$ and residual
non-linear diffusion $\sigma_\theta : \mathbb{R}^K \to \mathbb{R}^K$. -/
def maFbmHybridPriorDiffusion {K : ℕ}
    (ς_θ : EuclideanSpace ℝ (Fin K))
    (σ_θ : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
    (y : EuclideanSpace ℝ (Fin K)) (_t : ℝ≥0) : Matrix (Fin K) (Fin 1) ℝ :=
  fun k _ ↦ (ς_θ.ofLp k) + (σ_θ y).ofLp k

/-- **MA-fBM augmented hybrid prior BMSDE predicate (Section 3.2, lines 245–248)**:
the $K$-dimensional Markov-approximated fBM state process $Y(t) \in \mathbb{R}^K$ driven by a
shared 1-channel Brownian motion
$W : \mathrm{Fin}\;1 \to \mathbb{R}_{\ge 0} \to \Omega \to \mathbb{R}$
is a standard `IsPriorBMSDE` with $D = \mathrm{Fin}\;K$ and $B = \mathrm{Fin}\;1$. -/
def IsMaFbmHybridPriorBMSDE {K : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin 1 → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (A_θ : Matrix (Fin K) (Fin K) ℝ) (η_θ ς_θ : EuclideanSpace ℝ (Fin K))
    (b_θ σ_θ : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
    (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin K))
    (Y₀ : Ω → EuclideanSpace ℝ (Fin K)) : Prop :=
  IsPriorBMSDE ℱ W P hW
    (maFbmHybridPriorDrift A_θ η_θ b_θ)
    (maFbmHybridPriorDiffusion ς_θ σ_θ) Y Y₀

/-- **MA-fBM augmented hybrid posterior BMSDE predicate (Section 3.2,
lines 245–248)**:
steers the enlarged $K$-dimensional MA-fBM process via the decomposed shared-BM control
$u = u_c + u_\phi : \mathbb{R}^K \to \mathbb{R}_{\ge 0} \to \mathbb{R}^1$. -/
def IsMaFbmHybridPosteriorBMSDE {K : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin 1 → ℝ≥0 → Ω → ℝ) (Q : Measure Ω)
    (hW : IsFilteredIndepPreBrownian ℱ W Q)
    (A_θ : Matrix (Fin K) (Fin K) ℝ) (η_θ ς_θ : EuclideanSpace ℝ (Fin K))
    (b_θ σ_θ : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
    (u_c u_φ : EuclideanSpace ℝ (Fin K) → ℝ≥0 → EuclideanSpace ℝ (Fin 1))
    (Y_tilde : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin K))
    (Y₀ : Ω → EuclideanSpace ℝ (Fin K)) : Prop :=
  IsPosteriorBMSDE ℱ W Q hW
    (maFbmHybridPriorDrift A_θ η_θ b_θ)
    (maFbmHybridPriorDiffusion ς_θ σ_θ)
    (hybridControl u_c u_φ) Y_tilde Y₀

/-- **Isotropic observation noise covariance
$\boldsymbol{\Sigma}_0 = \sigma_{\mathrm{obs}}^2 \mathbf{I}$ (Section 4, line 258)**:
in the experiments, $\boldsymbol{\Sigma}_0 = 0.1^2 \mathbf{I}$. -/
def isotropicObsCov [DecidableEq ι] (σ_obs : ℝ) : Matrix ι ι ℝ :=
  (σ_obs ^ 2) • (1 : Matrix ι ι ℝ)

@[simp]
theorem isotropicObsCov_apply [DecidableEq ι] (σ_obs : ℝ) (i j : ι) :
    isotropicObsCov σ_obs i j = σ_obs ^ 2 * (1 : Matrix ι ι ℝ) i j := by
  rw [isotropicObsCov]
  rfl

/-- For any nonzero observation noise scale $\sigma_{\mathrm{obs}} \ne 0$ (such as
$\sigma_{\mathrm{obs}} = 0.1$ in Section 4), the isotropic observation noise covariance
$\boldsymbol{\Sigma}_0 = \sigma_{\mathrm{obs}}^2 \mathbf{I}$ is strictly positive definite. -/
theorem posDef_isotropicObsCov [Finite ι] [DecidableEq ι] {σ_obs : ℝ} (hσ : σ_obs ≠ 0) :
    (isotropicObsCov (ι := ι) σ_obs).PosDef := by
  cases nonempty_fintype ι
  exact Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ)

/-- For $\lambda \ne 0$, observation times $t \le T_i$, and $\sigma_{\mathrm{obs}} \ne 0$, the
marginal observation covariance $\mathbf{C} + \sigma_{\mathrm{obs}}^2 \mathbf{I}$ is strictly
positive definite. -/
theorem posDef_linearPriorCov_add_isotropicObsCov [Finite ι] [DecidableEq ι]
    {lam : ℝ} (hlam : lam ≠ 0) (ς t : ℝ) (T : ι → ℝ) (hT : ∀ i : ι, t ≤ T i)
    {σ_obs : ℝ} (hσ : σ_obs ≠ 0) :
    (linearPriorCov lam ς t T + isotropicObsCov σ_obs).PosDef :=
  posDef_linearPriorCov_add hlam ς t T hT (posDef_isotropicObsCov hσ)

/-- **Three-layer $\tanh$ MLP specification (Section 4, line 257)**:
*"All neural networks have three layers, $128$ hidden neurons and the $\tanh$ activation
function."* Instantiates `TauCeti.Neuromanifold.MLPSpec ℝ 3` with input width `d_in`, two hidden
layers of width `H` (`H = 128` in Section 4) with `Real.tanh` activation, and linear output layer
of width `d_out`. -/
def threeLayerTanhMLPSpec (d_in H d_out : ℕ) : MLPSpec ℝ 3 where
  width := ![d_in, H, H, d_out]
  activation := fun _ ↦ Real.tanh

/-- Scalar forward realization of a three-layer $\tanh$ neural network
`θ : (threeLayerTanhMLPSpec 1 H 1).Parameters` at input $x \in \mathbb{R}$. -/
def threeLayerTanhEval1D (H : ℕ) (θ : (threeLayerTanhMLPSpec 1 H 1).Parameters) (x : ℝ) : ℝ :=
  (threeLayerTanhMLPSpec 1 H 1).realize θ (fun _ ↦ x) ⟨0, by simp [threeLayerTanhMLPSpec]⟩

/-- Zero output-layer initialization (`θ (Fin.last 2) = (0, 0)`) produces an identically zero
residual network `threeLayerTanhEval1D H θ x = 0`, realizing the linear optimal-control
initialization of Section 3.2. -/
@[simp]
theorem threeLayerTanhEval1D_zero_output (H : ℕ)
    {θ : (threeLayerTanhMLPSpec 1 H 1).Parameters}
    (hlast : θ (Fin.last 2) = (0, 0)) (x : ℝ) :
    threeLayerTanhEval1D H θ x = 0 := by
  rw [threeLayerTanhEval1D, MLPSpec.realize_succ, hlast]
  simp

/-- **Joint non-vacuity witness for the hybrid neural SDE, analytical linear optimal control, and
Section 4 experimental parameters**:
On canonical 1-channel Wiener space `MultiWienerSpace (Fin 1)` with independent filtered Brownian
motion `multiWienerCoord`, together with a continuous fractional Brownian motion of Hurst index
$H = 65/100 \in (0, 1)$, experimental observation noise scale $\sigma_{\mathrm{obs}} = 1/10$
($\boldsymbol{\Sigma}_0 = 0.1^2 \mathbf{I}$), 128-neuron 3-layer $\tanh$ residual network
`threeLayerTanhMLPSpec 1 128 1`, and linear prior parameters $\lambda = 1, \eta = 0, \varsigma = 1$
with observation at $T_0 = 1$:
1. The marginal observation covariance $\mathbf{C} + \boldsymbol{\Sigma}_0$ is strictly positive
   definite.
2. On future times ($t < 1$), the exact HJBE posterior control coincides with `hybridControl1DVec`
   at zero residual output; once $t \ge 1$, `hybridControl1DVec` drops past observations and
   vanishes.
3. A pathwise-continuous fractional Brownian motion of Hurst index $H = 0.65$ exists. -/
theorem exists_hybrid_neural_sde_optimal_control_witness :
    ∃ (θ : (threeLayerTanhMLPSpec 1 128 1).Parameters)
      (hurst : ℝ)
      (P_H : Measure (ℝ≥0 → ℝ))
      (_ : IsProbabilityMeasure P_H)
      (B_H : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ)
      (T : Fin 1 → ℝ)
      (S₀ : Matrix (Fin 1) (Fin 1) ℝ)
      (O : EuclideanSpace ℝ (Fin 1)),
      IsFilteredIndepPreBrownian (multiWienerFiltration (Fin 1))
        (multiWienerCoord (κ := Fin 1)) (multiWienerMeasure (Fin 1)) ∧
      hurst = 65 / 100 ∧ hurst ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsFractionalBrownianMotion hurst B_H P_H ∧
      (∀ ω, Continuous (fun t ↦ B_H t ω)) ∧
      S₀ = isotropicObsCov (1 / 10 : ℝ) ∧
      (linearPriorCov 1 1 0 T + S₀).PosDef ∧
      (∀ x : ℝ, threeLayerTanhEval1D 128 θ x = 0) ∧
      (∀ (t : ℝ≥0), (t : ℝ) < 1 → ∀ x : EuclideanSpace ℝ (Fin 1),
        hjbeExactControl
          (fun _ _ ↦ Matrix.of fun (_ _ : Fin 1) ↦ (1 : ℝ))
          (fun y s ↦ multivariateGaussianPDFReal
            (linearPriorMeanVec 1 0 (s : ℝ) T (y.ofLp 0))
            (linearPriorCov 1 1 (s : ℝ) T + S₀) O)
          x t =
        hybridControl1DVec 1 0 1 T S₀ O (fun y _ ↦ threeLayerTanhEval1D 128 θ y) x t) ∧
      (∀ (t : ℝ≥0), 1 ≤ (t : ℝ) → ∀ x : EuclideanSpace ℝ (Fin 1),
        hybridControl1DVec 1 0 1 T S₀ O (fun y _ ↦ threeLayerTanhEval1D 128 θ y) x t = 0) := by
  obtain ⟨P_H, hP_H, B_H, hFBm, hFBm_cont, -⟩ :=
    exists_continuous_isFractionalBrownianMotion (H := (65 / 100 : ℝ))
      (by norm_num) (by norm_num)
  let θ : (threeLayerTanhMLPSpec 1 128 1).Parameters := fun _ ↦ (0, 0)
  let T : Fin 1 → ℝ := fun _ ↦ 1
  let S₀ : Matrix (Fin 1) (Fin 1) ℝ := isotropicObsCov (1 / 10 : ℝ)
  let O : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have hS₀ : S₀.PosDef := posDef_isotropicObsCov (by norm_num : (1 / 10 : ℝ) ≠ 0)
  have hCS : (linearPriorCov 1 1 0 T + S₀).PosDef :=
    posDef_linearPriorCov_add_isotropicObsCov one_ne_zero 1 0 T
      (fun _ ↦ by simp [T]) (by norm_num : (1 / 10 : ℝ) ≠ 0)
  refine ⟨θ, 65 / 100, P_H, hP_H, B_H, T, S₀, O,
    isFilteredIndepPreBrownian_of_subsingleton inferInstance
      isFilteredPreBrownianReal_multiWienerCoord,
    rfl, ⟨by norm_num, by norm_num⟩, hFBm, hFBm_cont, rfl, hCS,
    fun x ↦ threeLayerTanhEval1D_zero_output 128 rfl x, ?_, ?_⟩
  · intro t ht x
    have hT : ∀ i : Fin 1, (t : ℝ) < T i := fun _ ↦ by simpa [T] using ht
    rw [linearOptimalControl1D_eq_hjbe one_ne_zero 0 1 T t (fun i ↦ (hT i).le) hS₀ O x,
      hybridControl1DVec_eq_of_lt _ _ _ _ _ _ _ _ hT]
    ext k
    simp [hybridControl, θ, threeLayerTanhEval1D_zero_output]
  · intro t ht x
    have hT : ∀ i : Fin 1, T i ≤ (t : ℝ) := fun _ ↦ by simpa [T] using ht
    rw [hybridControl1DVec_eq_residual_of_le _ _ _ _ _ _ _ _ hT]
    ext k
    simp [θ, threeLayerTanhEval1D_zero_output]

end MaFbmAndExperiments

end Papers.arxiv_2505_17150
