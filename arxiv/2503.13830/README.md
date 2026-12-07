# Hierarchical Gaussian Random Fields for Multilevel Markov Chain Monte Carlo

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sohail Reddy, *Hierarchical Gaussian Random Fields for Multilevel Markov Chain Monte Carlo: Coupling Stochastic Partial Differential Equation and The Karhunen–Loève Decomposition* (`arXiv:2503.13830v1`).

## Formalization Notes

1. **Exponent sign in the Matérn $\nu = 1/2$ specialization (Section 2.2, Eq. (12) in `arXiv:2503.13830v1`, `formulation.tex`, line 84)**
   - **Note**: Following the definition of the Matérn covariance kernel
     $$\mathcal{C}_M(x, y) = \frac{\sigma^2}{2^{\nu - 1}\Gamma(\nu)} (\kappa \|x - y\|)^\nu K_\nu(\kappa \|x - y\|)$$
     (Section 2.2, Eq. (11), `formulation.tex`, line 80), Eq. (12) (`formulation.tex`, line 84) states that setting $\nu = 1/2$ yields $\mathcal{C}_E(x, y) \propto \sigma^2 \exp(\kappa \|x - y\|)$ with a positive sign in the exponent. Using the identity $K_{1/2}(z) = \sqrt{\frac{\pi}{2z}}\,e^{-z}$ and $\Gamma(1/2) = \sqrt{\pi}$, the $\nu = 1/2$ specialization is instead the decaying exponential kernel $\sigma^2 \exp(-\kappa \|x - y\|)$. When $\sigma^2 > 0$, $\kappa > 0$, and $x \neq y$, the positive-sign formula disagrees with $\mathcal{C}_M(x, y)$ and fails positive semidefiniteness on the two-point configuration $\{x, y\}$.
   - **Formalized counterexamples (`Papers/arxiv_2503_13830/Samplers.lean`)**:
     - `Papers.arxiv_2503_13830.maternCov_half_ne_source_expCov`: proves `maternCov σSq κ (1 / 2) x y ≠ σSq * Real.exp (κ * ‖x - y‖)` for any $d \in \mathbb{N}$, $\sigma^2 > 0$, $\kappa > 0$, and $x \neq y$ in `EuclideanSpace ℝ (Fin d)`.
     - `Papers.arxiv_2503_13830.expCov_positive_sign_not_posSemidef`: proves that the $2 \times 2$ Gram matrix with entries $\sigma^2 \exp(\kappa \|x_i - x_j\|)$ on two distinct points $x_0 \neq x_1$ is not `Matrix.PosSemidef`.
   - **Amended statements (`Papers/arxiv_2503_13830/Samplers.lean`)**:
     - `Papers.arxiv_2503_13830.besselK_half`: proves $K_{1/2}(z) = \sqrt{\frac{\pi}{2z}}\,e^{-z}$ via the hyperbolic substitution $u = \sinh(t/2)$ and the half-line Gaussian integral.
     - `Papers.arxiv_2503_13830.maternCov_half`: proves `maternCov σSq κ (1 / 2) x y = σSq * Real.exp (-κ * ‖x - y‖)` for all $\sigma^2 \in \mathbb{R}$, $\kappa > 0$, and $x, y \in \text{EuclideanSpace } \mathbb{R}\ (\text{Fin } d)$.

2. **Projection hypothesis in Theorem 1 (Section 3, Theorem 1 in `arXiv:2503.13830v1`, `formulation.tex`, lines 172–188)**
   - **Note**: Theorem 1 (`formulation.tex`, lines 172–188) states that if $K_\ell$ and $K_L$ are spectrally equivalent (with Assumption 2, `formulation.tex`, lines 139–148, giving the pullback relation $K_\ell = P^T K_L P$ and Lemma 1, lines 152–169, giving $K_\ell^L = P K_\ell P^T \simeq K_\ell$ under $P^T P = I$), then $\widetilde{\eta}_L = \mathcal{Q}_L P \eta_\ell + (I - \mathcal{Q}_L)\eta_L$ satisfies $\widetilde{\eta}_L \sim \mathcal{N}(0, K_L)$. However, spectral equivalence between $K_\ell$ and $K_L$ alone does not constrain an arbitrary projection $\mathcal{Q}_L$ to satisfy $\mathcal{Q}_L P = P$ and the covariance-projection compatibility ($K_L^{-1}$-orthogonality) condition $\mathcal{Q}_L K_L = P K_\ell P^T$ used in the proof (lines 180–188); when $\mathcal{Q}_L$ is misaligned with $K_L^{-1}$, $\mathrm{Cov}(\widetilde{\eta}_L)$ need not equal $K_L$ even when $\mathcal{Q}_L^2 = \mathcal{Q}_L$, $\mathcal{Q}_L P = P$, $P^T P = I$, and $P^T K_L P = K_\ell$.
   - **Formalized counterexample (`Papers/arxiv_2503_13830/MultilevelDecomp.lean`)**:
     - `Papers.arxiv_2503_13830.theorem_decomp_spectralEquiv_counterexample`: exhibits $\mathcal{K}_c = P^T \mathcal{K}_f P = [2]$, $\mathcal{K}_f = \begin{bmatrix} 2 & 1 \\ 1 & 2 \end{bmatrix} \succ 0$, $P = [1, 0]^T$, and idempotent $\mathcal{Q}_L = \begin{bmatrix} 1 & 0 \\ 0 & 0 \end{bmatrix}$ satisfying $P^T P = I$, $\mathcal{Q}_L^2 = \mathcal{Q}_L$, $\mathcal{Q}_L P = P$, $P^T \mathcal{K}_f P = \mathcal{K}_c$, and spectral equivalence, yet $\widetilde{\eta}_L$ fails to have law $\mathcal{N}(0, \mathcal{K}_f)$ (its off-diagonal covariance is $0 \neq 1$).
   - **Amended statements (`Papers/arxiv_2503_13830/MultilevelDecomp.lean`)**:
     - `Papers.arxiv_2503_13830.theorem_decomp`: proves `HasLaw (fun ω ↦ multilevelDecomp Q_L P (η_c ω) (η_f ω)) (multivariateGaussian 0 K_f) Prob` under the sharp projection hypotheses $\mathcal{Q}_L P = P$ and $\mathcal{Q}_L \mathcal{K}_f = P \mathcal{K}_c P^T$.
     - `Papers.arxiv_2503_13830.theorem_decomp_of_galerkin`: applies to positive-definite precision operators $A_c, A_f \succ 0$ with covariances $K_c = A_c^{-1}$ and $K_f = A_f^{-1}$, discharging both projection hypotheses from the Galerkin relation $P^T A_f P = A_c$ using the $A_f$-orthogonal ($K_f^{-1}$-orthogonal) Galerkin projection $\mathcal{Q}_L = P \Pi_A = P A_c^{-1} P^T A_f$.

## Source & Attribution

- **Title**: *Hierarchical Gaussian Random Fields for Multilevel Markov Chain Monte Carlo: Coupling Stochastic Partial Differential Equation and The Karhunen-Loève Decomposition*
- **Author(s)**: Sohail Reddy
- **Copyright**: Copyright © 2025 Sohail Reddy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.13830 (`arXiv:2503.13830v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions and theorems in this formalization are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Included**:
  - **Continuous and discrete Karhunen–Loève & SPDE samplers**: Infinite-series continuous Mercer/Karhunen–Loève identities over `ℕ` (`mercerKernelInf`, `integral_mercerKernelInf_mul_eigenfun`, `klCoeff_mean`, `klCoeff_cov`, `klContinuousSampleInf_covariance`, with an $L^2(\mathbb{R})$ non-vacuity witness `continuousKLInfinite_nonvacuity`), finite-dimensional KL and discrete SPDE Gaussian random field realizations on `EuclideanSpace ℝ ι`, the $K_{1/2}$ specialization of the Matérn covariance kernel, and both general symmetric mass-matrix SPDE–KL equivalences (`spde_kl_cov_eq_of_mass_orthonormal`, `spde_kl_cov_eq_of_simultaneous`) and the $M = I$ case (`spde_kl_cov_eq`).
  - **Hierarchical multilevel decomposition**: Finite-dimensional Galerkin hierarchies, Lemma 1 (coarse-level covariance law, projection law `lemma_coarse_cov_proj_hasLaw`, and spectral equivalence), Theorem 1 (hierarchical two-level Gaussian decomposition and covariance identity, plus `theorem_decomp_spectralEquiv_counterexample`), multigrid white-noise coupling, and coupled Karhunen–Loève / SPDE white-noise representations.
  - **Multilevel Delayed Acceptance MCMC and Darcy saddle-point flow**: Multilevel Monte Carlo telescoping and Cauchy–Schwarz optimal sample allocation, pCN prior invariance and detailed balance (Remark 1), measure-theoretic Markov-kernel reversibility and invariance for pCN (`pcnProposalKernelEuclidean`, `pcnMHKernelEuclidean`), recursive multilevel MLDA (`mldaRecursiveKernel`), and coupled product-space Algorithm 1 transitions (`mldaCoupledKernel`, `map_invariant_mldaCoupledKernel`, and concrete 2-level witness `mldaKernel_concrete_nonvacuity`) built on `PaperLib.Probability.MonteCarlo.{PreconditionedCrankNicolson,DelayedAcceptance}` alongside pointwise identities, and the mixed finite element Darcy saddle-point system with a concrete two-level non-vacuity check.
- **Outside formal scope**: Infinite-dimensional Banach/Hilbert trace-class PDE regularity theory and the numerical simulation experiments in Section 6 (`results.tex`).

## Section-to-Module Mapping

| Source section | Lean module | Key formalized results |
|:--- |:--- |:--- |
| Section 2–3 preliminaries (`formulation.tex`) | `Papers/arxiv_2503_13830/Basic.lean` | `SpectralEquiv`, `hasLaw_toEuclideanLin_multivariateGaussian`, `hasLaw_add_toEuclideanLin_of_indepFun`, `galerkinRestriction`, `galerkinProjection`, `galerkin_orthogonality`, `galerkinProjection_mul_inv_mul_transpose` |
| Section 2 (`formulation.tex`, lines 1–125) | `Papers/arxiv_2503_13830/Samplers.lean` | `integral_mercerKernelInf_mul_eigenfun`, `klCoeff_mean`, `klCoeff_cov`, `klContinuousSampleInf_covariance`, `continuousKLInfinite_nonvacuity`, `hasLaw_stdCovSample`, `hasLaw_cfcSqrt_sample`, `klContinuousSample_covariance`, `hasLaw_klDiscreteSample`, `besselK_half`, `maternCov_half`, `hasLaw_spdeDiscreteSample`, `spde_kl_cov_eq`, `spde_kl_cov_eq_of_mass_orthonormal`, `spde_kl_cov_eq_of_simultaneous` |
| Section 3 (`formulation.tex`, lines 126–334) | `Papers/arxiv_2503_13830/MultilevelDecomp.lean` | `lemma_coarse_cov_hasLaw`, `lemma_coarse_cov_proj_hasLaw`, `lemma_coarse_cov_spectralEquiv`, `theorem_decomp_cov_identity`, `theorem_decomp`, `theorem_decomp_of_galerkin`, `theorem_decomp_spectralEquiv_counterexample`, `hasLaw_multigridWhiteNoise`, `hasLaw_multigridSPDESample`, `coupledKLProjection_cov_identities`, `coupledKLWhiteNoiseComplete_eq_alt`, `hasLaw_coupledKLWhiteNoise`, `hasLaw_coupledKLSPDESample` |
| Sections 4–6 (`bayes.tex`, `problem.tex`, `results.tex`) | `Papers/arxiv_2503_13830/MCMCAndDarcy.lean` | `mlmcTelescopingExpectation_eq`, `mlmcTotalCost_ge_optimal`, `hasLaw_pcnProposal_stationary`, `pcn_detailed_balance`, `pcnProposalKernelEuclidean`, `isReversible_pcnProposalKernelEuclidean`, `invariant_pcnMHKernelEuclidean`, `mldaAcceptanceRatio_level_zero`, `mlda_two_stage_detailed_balance`, `mldaRecursiveKernel`, `isReversible_mldaRecursiveKernel`, `invariant_mldaRecursiveKernel`, `mldaCoupledKernel`, `isReversible_mldaCoupledKernel`, `map_invariant_mldaCoupledKernel`, `mldaKernel_concrete_nonvacuity`, `darcySaddleMatrix_isUnit`, `darcySaddle_solve`, `twoLevel_concrete_nonvacuity` |
