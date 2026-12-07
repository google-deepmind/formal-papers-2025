# Efficient Training of Neural SDEs Using Stochastic Optimal Control (`arXiv:2505.17150v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Efficient Training of Neural SDEs Using Stochastic Optimal Control*
- **Author(s)**: Rembert Daems, Manfred Opper, Guillaume Crevecoeur, Tolga Birdal
- **Copyright**: Copyright © 2025 Rembert Daems, Manfred Opper, Guillaume Crevecoeur, Tolga Birdal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.17150 (`arXiv:2505.17150v1`); DOI: https://doi.org/10.14428/esann/2025.es2025-182; ESANN 2025 : 33rd European Symposium on Artificial Neural Networks, Computational Intelligence and Machine Learning, Proceedings. p.693-698
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, propositions, equations, and proof derivations of `arXiv:2505.17150v1` are
formalized in `namespace Papers.arxiv_2505_17150` and verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `megatheorem` axioms and zero open
conjecture assumptions. Across the BMSDE predicates (`IsPriorBMSDE`, `IsPosteriorBMSDE`,
`IsHybridPriorBMSDE1D`, `IsHybridPosteriorBMSDE1D`, `IsMaFbmHybridPriorBMSDE`,
`IsMaFbmHybridPosteriorBMSDE`), multi-channel driving Brownian motions satisfy mutual cross-channel
independence (`IsFilteredIndepPreBrownian`). The 1D linear Ornstein–Uhlenbeck conditioning in
`Papers/arxiv_2505_17150/LinearPriorOU.lean` evolves from $x$ at time $t$ along the shifted
future Brownian increments $u \mapsto B(t + u) - B(t)$ (`linearPriorOUVec`), proved equal to the
full pathwise trajectory via the semigroup flow (`ornsteinUhlenbeckPathwise_flow`) and matched to
the literal conditional expectations given $X(t)$
(`condExp_ornsteinUhlenbeckPathwise_eq_linearPriorMean1D`,
`condExp_obsLikelihood_ornsteinUhlenbeckPathwise_eq`). The analytical control component in
`hybridControl1DVec` (`Papers/arxiv_2505_17150/HybridNeuralSDE.lean`) dynamically restricts at each
time $t$ to future observations $\{i \in \iota \mid T_i > t\}$ (`linearOptimalControl1DFutureVec`),
coinciding with `linearOptimalControl1DVec` while $t < T_i$ and vanishing once all observation times
have elapsed ($T_i \le t$). Two minor typographical misstatements in `main.tex`
(Proposition 1, Eq. (2) at `main.tex:152` and the observation likelihood in Proposition 2,
Eqs. (4)–(5) at `main.tex:182`) are proved false as literally written via concrete counterexamples
under standard Lean axioms (`exists_counterexample_sum_log_marginal_elbo` and
`exists_counterexample_zeroMean_obsLikelihood_hjbe`) and repaired with full proofs of all
downstream propositions (see `## Formalization Notes` below). Empirical training runs and loss
curves on the 3-Month US Treasury Bills dataset (Figure 1, Section 4) are
numerical experiments; the mathematical model components of Section 4 (three-layer $\tanh$ neural
network specification via `TauCeti.Neuromanifold.MLPSpec`, isotropic observation covariance
$\boldsymbol{\Sigma}_0 = \sigma_{\mathrm{obs}}^2 \mathbf{I}$, Markov-approximated fractional
Brownian motion state-space augmentation, and continuous fractional Brownian motion with Hurst
index $H = 0.65$) are formalized in `Papers/arxiv_2505_17150/HybridNeuralSDE.lean`.

## Formalization Notes

Two minor typographical misstatements appear in `main.tex`
(`arXiv:2505.17150v1`). Both are repairable: we formalize explicit counterexamples to
the literal statements under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
and prove the repaired statements together with all downstream propositions.

### 1. Proposition 1, Eq. (2) (`main.tex:152`, `arXiv:2505.17150v1`)

- **Compiled statement (`main.tex:152`)**:
  $$\sum_{i=1}^M \log p(O_i \mid \theta) \ge \mathbb{E}_{\tilde{X}}\left[\sum_{i=1}^M \log p_\theta(O_i \mid \tilde{X}(t_i)) - \int_0^T \frac{1}{2}\|u_\phi(\tilde{X}(t), t)\|^2\,\mathrm{d}t\right].$$
- **Mathematical note**: The left-hand side sums the individual marginal log-likelihoods
  $\sum_{i=1}^M \log p(O_i \mid \theta)$ rather than taking the joint log marginal likelihood
  $\log p(O_1, \dots, O_M \mid \theta) = \log \mathbb{E}_P\bigl[\prod_{i=1}^M p_\theta(O_i \mid X(t_i))\bigr]$.
  Because $X(t_1), \dots, X(t_M)$ are correlated along the latent SDE path when $M \ge 2$, the
  product of marginals can be strictly smaller than the joint marginal likelihood, violating the
  inequality as literally written.
- **Formalized counterexample**: `Papers.arxiv_2505_17150.exists_counterexample_sum_log_marginal_elbo`
  (in `Papers/arxiv_2505_17150/VariationalInference.lean`) constructs a canonical 1-channel Wiener
  space model (`MultiWienerSpace (Fin 1)`, $b = 0$, $\sigma = 1$) with unit-variance Gaussian
  observation likelihoods $p_\theta(O_i \mid x) = \mathcal{N}(O_i; x, 1)$ at distinct times
  $t_1 = 1 < t_2 = 2$ with $O_1 = O_2 = 10$ and deterministic control
  $u_\phi(x, t) = 4 \cdot \mathbf{1}_{t \le 2}$, where
  $\sum_{i=1}^2 \log p(O_i \mid \theta) < \mathrm{ELBO}$ (by $\frac{25}{6} + \frac{1}{2}\log 6 > 0$)
  while $\mathrm{ELBO} \le \log \mathbb{E}_P[\prod_{i=1}^2 p_\theta(O_i \mid X(t_i))]$.
- **Sharp repair and downstream results**: Replacing the left-hand side with the joint log
  marginal likelihood $\log \mathbb{E}_P[\prod_{i=1}^M p_\theta(O_i \mid X(t_i))]$ yields the exact
  variational bound and Bayes-tilted KL gap identity (`bmsdeELBO_le_log_marginalLikelihood`,
  `bmsdeELBO_eq_log_marginalLikelihood_sub_klDiv`,
  `bmsdeELBO_le_log_marginalLikelihood_multiGirsanov`,
  `bmsdeELBO_eq_log_marginalLikelihood_sub_klDiv_multiGirsanov`, and
  `bmsdeELBO_tilted_eq_log_marginalLikelihood`).

### 2. Proposition 2, Eqs. (4)–(5) (`main.tex:182`, `arXiv:2505.17150v1`)

- **Compiled statement (`main.tex:182`)**: *"The observation likelihood is assumed to be of the form $\mathcal{N}(\mathbf{O}; 0, \boldsymbol{\Sigma}_0)$."*
- **Mathematical note**: Writing mean $0$ instead of $\mathbf{X}(\mathbf{T})$ makes the observation
  likelihood independent of the latent trajectory $\mathbf{X}(\mathbf{T})$. Under the literal mean-0
  likelihood, the prior expectation $\int p(\mathbf{X}(\mathbf{T}) \mid x)\,\mathcal{N}(\mathbf{O}; 0, \boldsymbol{\Sigma}_0)\,\mathrm{d}\mathbf{X}(\mathbf{T})$
  evaluates to $\mathcal{N}(\mathbf{O}; 0, \boldsymbol{\Sigma}_0)$ rather than
  $\mathcal{N}(\mathbf{O}; \mathbf{m}_x, \mathbf{C} + \boldsymbol{\Sigma}_0)$, and its gradient with
  respect to $x$ vanishes identically ($u(x, t) = 0$).
- **Formalized counterexample**: `Papers.arxiv_2505_17150.exists_counterexample_zeroMean_obsLikelihood_hjbe`
  (in `Papers/arxiv_2505_17150/OptimalControl.lean`) verifies for $D = B = M = 1$, $\sigma(t) = 1$,
  $\mathbf{m}_x(y) = y$, $\mathbf{C} = \boldsymbol{\Sigma}_0 = 1$, $\mathbf{O} = 1$, and $x = 0$ that
  the literal mean-0 likelihood gives $\mathcal{N}(\mathbf{O}; 0, \boldsymbol{\Sigma}_0) \ne
  \mathcal{N}(\mathbf{O}; \mathbf{m}_x, \mathbf{C} + \boldsymbol{\Sigma}_0)$ and HJBE control
  $0 \ne \frac{1}{2}$.
- **Sharp repair and downstream results**: Using the latent-conditioned observation likelihood
  $p(\mathbf{O} \mid \mathbf{X}(\mathbf{T})) = \mathcal{N}(\mathbf{O}; \mathbf{X}(\mathbf{T}), \boldsymbol{\Sigma}_0)$
  yields the exact Gaussian marginalization identity and closed-form linear-Gaussian optimal control
  (`gaussianMarginalLikelihood_eq_multivariateGaussianPDFReal`,
  `integral_multivariateGaussian_obsLikelihood_eq`,
  `integral_obsLikelihood_eq_of_hasLaw_multivariateGaussian`,
  `hjbeExactControl_gaussian_matrix_eq`, `hjbeExactControl_hasLaw_gaussian_matrix_eq`,
  `linearOptimalControl1D_eq_hjbe`, and `linearOptimalControl1D_eq_hjbe_of_ouProcess`).

## Section-to-Module Mapping

| Source section / item | Lean module | Main declarations |
| :--- | :--- | :--- |
| Section 2, Definition 1 (Eq. Prior-SDE) | `Papers/arxiv_2505_17150/VariationalInference.lean` | `bmsdeDiffusionColumn`, `isFilteredIndepPreBrownian_of_subsingleton`, `IsPriorBMSDE`, `isPriorBMSDE_iff`, `IsPriorBMSDE.ae_continuous`, `IsPriorBMSDE.memLp`, `bmsdeJointLikelihood`, `bmsdeLogLikelihoodSum`, `bmsdeLogLikelihoodSum_eq_log_jointLikelihood`, `exp_bmsdeLogLikelihoodSum_eq_jointLikelihood` |
| Section 2, Definition 2, Eq. (1) | `Papers/arxiv_2505_17150/VariationalInference.lean` | `bmsdePosteriorDrift`, `IsPosteriorBMSDE`, `isPosteriorBMSDE_iff`, `isPosteriorBMSDE_zero_control_iff` |
| Section 2, Proposition 1, Eq. (2) & Formalization Note 1 (`main.tex:152`) | `Papers/arxiv_2505_17150/VariationalInference.lean` | `bmsdeControlEnergy`, `bmsdeELBO`, `bmsdeELBO_eq_sub`, `bmsdeELBO_le_log_marginalLikelihood`, `bmsdeELBO_eq_log_marginalLikelihood_sub_klDiv`, `bmsdeControlEnergy_eq_half_multiQuadVar`, `toReal_klDiv_multiGirsanovMeasure_eq_integral_bmsdeControlEnergy`, `bmsdeELBO_le_log_marginalLikelihood_multiGirsanov`, `bmsdeELBO_eq_log_marginalLikelihood_sub_klDiv_multiGirsanov`, `exists_counterexample_sum_log_marginal_elbo`, `exists_wiener_bmsdeELBO_witness` |
| Section 3.1, Eq. (3) | `Papers/arxiv_2505_17150/OptimalControl.lean` | `hjbeExactControl`, `hjbeExactControl_apply`, `hjbeExactControl_stateIndependent` |
| Section 3.1, Proposition 2, Eqs. (4)–(6) & Formalization Note 2 (`main.tex:182`) | `Papers/arxiv_2505_17150/OptimalControl.lean` | `gaussianMarginalLikelihood_eq_multivariateGaussianPDFReal`, `integral_multivariateGaussian_obsLikelihood_eq`, `integral_obsLikelihood_eq_of_hasLaw_multivariateGaussian`, `log_multivariateGaussianPDFReal_eq`, `hasFDerivAt_log_multivariateGaussianPDFReal_comp`, `hasGradientAt_log_multivariateGaussianPDFReal_comp`, `gradient_log_multivariateGaussianPDFReal_comp`, `linearOptimalControlCLM`, `linearOptimalControlMatrix`, `adjoint_toEuclideanLin_apply`, `hjbeExactControl_gaussian_eq_linearOptimalControl`, `hjbeExactControl_gaussian_clm_eq`, `hjbeExactControl_gaussian_matrix_eq`, `hjbeExactControl_hasLaw_gaussian_matrix_eq`, `exists_counterexample_zeroMean_obsLikelihood_hjbe` |
| Section 3.1, Eqs. (3), (7)–(11) | `Papers/arxiv_2505_17150/LinearPriorOU.lean` | `linearPriorDrift1D`, `ornsteinUhlenbeckPathwise_eq_linearPriorIntegral`, `linearPriorOUVec`, `ornsteinUhlenbeckPathwise_flow`, `linearPriorOUVec_eq_pathwise_of_le`, `linearPriorMean1D`, `linearPriorDriftIntegral_eq_linearPriorMean1D`, `linearPriorMean1D_eq_ornsteinUhlenbeckMean`, `linearPriorOU_ae_eq_wienerIntegral`, `ornsteinUhlenbeckPathwise_ae_eq_wienerIntegral_Ioc`, `integral_linearPriorOU_eq_linearPriorMean1D`, `condExp_ornsteinUhlenbeckPathwise_eq_linearPriorMean1D`, `linearPriorMeanVec`, `linearPriorMeanDerivVec`, `hasDerivAt_linearPriorMean1D`, `linearPriorCovIntegral`, `linearPriorCov`, `linearPriorCovIntegral_eq_linearPriorCov`, `covariance_linearPriorOU_eq_linearPriorCov`, `covariance_linearPriorOUVec_eq_linearPriorCov`, `linearPriorCov_diag_eq_ornsteinUhlenbeckVar`, `isSymm_linearPriorCov`, `posSemidef_linearPriorCov`, `posDef_linearPriorCov_add`, `hasLaw_linearPriorOUVec`, `integral_obsLikelihood_linearPriorOUVec_eq`, `condExp_obsLikelihood_ornsteinUhlenbeckPathwise_eq`, `linearOptimalControl1D`, `linearOptimalControl1DVec`, `linearOptimalControl1DFuture`, `linearOptimalControl1DFutureVec`, `linearOptimalControl1DFuture_eq_linearOptimalControl1D`, `linearOptimalControl1DFutureVec_eq_linearOptimalControl1DVec`, `linearOptimalControl1DFuture_eq_zero_of_le`, `linearOptimalControl1DFutureVec_eq_zero_of_le`, `linearOptimalControl1D_eq_hjbe`, `linearOptimalControl1DFuture_eq_hjbe`, `linearOptimalControl1D_eq_hjbe_of_ouProcess`, `linearOptimalControl1DFuture_eq_hjbe_of_ouProcess` |
| Section 3.2, Eqs. (12)–(13), tractable linear log-likelihood, and MA-fBM extension | `Papers/arxiv_2505_17150/HybridNeuralSDE.lean` | `hybridPriorDrift1D`, `hybridPriorDiffusion1D`, `IsHybridPriorBMSDE1D`, `hybridControl`, `hybridControl1DVec`, `hybridControl1DVec_eq_of_lt`, `hybridControl1DVec_eq_residual_of_le`, `IsHybridPosteriorBMSDE1D`, `hybridPosteriorDrift1D_ofLp`, `isHybridPosteriorBMSDE1D_zero_residual_iff`, `norm_sq_hybridControl_eq`, `bmsdeControlEnergy_hybridControl_zero_residual`, `bmsdeELBO_hybridControl_zero_residual`, `linearMarginalLogLikelihood1D`, `linearMarginalLogLikelihood1D_eq_closedForm`, `bmsdeELBO_tilted_eq_log_marginalLikelihood`, `maFbmHybridPriorDrift`, `maFbmHybridPriorDiffusion`, `IsMaFbmHybridPriorBMSDE`, `IsMaFbmHybridPosteriorBMSDE` |
| Section 4 (*Experiments*, architectural and noise covariance setup) | `Papers/arxiv_2505_17150/HybridNeuralSDE.lean` | `isotropicObsCov`, `posDef_isotropicObsCov`, `posDef_linearPriorCov_add_isotropicObsCov`, `threeLayerTanhMLPSpec`, `threeLayerTanhEval1D`, `threeLayerTanhEval1D_zero_output`, `exists_hybrid_neural_sde_optimal_control_witness` |
