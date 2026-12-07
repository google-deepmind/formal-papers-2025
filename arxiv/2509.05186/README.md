# Probabilistic Operator Learning: Generative Modeling and Uncertainty Quantification for Foundation Models of Differential Equations

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Benjamin J. Zhang, Siting Liu, Stanley J. Osher, and Markos A. Katsoulakis**, *"Probabilistic operator learning: generative modeling and uncertainty quantification for foundation models of differential equations"*, `arXiv:2509.05186v2` (2025).

## Source & Attribution

- **Title**: *Probabilistic operator learning: generative modeling and uncertainty quantification for foundation models of differential equations*
- **Author(s)**: Benjamin J. Zhang, Siting Liu, Stanley J. Osher, Markos A. Katsoulakis
- **Copyright**: Copyright © 2025 Benjamin J. Zhang, Siting Liu, Stanley J. Osher, Markos A. Katsoulakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.05186 (`arXiv:2509.05186v2`); arXiv stat.ML (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, measure-theoretic and Markov-kernel constructions, theorems, remarks, and analytical benchmark derivations of `arXiv:2509.05186v2` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2509_05186`. Empirical neural-network training runs, transformer hyperparameters, and numerical error tables in Section 5 and Appendix A are computational experiments illustrating the formalized theory.

## Section-to-Module Mapping

| Paper Section | Lean Module | Mathematical Content |
|:--- |:--- |:--- |
| **Section 2** | `Papers.arxiv_2509_05186.RandomDE` | Random initial-boundary value evolution PDEs on Banach spaces, random ODEs, discrete-time deterministic transition kernels and trajectory measures (eq. (192)), the linear random ODE of Example 1, random boundary value problems and the 1D reaction-diffusion BVP with central-difference stencil measures of Example 2, and the cubic flux conservation-law PDE of Example 3. |
| **Section 3** | `Papers.arxiv_2509_05186.ProbabilisticICON` | Data-generating joint and marginal condition-QoI distributions, forward-inverse coordinate exchange symmetry, empirical and population least-squares objectives, multi-prompt ICON joint and conditional measures, Hilbert-space $L^2$ conditional expectation optimality and uniqueness, classical supervised operator learning optimality (Remark 3.3), equivalence with the Bayesian posterior predictive distribution, and latent parameter re-parametrization invariance. |
| **Section 4** | `Papers.arxiv_2509_05186.GenerativeICON` | Infinite-dimensional conditional generative models and Generative ICON (`IsCondGenerativeMap`, `IsGenICON`), existence of GenICON pushing a non-atomic reference measure on a separable Banach space forward to the posterior predictive distribution (`\label{thm:genicon_existence}`, Remark 4.1), equality of the expected GenICON operator with the deterministic ICON conditional expectation operator, predictive variance and observable pushforwards, and $(f, \Gamma)$-divergence GAN formulations including Fenchel duality for $f(x) = x \log x$ with $f^\star(p) = e^{p-1}$ and the one-sided Lipschitz gradient penalty. |
| **Section 5** | `Papers.arxiv_2509_05186.Benchmarks` | Analytical derivations for the benchmark RDE problems: 1-demo parameter identifiability for the 2-parameter linear ODE, the non-identifiable hyperbola fiber manifold $\{\eta_1 \eta_3 = \gamma_1^\star, \eta_2 = \gamma_2^\star\}$ of the 3-parameter ODE, coincidence of the Bayesian posterior predictive distribution and its mean across identifiable Dirac posteriors and manifold-supported posteriors, conditional expectation denoising under additive zero-mean noise, and the exact 1D Dirichlet Poisson solution operator with mean and variance characterizations under additive spatial offset noise and random right boundary conditions $u_1 \mid u_r \sim \mathcal{U}[u_r - \delta, u_r + \delta]$. |

## Highlighted Theorems

- **Least-Squares Optimality of Conditional Expectation**:
  - `Papers.arxiv_2509_05186.condExp_mse_pythagorean`, `Papers.arxiv_2509_05186.condExp_mse_le`, `Papers.arxiv_2509_05186.condExp_mse_eq_iff_ae_eq`, `Papers.arxiv_2509_05186.condExp_is_unique_mse_minimizer`: Hilbert-space $L^2(\Sigma; Z)$ Pythagorean decomposition, optimality, and uniqueness up to almost-everywhere equality.
  - `Papers.arxiv_2509_05186.iconRegressionOp_comp_fst_ae_eq_condExp`, `Papers.arxiv_2509_05186.iconPopulationMSE_iconRegressionOp_le`, `Papers.arxiv_2509_05186.iconPopulationMSE_eq_iff_ae_eq`: Factored operator optimality of $\mathcal{T}^\star(y^J; \{(y^j, z^j)\}_{j=1}^{J-1}) = \mathbb{E}[z^J \mid y^J, \{(y^j, z^j)\}_{j=1}^{J-1}]$.
- **Implicit Bayesian Inference & Latent Re-parametrization Invariance**:
  - `Papers.arxiv_2509_05186.iconJointMeasure_eq_compProd_posteriorPredictiveKernel`, `Papers.arxiv_2509_05186.posteriorPredictiveKernel_ae_eq_iconCondKernel`, `Papers.arxiv_2509_05186.iconRegressionOp_iconCondKernel_ae_eq_posteriorPredictive`: Coincidence of the ICON conditional distribution and conditional mean with the Bayesian posterior predictive distribution and its mean.
  - `Papers.arxiv_2509_05186.iconJointMeasure_map_of_factor`, `Papers.arxiv_2509_05186.iconCondKernel_map_of_factor`: Invariance of the ICON joint and posterior predictive laws under measurable latent parameter mappings $\zeta = g(\alpha)$.
- **Existence of Generative ICON**:
  - `Papers.arxiv_2509_05186.exists_isGenICON`, `Papers.arxiv_2509_05186.exists_isGenICON_posteriorPredictiveKernel`, `Papers.arxiv_2509_05186.exists_isGenICON_iconCondKernel`: Existence of a jointly measurable map $\mathcal{G} : H \times Y \times (Y \times Z)^{J-1} \to Z$ pushing any non-atomic probability measure $\mathbb{P}_\eta$ on a separable Banach space $H$ forward to the posterior predictive distribution on a separable Hilbert/Banach space $Z$.
- **Mean GenICON Recovers Deterministic ICON**:
  - `Papers.arxiv_2509_05186.integral_genICON_eq_iconRegressionOp`, `Papers.arxiv_2509_05186.integral_genICON_comp_fst_ae_eq_condExp`: For every query and context $(y^J, \{(y^j, z^j)\}_{j=1}^{J-1})$, the Bochner integral $\int_H \mathcal{G}(\eta, y^J, \{(y^j, z^j)\}_{j=1}^{J-1})\,\mathbb{P}_\eta(\mathrm{d}\eta)$ equals $\mathcal{T}^\star(y^J; \{(y^j, z^j)\}_{j=1}^{J-1})$.
