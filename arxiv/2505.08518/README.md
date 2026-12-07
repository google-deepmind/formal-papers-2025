# SPP-SBL: Space-Power Prior Sparse Bayesian Learning for Block Sparse Recovery

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *SPP-SBL: Space-Power Prior Sparse Bayesian Learning for Block Sparse Recovery*
- **Author(s)**: Yanhao Zhang, Zhihan Zhu, Yong Xia
- **Copyright**: Copyright © 2026 Yanhao Zhang, Zhihan Zhu, Yong Xia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.08518 (`arXiv:2505.08518v2`, preprint May 2025); DOI: https://doi.org/10.1109/TSP.2026.3671631; IEEE Transactions on Signal Processing, vol. 74, pp. 1293–1308, 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

This directory formalizes the mathematical definitions, Bayesian model, derivations, theorems,
algorithmic invariants, and complexity analysis of `arXiv:2505.08518v2`
(`SPP_SBL.tex`), entirely under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

## Mathematical Coverage

Formalized mathematical content covers Sections II–V and Appendix B:

- **Section II (Variance Transformation Framework)**: Definition 1 (coordinatewise reciprocal
  operator), Examples 1–4 (PC-SBL, A-EBSBL, Non-Uniform Burst-Sparsity, RCS-SBL) on multivariate
  and univariate Gaussian densities, symmetry and asymmetry of coupling matrices, and the
  symmetric diversified coupling matrix $T_{\mathrm{SPP}}$ (including strict diagonal-dominance
  positive-definiteness and a singularity boundary witness for Remark 1).
- **Section III (Space-Power Prior Bayesian Model)**: Space-Power Prior density factorization
  (plus `withDensity` measure equalities across Examples 1–4 and SPP), Remark 2 (reduction to
  standard SBL at $\vec{\beta} = 0$ and PC-SBL at uniform $\beta$), hierarchical Gamma
  hyperpriors, exact conjugate Gaussian Gibbs posterior equality, MAP optimality of
  $\mu = \gamma \Sigma \Phi^\top y$, and the Woodbury covariance and posterior-mean identities.
- **Section IV (Bayesian Inference & SPP-SBL Algorithm)**: General measure-theoretic EM ELBO
  decomposition, lower bound, tangency, and monotonicity (bridged to
  `InformationTheory.variationalELBO` and `InformationTheory.klDiv`, and instantiated on the
  continuous SPP-SBL model over $\mathbb{R}^N$ including exact $\gamma$-step monotonicity),
  complete-data log-joint decoupling (Eq. (31)), exact multivariate Gaussian posterior
  second moments and expected residual norm squared deriving both $Q(\alpha, \vec{\beta})$
  (Eqs. (33)–(36)) and $Q(\gamma)$ (Eq. (37)), exact partial
  derivatives of $Q(\alpha, \vec{\beta})$ with respect to $\alpha_i$ and $\beta_i$,
  stationary-point interval bounds (with an explicit $N = 2$ critical-point witness) and
  analytical update for $\alpha_i$, exact equivalence of the $\beta_i$-stationarity equation with
  the cubic polynomial, **Theorem 1** (unique positive real root, Vieta root-product identity,
  strict global maximality, and three-distinct-real-roots identification via `Cubic.realRoot3`),
  depressed cubic and principal-branch complex Cardano formulas (`cardanoRoot₁ = realRoot3`
  together with `cardanoRoot₂ = realRoot1` and `cardanoRoot₃ = realRoot2`), **Theorem 2**
  ($0 < \beta_i < c / d$ and the sharper bound $c / (B + d)$), noise-precision $\gamma$-update,
  and **Algorithm 1** invariant preservation across arbitrary iterations.
- **Section V.A & Appendix B**: Monotonicity of the $\alpha_i$ update with respect to boundary
  coupling weights, per-iteration arithmetic complexity bound $\mathcal{O}(M^2 N)$ via Woodbury,
  and a concrete non-degenerate $M = 2, N = 3$ joint witness.

Empirical simulation benchmarks, synthetic/real-world datasets, plots, and runtime tables in
Section VI and Appendices A, C, and D contain no mathematical theorems to prove and are outside
formalization scope. Three minor statement discrepancies in intermediate derivations of
`arXiv:2505.08518v2` are documented with formal counterexamples and exact repairs under
[Formalization Notes](#formalization-notes) below.

## Formalization Notes

1. **Space-Power Prior Product-of-Powers Equality (Eq. (21), `SPP_SBL.tex:402-406`, `arXiv:2505.08518v2`)**:
   - **Compiled statement**: Equations (20)–(21) write an equality of densities
     $$\mathcal{N}\!\left(0, (\alpha_i + \beta_{i-1}\alpha_{i-1} + \beta_i\alpha_{i+1})^{-1}\right)
       = \mathcal{N}(0, \alpha_i^{-1}) \cdot \mathcal{N}(0, \alpha_{i-1}^{-1})^{\beta_{i-1}}
         \cdot \mathcal{N}(0, \alpha_{i+1}^{-1})^{\beta_i}.$$
   - **Observation & Counterexample**: The left-hand side is a normalized Gaussian probability
     density in $x_i$, whereas the right-hand side is a product of powers of Gaussian densities
     whose normalizing constant differs (at $\alpha_{i-1}=\alpha_i=\alpha_{i+1}=1$,
     $\beta_{i-1}=\beta_i=1$, $x_i=0$, LHS $= \sqrt{3/(2\pi)}$ vs. RHS $= (2\pi)^{-3/2}$;
     proved in `Papers.arxiv_2505_08518.erratum_spp3_not_eq` in `VarianceFramework.lean`).
   - **Exact repair**: The two expressions are proportional as functions of $x_i$ with an explicit
     positive normalizing factor independent of $x_i$ (`Papers.arxiv_2505_08518.spp_power_product_proportional`).
     All subsequent derivations in the paper use the normalized density Eq. (20) / Eq. (22).

2. **EM Lower-Bound Identity and Tangency of $Q(\Theta \mid \Theta^{(t-1)})$ (Eq. (30), `SPP_SBL.tex:488-494`, `arXiv:2505.08518v2`)**:
   - **Compiled statement**: Equation (30) writes
     $$\log p(\Theta \mid \mathbf{y})
       = \log \int p(\Theta \mid \mathbf{x}, \mathbf{y})\,
         p(\mathbf{x} \mid \mathbf{y}, \Theta^{(t-1)})\, d\mathbf{x}
       \ge \mathbb{E}_{\mathbf{x} \mid \mathbf{y}, \Theta^{(t-1)}}[\log p(\Theta \mid \mathbf{x}, \mathbf{y})]
       \triangleq Q(\Theta \mid \Theta^{(t-1)})$$
     and claims $Q(\Theta \mid \Theta^{(t-1)})$ is a tangent lower bound to $\log p(\Theta \mid \mathbf{y})$.
   - **Observation & Counterexamples**: Substituting $p(\mathbf{x} \mid \mathbf{y}, \Theta^{(t-1)})$
     for the marginal latent density $p(\mathbf{x} \mid \mathbf{y})$ in Bayes' rule and omitting
     the entropy / reference-density ratio breaks both the integral identity and the lower bound:
     - *Continuous Gaussian density* (`Papers.arxiv_2505_08518.erratum_eq_Q1_continuous_counterexample`, `EMDerivation.lean`):
       on $\mathbb{R} \times \mathbb{R}$ with Lebesgue measure and $p(\theta, x) = \phi(\theta)\phi(x - \theta)$,
       $\int_{\mathbb{R}} p(0 \mid x)p(x \mid 0)\,dx = \sqrt{2/(3\pi)} \ne 1/\sqrt{2\pi} = p(0)$ and
       $Q(0 \mid 0) = -\frac{1}{2}\log\pi - \frac{1}{4} > -\frac{1}{2}\log(2\pi) = \log p(0)$.
     - *Discrete companion* (`Papers.arxiv_2505_08518.erratum_eq_Q1_counterexample`, `EMDerivation.lean`):
       on `Bool × Bool` with counting measure and $p(\Theta=b, X=b) = 3/8$, $p(\Theta=b, X=\neg b)=1/8$,
       $\sum_x p(\mathrm{false} \mid x)p(x \mid \mathrm{false}) = 5/8 \ne 1/2 = p(\mathrm{false})$ and
       $Q(\mathrm{false} \mid \mathrm{false}) > \log(1/2)$.
   - **Exact repair**: On any measure space $(X, \nu)$, the evidence lower bound
     $\mathcal{L}(\Theta \mid \Theta^{(t-1)}) = \mathbb{E}_q[\log(p(\Theta, \mathbf{x} \mid \mathbf{y})/q(\mathbf{x}))]$
     (with $q(\mathbf{x}) = p(\mathbf{x} \mid \mathbf{y}, \Theta^{(t-1)})$) satisfies the exact KL
     decomposition $\log p(\Theta \mid \mathbf{y}) - \mathcal{L}(\Theta \mid \Theta^{(t-1)}) = D_{\mathrm{KL}}(q \,\|\, p(\cdot \mid \mathbf{y}, \Theta)) \ge 0$
     with tangency at $\Theta = \Theta^{(t-1)}$ (`emElbo_decomposition`, `emElbo_le_log_marginal`,
     `emElbo_self_eq_log_marginal`, bridged to `InformationTheory.variationalELBO` and
     `InformationTheory.klDiv` in `log_marginal_eq_klDiv_add_emElbo`). Since $\mathcal{L}$ and $Q$
     differ by a $\Theta$-independent constant, maximizing $Q$ still yields EM monotonicity
     (`em_monotonicity`, instantiated on the continuous SPP-SBL model in `spp_em_monotonicity` and
     `spp_em_monotonicity_gamma_step`).

3. **Noise-Precision Surrogate $Q(\gamma)$ and Update Rule (Eq. (37), `SPP_SBL.tex:539-540`; Eq. (55), `SPP_SBL.tex:689`, `arXiv:2505.08518v2`)**:
   - **Compiled statement**: With prior $p(\gamma) = \mathrm{Gamma}(\gamma \mid g, h) \propto \gamma^{g-1}e^{-h\gamma}$
     in Eq. (26) (`SPP_SBL.tex:451`), Eq. (37) writes $Q(\gamma \mid \gamma^{(t-1)}) = -\frac{\gamma}{2}\mathbb{E}[\|\mathbf{y}-\boldsymbol{\Phi}\mathbf{x}\|_2^2] + (\frac{M}{2}+g)\log\gamma - h\gamma$, yielding Eq. (55): $\gamma = (M + 2g)/(\mathbb{E}[\|\mathbf{y}-\boldsymbol{\Phi}\mathbf{x}\|_2^2] + 2h)$.
   - **Observation & Counterexample**: Since $\log p(\gamma) = (g-1)\log\gamma - h\gamma + \mathrm{const}$,
     Eq. (37) differs from $\mathbb{E}[\log p(\gamma) + \log p(\mathbf{y} \mid \mathbf{x}, \gamma)]$
     by $+\log\gamma$. For $M = 2, g = 1, h = 1$ (realized by a concrete $2 \times 3$ Gaussian
     posterior with expected squared residual $2$), the exact `Gamma(1, 1)` objective has unique
     global maximizer $\gamma^* = 1/2$, whereas Eq. (55) returns $\gamma = 1 \ne 1/2$
     with strictly smaller objective value (`Papers.arxiv_2505_08518.erratum_qGamma_and_updateGamma`
     in `PosteriorAndEM.lean`).
   - **Exact repair**: Under `Gamma(g, h)` (when $M + 2(g - 1) > 0$), the exact EM surrogate is
     `qGammaTrue` (`integral_log_gammaPrior_add_obsLikelihood`) with unique global maximizer
     $\gamma^* = (M + 2(g - 1))/(\|\mathbf{y}-\boldsymbol{\Phi}\boldsymbol{\mu}\|_2^2 + \mathrm{tr}(\boldsymbol{\Sigma}\boldsymbol{\Phi}^\top\boldsymbol{\Phi}) + 2h)$
     (`qGammaTrue_le_at_gammaUpdateTrue`, `qGammaTrue_eq_at_gammaUpdateTrue_iff`). Equivalently,
     Eq. (37) and Eq. (55) are exact under the shifted prior `Gamma(g + 1, h)`
     (`qGammaPaper_le_at_gammaUpdatePaper`, `qGammaPaper_eq_at_gammaUpdatePaper_iff`).

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2505_08518.lean` | Umbrella import re-exporting all modules |
| `Papers/arxiv_2505_08518/Defs.lean` | Core definitions (`vecInv`, coupling matrices, priors, posterior parameters, EM surrogates, `betaCubic`) |
| `Papers/arxiv_2505_08518/VarianceFramework.lean` | Sections II & III.A: diagonal Gaussian factorization, Examples 1–4 (`withDensity` & PDFs), `tridiagonalMatrix` bridges, graph asymmetry, `T_SPP` strict diagonal-dominance positive-definiteness, Remark 2, and Eq. (21) analysis |
| `Papers/arxiv_2505_08518/PosteriorAndEM.lean` | Sections III.B & IV: conjugate Gaussian Gibbs posterior, MAP optimality, Woodbury covariance & posterior-mean capacitance identities, log-joint decoupling, Gaussian moments, E-step derivations for `qAlphaBeta` & `qGammaTrue`, and $\gamma$-update |
| `Papers/arxiv_2505_08518/EMDerivation.lean` | Section IV: general measure-theoretic EM ELBO/monotonicity (`variationalELBO` & `klDiv` bridges), continuous SPP-SBL EM monotonicity on $\mathbb{R}^N$, and continuous + discrete Eq. (30) counterexamples |
| `Papers/arxiv_2505_08518/AlphaUpdate.lean` | Sections IV & V.A: `α`-derivative, stationary-point interval bounds + $N = 2$ critical-point witness, analytical update, and boundary-shrinkage monotonicity |
| `Papers/arxiv_2505_08518/BetaCubic.lean` | Section IV: `β`-derivative, cubic equivalence, Theorem 1, Vieta product, `Cubic.realRoot3` identification, depressed cubic and principal-branch complex Cardano root identification, and Theorem 2 |
| `Papers/arxiv_2505_08518/AlgorithmAndWitnesses.lean` | Algorithm 1 iteration, `cardanoRoot₁` equivalence, & invariant preservation, Appendix B $\mathcal{O}(M^2 N)$ complexity bound, and concrete $M = 2, N = 3$ joint witness |
