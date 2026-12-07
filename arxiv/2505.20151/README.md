# The Evolving Categories Multinomial Distribution (`arXiv:2505.20151v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in **Ricardo Carrizo Vergara, Marc Kéry, and Trevor Hefley**, *"The evolving categories multinomial distribution: introduction with applications to movement ecology and vote transfer"* (`arXiv:2505.20151v1`).

## Formalization Notes

All numbered definitions and propositions in `arXiv:2505.20151v1` (Definition 2.1 and Propositions 2.1–2.4, 3.1–3.4, and 4.1–4.2) hold as stated and are formalized directly on canonical probability-measure carriers. One prose remark in Section 6.1 requires qualification when $n \ge 2$:

### 1. Section 6.1, Equation `(6.1)` (`\label{Eq:FullPathIndependent}`, `main.tex:888-894`)

- **Source statement (`arXiv:2505.20151v1`, Section 6.1, lines 888–894)**: Discussing the ECM-Poisson distribution of Section 3, the text states that a structure of independent Poisson counts across space-time cells is retrieved as a particular case of the ECM-Poisson distribution when the full-path probabilities factor as
  $$p_{l_1, \ldots, l_n}^{(1, \ldots, n)} = p_{l_1}^{(1)} \cdots p_{l_n}^{(n)}.$$
- **Discrepancy for $n \ge 2$**: In the ECM-Poisson construction of Section 3, a single population size $N \sim \mathrm{Poisson}(\lambda)$ is shared across all $n$ index times, so $\sum_{l=1}^{m_k} Q_l^{(k)} = N$ at every time $k \in \{1, \ldots, n\}$. Consequently, when $n \ge 2$, $\lambda > 0$, and $p_l^{(k)}, p_{l'}^{(k')} > 0$ for $k \neq k'$, Equation `(6.1)` gives $p_{l, l'}^{(k, k')} = p_l^{(k)} p_{l'}^{(k')} > 0$, and Proposition 3.4 (`Eq:CovECMPoisson`, `main.tex:426`) yields strictly positive cross-time covariance
  $$\mathrm{Cov}(Q_l^{(k)}, Q_{l'}^{(k')}) = \lambda p_l^{(k)} p_{l'}^{(k')} > 0,$$
  precluding independence of counts across distinct time indices $k \neq k'$.
- **Counterexample & formalized repairs (`Papers/arxiv_2505_20151/ModelsAndWitnesses.lean`)**:
  - **Counterexample**: For $n = 2$, $m = (2, 2)$, $\lambda = 1 > 0$, and uniform full-path probabilities $p_{l_1, l_2}^{(1, 2)} = 1/4 = (1/2)(1/2) > 0$ (`pUnifTwoByTwo`), `isProductPathProb_pUnifTwoByTwo` verifies Equation `(6.1)`, while `covariance_ecmPoisson_pUnifTwoByTwo_ne_zero` and `not_indepFun_ecmPoisson_pUnifTwoByTwo` prove $\mathrm{Cov}(Q_1^{(1)}, Q_1^{(2)}) = 1/4 \neq 0$ and non-independence of $Q_1^{(1)}$ and $Q_1^{(2)}$ under `ecmPoissonMeasure 1 pUnifTwoByTwo`.
  - **Repairs**: (1) For fixed population size $N$ (the ECM distribution of Section 2), Equation `(6.1)` implies mutual independence of the one-time count vectors $(\vec{Q}^{(1)}, \ldots, \vec{Q}^{(n)})$ (`map_timeSlice_pi_ecmMeasure_of_isProductPathProb`, `iIndepFun_timeSlice_of_isProductPathProb`); and (2) flattening disjoint space-time regions into a single-step ($n = 1$) ECM-Poisson arrangement yields mutually independent Poisson cell counts (`ecmPoissonMeasure_eq_pi_of_one`, `iIndepFun_ecmPoissonMeasure_of_one`).

## Source & Attribution

- **Title**: *The evolving categories multinomial distribution: introduction with applications to movement ecology and vote transfer*
- **Author(s)**: Ricardo Carrizo Vergara, Marc Kéry, Trevor Hefley
- **Copyright**: Copyright © 2025 Ricardo Carrizo Vergara, Marc Kéry, Trevor Hefley (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.20151 (`arXiv:2505.20151v1`); arXiv stat.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, lemmas, propositions, and theorems in `Papers.arxiv_2505_20151` and its supporting `PaperLib.Probability.Distributions.{BivariateBinomial,BivariatePoisson}` modules compile with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or conditional conjecture hypotheses.

- **Formalized mathematical content**: Definition 2.1 (`Def:ECMDistribution`), Propositions 2.1–2.4 (`Prop:CharFunctionQ`, `Prop:OneTimeDistQ`, `Prop:TwoTimesDistQ`, `Prop:MomentsECM`), Propositions 3.1–3.4 (`Prop:CharFunctionQPoisson`, `Prop:OneTimeDistQPoisson`, `Prop:TwoTimesDistQPoisson`, `Prop:MeanCovQPoisson`), the Section 4.1 multivariate central limit theorem (`Eq:QasymptGaussian`) and Gaussian pseudo-likelihood moment matching, Propositions 4.1–4.2 (`Prop:PairsECMBivariateBinomial`, `Prop:ECMPoissonPairBivariatePoisson`) together with Kawamura's bivariate binomial and bivariate Poisson probability mass formulas (`Eq:BivBinomialProb`, `Eq:BivPoissonProb`) and the pairwise composite log-likelihood decomposition (`Eq:ECMCompositeLoglikelihood`), the Section 5 analytical model constructions and stochastic processes (survey arrangements `Eq:PathProbPHI`, steady-state 2D OU `steadyStateOUProcess`, exploratory 2D Brownian motion `brownian2DProcess`, non-steady-state 2D OU `nonSteadyOU2DProcess`, instantaneous quadratic-variation speed limits `Eq:OUQuadraticvariationSigma`, behavioral trajectory mixture `chickenMixtureProcess` with `Eq:XMixtureOUBrown`, `Eq:OneTimeMarginalMixture`, `Eq:TwoTimesMarginalMixture`, and vote-transfer conditional log-likelihood `Eq:LogLikeVoteTransfer`), and the Section 6–7 comparisons, posterior population size (`Eq:FullPathIndependent`, `Eq:PathProbMarkov`, `Eq:NConditionalQ`), and Appendix A proofs (`App:Proofs`).
- **Non-theorem empirical & simulation material**: Numerical Monte Carlo bias/RMSE tables, bootstrap confidence intervals, correlograms, lesser prairie-chicken telemetry count fits, and 2021 Chilean presidential election estimates (Tables 1–4, Figures 1–9, and Appendix B `App:DetailsSimu`) are empirical/numerical illustrations rather than mathematical theorems. See `## Formalization Notes` for a formalization note on the prose remark around Equation `(6.1)` in Section 6.1.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2505_20151/Defs.lean` | Full-path, one-time, two-time, and conditional probability simplices, `ecmMeasure`, `ecmPoissonMeasure`, `sumIndepMultinomialKernel`, and discrete characteristic-function / Fourier uniqueness bridges |
| `Papers/arxiv_2505_20151/ECMDistribution.lean` | Section 2 & Appendix A.1–A.4: Propositions 2.1, 2.2, 2.3, and 2.4 for the ECM distribution |
| `Papers/arxiv_2505_20151/ECMPoisson.lean` | Section 3 & Appendix A.5–A.8: Propositions 3.1, 3.2, 3.3, and 3.4 for the ECM-Poisson distribution |
| `Papers/arxiv_2505_20151/Inference.lean` | Section 4 & Appendix A.9–A.10: multivariate Gaussian CLT (`Eq:QasymptGaussian`), MGLE pseudo-likelihood, Propositions 4.1 & 4.2, and MCLE pairwise composite log-likelihood (`Eq:ECMCompositeLoglikelihood`) |
| `Papers/arxiv_2505_20151/Applications.lean` | Section 5: moving-individual survey counts (`Eq:PathProbPHI`), spatial inhomogeneous Poisson & bivariate Poisson pair marginals, behavioral trajectory mixture marginals, and vote-transfer conditional log-likelihood (`Eq:LogLikeVoteTransfer`) |
| `Papers/arxiv_2505_20151/SteadyStateOU.lean` | Section 5.1.1: canonical 2D steady-state Ornstein–Uhlenbeck process `steadyStateOUProcess`, Gaussianity, covariance, Langevin integral SDE, speed limit (`Eq:OUQuadraticvariationSigma`), and survey-count law |
| `Papers/arxiv_2505_20151/MovementProcesses.lean` | Sections 5.1.1–5.1.2: 2D exploratory Brownian motion `brownian2DProcess`, non-steady-state 2D OU `nonSteadyOU2DProcess` with asymptotic mean/variance convergence, and behavioral mixture `chickenMixtureProcess` (`Eq:XMixtureOUBrown`) |
| `Papers/arxiv_2505_20151/ModelsAndWitnesses.lean` | Sections 6–7: product-path & Poisson point process comparison (`Eq:FullPathIndependent`), inhomogeneous Markov path factorization (`Eq:PathProbMarkov`), Bayes posterior population size (`Eq:NConditionalQ`), and intended-domain non-vacuity witness |
| `PaperLib/Probability/Distributions/BivariateBinomial.lean` | Classical Kawamura (1973) bivariate Bernoulli and bivariate binomial distributions, marginals, characteristic function, singleton PMF, and covariance |
| `PaperLib/Probability/Distributions/BivariatePoisson.lean` | Classical Kawamura (1973) trivariate-reduction bivariate Poisson distribution, marginals, characteristic function, singleton PMF, and covariance |
