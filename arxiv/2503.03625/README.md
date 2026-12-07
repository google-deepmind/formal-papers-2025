# Deterministic Global Optimization of the Acquisition Function in Bayesian Optimization: To Do or Not To Do?

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical formulations, benchmark definitions, Bayesian
Optimization loop properties, and conditional logistic regression theorems from
`arXiv:2503.03625` (`main_arXiv.tex`, dated 2025-12-17).

## Source & Attribution

- **Title**: *Deterministic Global Optimization of the Acquisition Function in Bayesian Optimization: To Do or Not To Do?*
- **Author(s)**: Anastasia Georgiou, Daniel Jungen, Luise Kaven, Verena Hunstig, Constantine Frangakis, Ioannis Kevrekidis, Alexander Mitsos
- **Copyright**: Copyright © 2025 Anastasia Georgiou, Daniel Jungen, Luise Kaven, Verena Hunstig, Constantine Frangakis, Ioannis Kevrekidis, Alexander Mitsos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.03625 (`arXiv:2503.03625v2`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers.arxiv_2503_03625` are proved `sorry`-free under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized pillars or
unproved conjectures.

The paper is primarily an empirical numerical study coupled with theoretical optimization
formulations and a statistical proof (Appendix S6, Result 1). Within scope:

- All mathematical objects, GP/BO formulations (`alg:bayes_opt`), LCB acquisition and exploration
  schedules, termination criteria (`eq:termination_critereon`), analytical benchmark functions,
  experimental setup specifications (`tab:testcase-setup-table`), discrete minimax subset
  problems (`sec:likelihood_of_success`), and the full two-arm and three-arm conditional logistic
  regression theory (`sec:stats_proof`, Result 1, asymptotic cMLE consistency, and misspecified
  two-stratum witness) are formally verified.
- External numerical simulation outputs produced by `BOTorch`/`GPYTorch`/`L-BFGS-B`/`MAiNGO`
  (reported empirical convergence rates, iteration histograms, t-test statistics, and regret plots
  in Tables 2–5 and Figures 1–4 / S1–S4) and the internal C-generator local-minimum realization
  for GKLS (`sec:gkls`, whose seed, parameters, domain, and reported global minimizers are
  captured in `GKLSInstanceSpec`) are outside the formal theorem scope.
- Four verified numerical/statement discrepancies in `arXiv:2503.03625` are documented with
  compiling counterexamples and sharp repairs in [Formalization Notes](#formalization-notes) and
  [Counterexamples.lean](Papers/arxiv_2503_03625/Counterexamples.lean).

## Module Map

- [Papers/arxiv_2503_03625.lean](Papers/arxiv_2503_03625/): root import module.
- [Defs.lean](Papers/arxiv_2503_03625/Defs.lean): `SolverKind`, zero-mean Matérn ($\nu = 5/2$) GP surrogate
  (`ZeroMeanMaternGP`, positive semidefiniteness via `Real.isPositiveDefiniteSub_maternCorrelation`),
  simple-kriging posterior mean/variance/std and marginal log-likelihood, LCB acquisition,
  Srinivas/Kandasamy schedules, box domains, outer/inner minimizers, termination criteria (`TC-1`,
  `TC-2.1`, verbatim and repaired `TC-2.2`), simple regret, and `BORunTrajectory`.
- [Benchmarks.lean](Papers/arxiv_2503_03625/Benchmarks.lean): 2D Müller-Brown potential (`tab:mb`), 2D Six-Hump Camelback,
  3D Ackley (bridged to `Optimization.ackleyStandard`), 4D Hartmann, 2D/3D/4D GKLS parameter
  specifications (`sec:gkls`), all 13 case-study setups (`tab:testcase-setup-table`), and discrete
  minimax subset optimization problems (`solverMinimaxValue`, `datasetMinimaxValue`).
- [BayesianOptimization.lean](Papers/arxiv_2503_03625/BayesianOptimization.lean): canonical path-space GP existence
  (`exists_zeroMeanMaternGP`), finite-dimensional Gaussian marginal laws, MLL equivalence to the
  multivariate normal log-density, Schur-complement posterior variance bounds, monotonicity of
  best-observed value and simple regret, smooth counterexample showing exact global inner
  optimization does not guarantee outer global optimality (`exists_exact_inner_minimizer_fails_outer_global`),
  Srinivas schedule endpoint bounds, and hierarchical `condConvergenceProb` tower/reproducibility
  laws (`sec:approach`).
- [ConditionalLogistic.lean](Papers/arxiv_2503_03625/ConditionalLogistic.lean): two-arm nuisance-parameter elimination
  and hypergeometric specialization via `TauCeti.Probability.hypergeometricMeasure`, conditional
  logistic probability `q(α, T)`, log-likelihood and score, Result 1 two-arm and three-arm
  exact score-root theorems under marginal equality (`eq:constancya`), and two-arm cMLE
  consistency in probability (`result1_cMLE_consistent_twoArm`).
- [ThreeArmLogistic.lean](Papers/arxiv_2503_03625/ThreeArmLogistic.lean): three-arm nuisance-parameter elimination,
  strict positivity of the normalizing sum, directional strict monotonicity of the score field,
  unique `(0, 0)` population root, and compact-box identifiability
  (`hasIdentifiableZero_popThreeArmCondScore_box`).
- [ThreeArmConsistency.lean](Papers/arxiv_2503_03625/ThreeArmConsistency.lean): empirical three-arm conditional score,
  uniform convergence over `[-R, R] × [-R, R]` via `strong_law_ae_real`, three-arm cMLE
  consistency in probability (`result1_threeArm_cMLE_consistent_maingo_ils_ims`), and concrete
  two-stratum misspecified witness (`result1_misspecified_witness`).
- [Counterexamples.lean](Papers/arxiv_2503_03625/Counterexamples.lean): compiling counterexamples and sharp repairs for
  the four discrepancies documented in [Formalization Notes](#formalization-notes).
- [Formalization Notes](#formalization-notes): detailed record of the four verified source discrepancies.

## Formalization Notes

### Mathematical Notes and Discrepancies (`arXiv:2503.03625`)

Formalization notes comparing `main_arXiv.tex` (`arXiv:2503.03625`,
dated 2025-12-17) against the Lean 4 formalization in `Papers/arxiv_2503_03625/`. All
counterexamples and sharp repairs compile under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) in [Counterexamples.lean](Papers/arxiv_2503_03625/Counterexamples.lean).

### 1. Claimed Global Minimizer and Value for the 4D Hartmann Benchmark

- **Source statement** (`main_arXiv.tex`, Supporting Information, 4D Hartmann section, lines 1368–1395):
  Defines the unnormalized 4D Hartmann objective
  $f(\boldsymbol{x}) = -\sum_{i=1}^4 \alpha_i \exp(-\sum_{j=1}^4 A_{ij}(x_j - P_{ij})^2)$
  on $[0, 1]^4$ and states that its global minimum is located at
  $(0.1146, 0.5556, 0.8525, 0.8525)^T$ with objective value $f(\boldsymbol{x}^*) \approx -3.3224$.
- **Discrepancy**: For the displayed unnormalized 4D formula (`hartmann4D` in
  [Benchmarks.lean](Papers/arxiv_2503_03625/Benchmarks.lean)), evaluating at `(0.1146, 0.5556, 0.8525, 0.8525)` gives
  `hartmann4D hartmann4ClaimedMinPt > -1.2` (approximately `-1.1552`), whereas the feasible point
  `hartmann4BetterPt = (0.1873, 0.1906, 0.5566, 0.2647)` in `[0, 1]^4` attains
  `hartmann4D hartmann4BetterPt < -3.72` (approximately `-3.7297`). The stated coordinates
  repeat the 3D Hartmann minimizer in the fourth coordinate and quote the standard 6D Hartmann
  minimum value `-3.3224`.
- **Lean verification and sharp repair** ([Counterexamples.lean](Papers/arxiv_2503_03625/Counterexamples.lean)):
  `hartmann4ClaimedMinPt_mem_domain`, `hartmann4BetterPt_mem_domain`,
  `hartmann4D_claimedMinPt_gt`, `hartmann4D_betterPt_lt`,
  `not_isOuterMinimizer_hartmann4ClaimedMinPt`, and `hartmann4D_outerMinimizer_lt` (showing any
  outer minimizer on `[0, 1]^4` has value strictly below `-3.72`).

### 2. Missing Absolute Value on $f^{*,t-1}$ in Termination Criterion `TC-2.2`

- **Source statement** (`main_arXiv.tex`, Section 4.3, equation (TC), clause TC-2.2,
  line 443): Writes the relative objective-value clause as
  $\lVert f^t - f^{*,t-1} \rVert < \varepsilon_{f,r} \cdot f^{*,t-1}$ with
  $\varepsilon_{f,r} > 0$.
- **Discrepancy**: Because $\lVert f^t - f^{*,t-1} \rVert \ge 0$, whenever $f^{*,t-1} \le 0$ (as
  on all negative-valued benchmarks in the study: Müller-Brown, Six-Hump Camelback, 4D Hartmann,
  and 2D/3D/4D GKLS), the relative branch is unconditionally `False` and `SatisfiesTC22Paper`
  reduces solely to the absolute branch $\lvert f^t - f^{*,t-1} \rvert < \varepsilon_{f,a}$—even
  when $f^t = f^{*,t-1} < 0$.
- **Lean verification and sharp repair** ([Defs.lean](Papers/arxiv_2503_03625/Defs.lean),
  [Counterexamples.lean](Papers/arxiv_2503_03625/Counterexamples.lean)): `SatisfiesTC22` replaces $f^{*,t-1}$ on the
  right-hand side with $\lvert f^{*,t-1} \rvert$. General and Müller-Brown counterexamples are
  proved in `tc22Paper_rel_branch_false_of_nonpos`, `tc22Paper_eq_abs_only_of_nonpos`,
  `tc22_repaired_strictly_weaker_of_neg`, `mullerBrown_tc22_counterexample`,
  `mullerBrown_tc22_and_termination_counterexample`, and `satisfiesTC22_of_eq_of_ne_zero`.

### 3. Reported 2D Endpoint Values for Kandasamy Schedule $\kappa_{t,K}$

- **Source statement** (`main_arXiv.tex`, Section 4.4.1, equation ($\kappa_{t,K}$), lines 536–541):
  Defines $\kappa_{t,K} = \sqrt{0.2 D \log(2t)}$ and states in the preceding prose (for the
  $D = 2$ Müller-Brown problem) that it starts at $\kappa_{1,K} = 0.3$ and increases to
  $\kappa_{30,K} = 1.6$.
- **Discrepancy**: Evaluating `kandasamyKappa 2 t = √(0.4 * log (2t))` yields
  `0.52 < kandasamyKappa 2 1 < 0.53` (approximately `0.5266`, not `0.3`) and
  `1.27 < kandasamyKappa 2 30 < 1.29` (approximately `1.2797`, not `1.6`). The reported prose
  values `0.3` and `1.6` match the rounded radicands `(kandasamyKappa 2 1)^2 ∈ (0.27, 0.28)` and
  `(kandasamyKappa 2 30)^2 ∈ (1.63, 1.64)` prior to taking the square root.
- **Lean verification** ([Counterexamples.lean](Papers/arxiv_2503_03625/Counterexamples.lean)):
  `kandasamyKappa_2D_one_bounds`, `kandasamyKappa_2D_thirty_bounds`,
  `kandasamyKappa_2D_sq_bounds`, and `kandasamyKappa_2D_ne_prose`.

### 4. Finite-Sample Existence and Expectation of $\hat{\alpha}^{cMLE}$

- **Source statement** (`main_arXiv.tex`, Appendix S6, lines 1912
  and 1917): States that under the correctly specified model at $\alpha^* = 0$, the conditional
  MLE $\hat{\alpha}^{cMLE}$ has expected value $\alpha^* = 0$ (line 1912), and that under
  misspecification $\hat{\alpha}^{cMLE}$ "still exists and is still centered at the value, say
  $\alpha^{**}$, that solves (S7)" (line 1917).
- **Discrepancy**: The score-equation argument proves that `α* = 0` (and `(0, 0)` in three-arm
  comparisons) is the unique **population** score root ($\mathbb{E}[S(\alpha^*)] = 0$, yielding
  asymptotic consistency in probability $\hat{\alpha}^{cMLE}_M \xrightarrow{P} 0$ as the number
  of datasets $M \to \infty$). In finite samples, however: (a) separated or uninformative
  realizations occur with positive probability where no finite $\alpha \in \mathbb{R}$ (or no
  unique $\alpha \in \mathbb{R}$) solves $\sum_{dat} S_{dat}(\alpha) = 0$; and (b) even under a
  correctly specified null model ($\alpha^* = 0$) with asymmetric arm sizes $(n_0 = 1, n_1 = 2)$,
  $M = 2$ datasets, and $p_{\bar{s}} = p_{\hat{s}} = 3/4$, conditioning on non-separated samples
  yields $\mathbb{E}[\hat{\alpha}^{cMLE} \mid \mathrm{NonSeparated}] = -\frac{16}{35} \log 2 < 0$.
- **Lean verification and asymptotic formalization** ([Counterexamples.lean](Papers/arxiv_2503_03625/Counterexamples.lean),
  [ConditionalLogistic.lean](Papers/arxiv_2503_03625/ConditionalLogistic.lean),
  [ThreeArmLogistic.lean](Papers/arxiv_2503_03625/ThreeArmLogistic.lean)): `exists_separated_no_finite_cMLE`,
  `exists_uninformative_all_roots`, `nonSeparated_unique_root`, and
  `condExp_exactCMLE_eq_and_neg` certify the finite-sample behavior on `Ω₂`, while
  `result1_cMLE_consistent_twoArm` and `result1_threeArm_cMLE_consistent_maingo_ils_ims` establish
  exact asymptotic convergence in probability under `ProbabilityTheory.IsApproxZEstimator`.
