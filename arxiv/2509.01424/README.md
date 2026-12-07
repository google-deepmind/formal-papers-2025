# Hierarchical Maximum Entropy via the Renormalization Group

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Hierarchical Maximum Entropy via the Renormalization Group* by Amir R.
Asadi (`arXiv:2509.01424v1`), verified under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero additional axioms or megatheorems.

## Formalization Notes

The notes below record mathematical statement discrepancies identified in the compiled LaTeX source
`Hierarchical_Maximum_Entropy.tex` of Amir R. Asadi,
*"Hierarchical Maximum Entropy via the Renormalization Group"*, `arXiv:2509.01424v1`. Each item
cites the exact source location, summarizes the mathematical issue, points to a compiling Lean 4
counterexample on genuine probability carriers satisfying the paper's standing assumptions, and
identifies the sharp amended statement proved in `namespace Papers.arxiv_2509_01424`.

---

### 1. Boundary Pareto Optima vs. Geoffrion Proper Efficiency in Linear Scalarization (Section 3, Theorem 3)

- **Source location**: `Hierarchical_Maximum_Entropy.tex`, lines 217–222 (Section 3, Theorem 3).
- **Statement in `arXiv:2509.01424v1`**: A distribution $P_X$ is a Pareto optimal solution to the
  multiobjective hierarchical maximum-entropy problem Eq. (3.1) if and only if there exist strictly
  positive weights $\sigma_i > 0$ such that $P_X$ solves the linear scalarization problem Eq. (3.3),
  citing Geoffrion (1968).
- **Note**: For concave vector maximization on a convex feasible set, maximizing a strictly
  positive linear combination $\sum_{i=1}^d \sigma_i H(X^{(i)})$ is unconditionally **sufficient**
  for Pareto optimality, whereas **necessity** characterizes *Geoffrion properly efficient*
  solutions (those with bounded marginal trade-offs) rather than all Pareto optimal boundary points
  where Shannon entropy has infinite boundary slope $-\log p \to +\infty$ as $p \to 0^+$.
- **Counterexample**: On $\mathcal{X} = \{0, 1, 2\}$ (`Fin 3`) coarsened to `Bool` via
  $T_1(0) = \mathrm{false}$, $T_1(1) = T_1(2) = \mathrm{true}$ (`finThreeHierarchy`), with loss
  $L = (0, 1, 2)$ (`finThreeLoss`) and mean constraint $\mu = 1$, the boundary distribution
  $P^\ast = (\tfrac{1}{2}, 0, \tfrac{1}{2})$ (`finThreeParetoWitness`) is Pareto optimal
  (`isParetoOptimalHier_finThreeParetoWitness`), because it uniquely maximizes the coarse entropy
  $H(T_1(X)) = \log 2$ on the feasible segment $P_t = (\tfrac{1-t}{2}, t, \tfrac{1-t}{2})$. Yet for
  every pair of strictly positive weights $(\sigma_0, \sigma_1) \in (0, \infty)^2$, the derivative
  of $\sigma_0 H(P_t) + \sigma_1 H((T_1)_\# P_t)$ diverges to $+\infty$ as $t \to 0^+$, so $P^\ast$
  maximizes no positive linear scalarization (`not_exists_pos_weights_isMaxOn_finThreeParetoWitness`)
  and fails Geoffrion proper efficiency (`not_isGeoffrionProperlyEfficientHier_finThreeParetoWitness`).
- **Amended statements**: `paretoOptimalHier_of_isMaxOn_hierEntropyReal` (unconditional
  sufficiency) and `isGeoffrionProperlyEfficientHier_iff_exists_pos_weights_isMaxOn` (exact
  equivalence with Geoffrion proper efficiency).

---

### 2. Escort Normalization Exponent $(1 + \theta) \log \tilde{Z}$ in Lemma 4 (Section 4)

- **Source location**: `Hierarchical_Maximum_Entropy.tex`, lines 275–290 (Section 4, Lemma 4).
- **Statement in `arXiv:2509.01424v1`**: For $(\tilde{Q}_X, \tilde{Z}) = \mathcal{R}(Q_X; \frac{\theta}{1+\theta})$ with $\theta \ge 0$,
  $$H(X) - \theta D(P_X \Vert Q_X) = \log \tilde{Z} - (1 + \theta) D(P_X \Vert \tilde{Q}_X).$$
- **Note**: In the proof step between lines 287 and 288, factoring $\tilde{q}_X(x) = q_X(x)^{\theta/(1+\theta)} / \tilde{Z}$ inside the integral multiplied by $-(1 + \theta)$ multiplies $\log \tilde{Z}$ by $(1 + \theta)$, giving $(1 + \theta) \log \tilde{Z}$ rather than $\log \tilde{Z}$.
- **Counterexample**: For $P_X = Q_X = \mathrm{Unif}(\mathrm{Bool})$ with counting reference measure
  and $\theta = 1$, $H(P_X) - D(P_X \Vert Q_X) = \log 2$, whereas $\tilde{Q}_X = P_X$ and
  $\tilde{Z} = \sqrt{2}$, so $\log \tilde{Z} - 2 D(P_X \Vert \tilde{Q}_X) = \tfrac{1}{2} \log 2 \neq \log 2$
  (`exists_bool_shannon_entropy_kl_sum_paper_false`).
- **Formalized statement**: `shannon_entropy_kl_sum_real` proves
  $$H(P_X) - \theta D(P_X \Vert Q_X) = (1 + \theta) \log \tilde{Z} - (1 + \theta) D(P_X \Vert \tilde{Q}_X).$$

---

### 3. Accumulated Weights $\bar{\sigma}_i$ on Log-Partition Terms in Theorem 7, Corollary 8, and Theorem 9 (Section 4)

- **Source location**: `Hierarchical_Maximum_Entropy.tex`, Section 4: Eq. (4.2) (lines 256–258); Theorem 7 and Corollary 8 (lines 335–382); and Theorem 9.
- **Statement in `arXiv:2509.01424v1`**: With $\log Z(\lambda) = \sum_{i=1}^d \log Z_i$ (Eq. (4.2)), Theorem 7 states
  $$H_{(\sigma, \mathbf{T})}(X) - \lambda \mathbb{E}[L(X)] = \log Z(\lambda) - D_{(\sigma, \mathbf{T})}\bigl(P_X \big\Vert \tilde{P}_X^{[\lambda]}\bigr).$$
- **Note**: At $k = 1$ (lines 349–350), multiplying Lemma 2 applied to $\frac{\lambda}{\sigma_1} L$ by $\sigma_1$ yields $\sigma_1 \log Z_1 = \bar{\sigma}_1 \log Z_1$, and at each inductive step (lines 362–365), multiplying the amended Lemma 4 with $\theta = \bar{\sigma}_k / \sigma_{k+1}$ by $\sigma_{k+1}$ yields $\sigma_{k+1}(1 + \bar{\sigma}_k / \sigma_{k+1}) \log Z_{k+1} = \bar{\sigma}_{k+1} \log Z_{k+1}$. Thus the log-partition sum is weighted by the accumulated coefficients $\bar{\sigma}_i = \sum_{m=1}^i \sigma_m$: $\sum_{i=1}^d \bar{\sigma}_i \log Z_i$, and the corresponding optimal value (Corollary 8) and stationarity condition (Theorem 9) use this weighted sum.
- **Counterexample**: At $d = 1$ on $\mathrm{Bool}$ with $\sigma_1 = 2$, $L = 0$, $\lambda = 0$,
  and uniform $P_X$, the left-hand side is $2 \log 2$ while the unweighted right-hand side is
  $\log 2$ (`exists_bool_max_hier_entropy_paper_false`).
- **Amended statements**: `max_hierarchical_shannon_entropy`, `hierEntropyReal_sub_expect_le`,
  `hierEntropyReal_sub_expect_eq_iff`, `isMaxOn_hierEntropyReal_sub_expect`, and
  `optimal_lambda_deriv_cond`.

---

### 4. Cancellation of $\bar{\sigma}_{i+1}$ in the Optimal Quadratic Modular Multiplier (Section 5.1, Corollary 12)

- **Source location**: `Hierarchical_Maximum_Entropy.tex`, lines 511–544 (Section 5.1, Corollary 12).
- **Statement in `arXiv:2509.01424v1`**: For $L(X) = X^\top Q X$ on $\mathbb{R}^{kd}$ with $Q = \mathcal{T}_d[A, B] \succ 0$ and mean constraint $\mathbb{E}[L(X)] = \mu > 0$,
  $$\lambda^\ast = \frac{1}{\mu} \sum_{i=0}^{d-1} \frac{k(d - i)\sigma_{i+1}}{2 \bar{\sigma}_{i+1}}.$$
- **Note**: The proof correctly computes $\frac{\mathrm{d}}{\mathrm{d}\lambda} \log Z_1 = -\frac{kd}{2\lambda}$ and $\frac{\mathrm{d}}{\mathrm{d}\lambda} \log Z_{i+1} = -\frac{k(d-i)\sigma_{i+1}}{2 \bar{\sigma}_{i+1} \lambda}$, and then sums $\frac{\mathrm{d}}{\mathrm{d}\lambda} \log Z_{i+1}$ without the accumulated weights $\bar{\sigma}_{i+1}$ from Item 3. Weighting each term by $\bar{\sigma}_{i+1}$ cancels $\bar{\sigma}_{i+1}$ in the denominator, giving $\frac{\mathrm{d}}{\mathrm{d}\lambda} \sum_{i=1}^d \bar{\sigma}_i \log Z_i = -\frac{k}{2\lambda} \sum_{i=0}^{d-1} (d - i)\sigma_{i+1}$ and hence $\lambda^\ast = \frac{k}{2\mu} \sum_{i=0}^{d-1} (d - i)\sigma_{i+1}$.
- **Counterexample**: For $d = 1$, $k = 1$, $A = 1$, $B = 0$, $\sigma_1 = 2$, and $\mu = 1$, the
  unweighted formula gives $\lambda_{\mathrm{paper}} = \tfrac{1}{2}$ (at which the expected loss is
  $2 \neq 1$), whereas $\lambda^\ast = 1$ achieves expected loss $1$
  (`exists_quadratic_modular_cor12_paper_false`).
- **Amended statements**: `quadratic_modular_log_partition_deriv`,
  `quadratic_modular_backward_expect`, and `quadratic_modular_optimal_lambda`.

---

### 5. Exponent Sign and Concentration-Shift Scaling in Logarithmic Dirichlet Flow (Section 5.2, Theorem 13)

- **Source location**: `Hierarchical_Maximum_Entropy.tex`, lines 575–614 (Section 5.2, Theorem 13).
- **Statement in `arXiv:2509.01424v1`**: For $L(x) = -\boldsymbol{\alpha}^\top \log x$ on the simplex with $\alpha_j \ge 0$, the forward distributions satisfy $p^{(i)}_{X^{(i)}} \propto \exp(-\boldsymbol{\alpha}_{(i)}^\top \log x^{(i)})$ with $\boldsymbol{\alpha}_{(1)} = \frac{\lambda}{\sigma_1} \boldsymbol{\alpha}$ and
  $$\boldsymbol{\alpha}_{(i)} = \frac{\bar{\sigma}_{i-1}}{\bar{\sigma}_i} T_{i-1}\bigl(\boldsymbol{\alpha}_{(i-1)} + \mathbf{1}_{(i-1)}\bigr) - \mathbf{1}_{(i)}.$$
- **Note**: Two coupled algebraic discrepancies occur:
  1. Because $L(x) = -\boldsymbol{\alpha}^\top \log x$, the Boltzmann factor $\exp(-\frac{\lambda}{\sigma_1} L(x)) = \exp(+\boldsymbol{\alpha}_{(1)}^\top \log x) = \prod_j x_j^{\alpha_{(1),j}}$ has a **positive** sign in the exponent (as written in lines 595–596 of the proof), corresponding to $\mathrm{Dir}(\boldsymbol{\alpha}_{(i)} + \mathbf{1}_{(i)})$.
  2. Raising a Dirichlet density $p(y) \propto \prod_m y_m^{\beta_m - 1}$ to the escort power $r = \bar{\sigma}_{i-1} / \bar{\sigma}_i$ multiplies the density exponents $(\beta_m - 1)$ — rather than the concentration parameters $\beta_m$ — by $r$, yielding concentration parameters $r(\beta_m - 1) + 1$, i.e., $\boldsymbol{\alpha}_{(i)} = \frac{\bar{\sigma}_{i-1}}{\bar{\sigma}_i} \bigl(T_{i-1}(\boldsymbol{\alpha}_{(i-1)} + \mathbf{1}_{(i-1)}) - \mathbf{1}_{(i)}\bigr)$.
- **Counterexamples**:
  - `exists_dirichlet_thm13_sign_false` ($d = 1$, $\boldsymbol{\alpha} = (\tfrac{1}{2}, \tfrac{1}{2})$, $\sigma_1 = 1$, $\lambda = 1$): the true initial distribution is $\mathrm{Dir}(\tfrac{3}{2}, \tfrac{3}{2})$, whereas tilting by $-\boldsymbol{\alpha}_{(1)}^\top \log x$ gives $\mathrm{Dir}(\tfrac{1}{2}, \tfrac{1}{2})$.
  - `exists_dirichlet_thm13_statement_false` and `exists_dirichlet_thm13_proof_false` ($d = 2$, $\boldsymbol{\alpha} = 0$, $\sigma = (1, 1)$, $\lambda = 1$): pushing the uniform distribution $\mathrm{Dir}(1, 1, 1, 1)$ forward by pairwise sums gives $\mathrm{Dir}(2, 2)$, whose $\tfrac{1}{2}$-escort renormalization has density proportional to $(y_1 y_2)^{1/2}$, i.e., $\mathrm{Dir}(\tfrac{3}{2}, \tfrac{3}{2})$, whereas scaling the concentration parameters directly gives $\mathrm{Dir}(1, 1)$.
- **Amended statements**: `dirichletAlphaSeq` and `logarithmic_dirichlet_parameter_flow`.

---

### 6. Accumulated Weights and Stationarity Sign in Hierarchical Minimum Relative Entropy (Section 6, Theorem 17, Corollary 18, and Theorem 19)

- **Source location**: `Hierarchical_Maximum_Entropy.tex`, lines 757–778 (Section 6, Theorem 17, Corollary 18, and Theorem 19).
- **Statement in `arXiv:2509.01424v1`**:
  - Theorem 17: $D_{(\sigma, \mathbf{T})}(P_X \Vert Q_X) + \lambda \mathbb{E}[L(X)] = D_{(\sigma, \mathbf{T})}\bigl(P_X \big\Vert \tilde{P}_X^{[\lambda]}\bigr) - \log Z(\lambda)$ with unweighted $\log Z(\lambda) = \sum_{i=1}^d \log Z_i$ (and corresponding unweighted minimum value $-\log Z(\lambda)$ in Corollary 18).
  - Theorem 19: $\frac{\mathrm{d}}{\mathrm{d}\lambda} \log Z(\lambda)\big|_{\lambda = \lambda^\ast} = \mu$.
- **Note**:
  1. Exactly as in Section 4, multiplying Lemma 16 at level $1$ by $\sigma_1 = \bar{\sigma}_1$ and multiplying Lemma 15 at step $k$ (with $\theta = \frac{\bar{\sigma}_k}{\bar{\sigma}_{k+1}}$) by $\bar{\sigma}_{k+1}$ weights each $\log Z_i$ by $\bar{\sigma}_i$, yielding $-\sum_{i=1}^d \bar{\sigma}_i \log Z_i$.
  2. Evaluating the amended identity at $P_X = \tilde{P}_X^{[\lambda^\ast]}$ shows that $g(\lambda) := D_{(\sigma, \mathbf{T})}(\tilde{P}_X^{[\lambda^\ast]} \Vert Q_X) + \lambda \mu + \sum_{i=1}^d \bar{\sigma}_i \log Z_i(\lambda) \ge 0$ attains its minimum $0$ at $\lambda = \lambda^\ast$, so $\frac{\mathrm{d}}{\mathrm{d}\lambda} \sum_{i=1}^d \bar{\sigma}_i \log Z_i(\lambda)\big|_{\lambda = \lambda^\ast} = -\mu$ (consistent with $Z_1(\lambda) = \int e^{-(\lambda/\sigma_1)L}\,\mathrm{d}Q_X$, whose log-derivative at $d = 1$, $\sigma_1 = 1$ is $-\mathbb{E}_{\tilde{P}_X^{[\lambda]}}[L] = -\mu$).
- **Counterexamples**:
  - `exists_bool_rel_entropy_rg_paper_false` ($d = 1$ on $\mathrm{Bool}$, uniform $Q_X = P_X$, $\sigma_1 = 2$, $L = 1$, $\lambda = 1$): the left-hand side is $1$, whereas the unweighted right-hand side is $\tfrac{1}{2}$.
  - `exists_bool_rel_entropy_lambda_paper_false` ($d = 1$ on $\mathrm{Bool}$, uniform $Q_X$, $\sigma_1 = 1$, $L(\mathrm{true}) = 1$, $L(\mathrm{false}) = -1$, $\lambda^\ast = 1$): $Z_1(\lambda) = \cosh \lambda$, so $\frac{\mathrm{d}}{\mathrm{d}\lambda} \log Z_1(\lambda)\big|_{\lambda=1} = \tanh 1 > 0$, whereas $\mu = \mathbb{E}_{\tilde{P}_X^{[1]}}[L] = -\tanh 1 < 0$.
- **Amended statements**: `hierarchical_relative_entropy_rg`, `hierKLDivReal_add_expect_ge`,
  `hierKLDivReal_add_expect_eq_iff`, `isMinOn_hierKLDivReal_add_expect`,
  `relEntropy_optimal_lambda_deriv_cond`, and `relEntropy_optimal_lambda_deriv_eq`.

## Source & Attribution

- **Title**: *Hierarchical Maximum Entropy via the Renormalization Group*
- **Author(s)**: Amir R. Asadi
- **Copyright**: Copyright © 2025 Amir R. Asadi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.01424 (`arXiv:2509.01424v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, lemma, theorem, corollary, algorithm recursion, and formalizable
remark in `Hierarchical_Maximum_Entropy.tex` (`arXiv:2509.01424v1`)
is formalized inside `namespace Papers.arxiv_2509_01424` under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`). Several algebraic, sign, and convexity-boundary
discrepancies in the preprint's formulas are documented in `## Formalization Notes` alongside
compiling counterexamples and sharp amended theorems.

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`Preliminaries.lean`](Papers/arxiv_2509_01424/Preliminaries.lean) | Section 2 (Definitions 1–3, Lemmas 1–2), Section 3 (Definition 5), & Section 4 (Lemma 5, Definition 7, Corollary 6) | `HasFiniteEntropy`, `entropyReal`, `klDivReal`, `condKLDivMap`, `chain_rule_klDiv`, `chain_rule_klDivMap`, `chain_rule_entropy_prod`, `chain_rule_entropy_count`, `gibbs_variational_real`, `HierarchicalSystem`, `accumWeight`, `hierEntropyReal`, `hierKLDivReal`, `hierKLDiv_eq_sum_condKLDivMap` |
| [`ParetoScalarization.lean`](Papers/arxiv_2509_01424/ParetoScalarization.lean) | Section 2 (Definition 4), Section 3 (Theorem 3), & Section 4 (Corollary 8, Theorem 9) | `meanConstraintSet`, `IsParetoOptimalHier`, `paretoFrontHier`, `IsGeoffrionProperlyEfficientHier`, `paretoOptimalHier_of_isMaxOn_hierEntropyReal`, `isGeoffrionProperlyEfficientHier_iff_exists_pos_weights_isMaxOn`, `isParetoOptimalHier_backwardDisintegratedLaw`, `not_exists_pos_weights_isMaxOn_finThreeParetoWitness` |
| [`RenormalizationGroup.lean`](Papers/arxiv_2509_01424/RenormalizationGroup.lean) | Section 4 (Definition 6, Algorithm 1, Lemma 4, Corollary 6, Theorem 7, Corollary 8, Theorem 9, Remark 1) | `renormalizeZ`, `renormalizeMeasure`, `shannon_entropy_kl_sum_real`, `forwardDist`, `forwardZ`, `backwardDisintegratedLaw`, `hierEntropyReal_eq_sum_condEntropyCountReal`, `hierEntropyReal_eq_sum_condEntropyProdReal`, `max_hierarchical_shannon_entropy`, `hierEntropyReal_sub_expect_eq_iff`, `isMaxOn_hierEntropyReal_sub_expect`, `optimal_lambda_envelope_deriv`, `optimal_lambda_deriv_cond` |
| [`QuadraticModular.lean`](Papers/arxiv_2509_01424/QuadraticModular.lean) | Section 5.1 (Definition 8, Lemma 10, Remark 2, Theorem 11, Remarks 3–4) | `modularMatrix`, `modularMatrix_schurComplement_eq`, `modularMatrix_schurComplement_posDef`, `modular_gaussian_marginal`, `exists_asymmetric_modularMatrix_inv_not_modular`, `quadraticModularHierarchy`, `schurBlocks`, `quadratic_modular_parameter_flow`, `quadratic_add_linear_eq_shifted` |
| [`QuadraticMultiplier.lean`](Papers/arxiv_2509_01424/QuadraticMultiplier.lean) | Section 5.1 (Backward disintegration & Corollary 12) | `exists_cov_backwardDisintegratedLaw_eq_multivariateGaussian`, `hasFiniteHierEntropy_backwardDisintegratedLaw_quadratic_modular`, `quadratic_modular_log_partition_deriv`, `quadratic_modular_backward_expect`, `quadratic_modular_optimal_lambda`, `isParetoOptimalHier_quadratic_modular` |
| [`LogarithmicDirichlet.lean`](Papers/arxiv_2509_01424/LogarithmicDirichlet.lean) | Section 5.2 (Theorem 13) | `simplexLebesgue`, `dyadicAggMap`, `map_dyadicAggMap_dirichletMeasure`, `dirichletHierarchy`, `dirichletAlphaSeq`, `logarithmic_dirichlet_valid_schedule`, `logarithmic_dirichlet_parameter_flow` |
| [`IsingDecimation.lean`](Papers/arxiv_2509_01424/IsingDecimation.lean) | Section 5.3 (Theorem 14 & conditional Bernoulli factorization) | `isingCyclicSum`, `isingCyclicGibbs`, `maris_kadanoff_identity`, `map_evenSpins_isingCyclicGibbs`, `isingHierarchy`, `isingCouplingSeq`, `ising_decimation_parameter_flow`, `isingOddCondKernel`, `condDistrib_oddSpins_isingCyclicGibbs`, `backwardStep_isingHierarchy_eq` |
| [`GeneralizedRenorm.lean`](Papers/arxiv_2509_01424/GeneralizedRenorm.lean) | Section 6 (Definition 9, Lemmas 15–16) | `generalizedRenormZ`, `generalizedRenorm`, `generalizedRenormZ_count`, `generalizedRenorm_count_singleton`, `tilted_renyi_kl_mixture_real`, `gibbs_relative_entropy_real` |
| [`RelativeEntropyRG.lean`](Papers/arxiv_2509_01424/RelativeEntropyRG.lean) | Section 6 (Algorithm 2, Theorem 17, Corollary 18, Theorem 19) | `relEntropyRGDist`, `relEntropyRGZ`, `relEntropyRGDisintegratedLaw`, `IsParetoOptimalRelEntropy`, `paretoOptimalRelEntropy_of_isMinOn_hierKLDivReal`, `hierarchical_relative_entropy_rg`, `hierKLDivReal_add_expect_eq_iff`, `isMinOn_hierKLDivReal_add_expect`, `relEntropy_optimal_lambda_deriv_cond` |

## Upstream Carrier Foundations

The formalization builds directly on canonical shared carriers across `Mathlib`, `TauCeti`, and
`PaperLib`:

- **Entropy, Kullback–Leibler divergence, and Hellinger integrals**:
  `InformationTheory.klDiv` (`Mathlib.InformationTheory.KullbackLeibler.Basic`),
  `TauCeti.klDiv_eq_klDiv_fst_add_lintegral_condKernel`
  (`TauCeti.InformationTheory.KullbackLeibler.ChainRule`),
  `InformationTheory.relDiffEntropy` and `InformationTheory.densityDiffEntropy`
  (`PaperLib.InformationTheory.Entropy.Differential`),
  `InformationTheory.shannonEntropyReal` (`PaperLib.InformationTheory.Entropy.Shannon`),
  `InformationTheory.hellingerIntegral` (`PaperLib.InformationTheory.Renyi.Hellinger`), and
  `MeasureTheory.Measure.tilted` (`Mathlib.MeasureTheory.Measure.Tilted`).
- **Multiobjective efficiency**: `Multiobjective.IsEfficient`,
  `Multiobjective.IsGeoffrionProperlyEfficient`, and `Multiobjective.weightedObj`
  (`PaperLib.Optimization.Multiobjective.ProperEfficiency`).
- **Multivariate Gaussian, Dirichlet, and Ising distributions**:
  `ProbabilityTheory.multivariateGaussian` and `TauCeti.Probability.multivariateGaussianPDFReal`
  (`TauCeti.Probability.Distributions.Gaussian.{Affine,Conditional.Basic,Density,QuadraticForm}`),
  `InformationTheory.multivariateDiffEntropy_multivariateGaussian`
  (`PaperLib.InformationTheory.Entropy.MultivariateGaussian`),
  `TauCeti.Probability.dirichletMeasure`
  (`TauCeti.Probability.Distributions.Dirichlet.{Basic,Density,Aggregation,Moments}`),
  `ProbabilityTheory.isingSpin` (`PaperLib.Probability.StatisticalMechanics.IsingModel`), and
  `ProbabilityTheory.bernoulliMeasure` (`Mathlib.Probability.Distributions.Bernoulli`).
