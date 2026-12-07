# Probabilistic Neuro-Symbolic Reasoning for Sparse Historical Data (`arxiv-2512.01723`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, propositions, theorems, and corollaries in
Saba Kublashvili's preprint `arXiv:2512.01723v1`.

## Formalization Notes

This file records mathematically verified discrepancies identified in the compiled LaTeX source
`HistoricalML_ArXiv_FINAL.tex` (`arXiv:2512.01723v1`).

### 1. Proposition 3.2 — Strict Inequality `n > d` vs. Sharp Condition `n ≥ d`

- **Location**: `HistoricalML_ArXiv_FINAL.tex:199-205` (`arXiv:2512.01723v1`), Proposition 3.2
  (*Fundamental Limitation*).
- **Compiled statement**: Asserts that with $n$ entities and $d$ features, standard least-squares
  regression requires $n > d$ for identifiability, noting that the normal equations
  $(\mathbf{X}^T \mathbf{X})^{-1} \mathbf{X}^T \mathbf{y}$ require $\mathbf{X}^T \mathbf{X}$ to
  be invertible, which fails when $\mathrm{rank}(\mathbf{X}) < d$.
- **Note**: The strict inequality $n > d$ is stronger than necessary for invertibility of
  $\mathbf{X}^T \mathbf{X}$ and identifiability of the least-squares parameter vector. When
  $n = d \ge 1$, the identity design matrix $\mathbf{X} = I_d \in \mathbb{R}^{d \times d}$ has
  full column rank $d$, invertible Gram matrix $\mathbf{X}^T \mathbf{X} = I_d$, and a unique
  least-squares solution $\mathbf{w} = \mathbf{y}$ for every $\mathbf{y} \in \mathbb{R}^d$.
- **Counterexample (standard Lean axioms)**:
  `Papers.arxiv_2512_01723.prop_3_2_counterexample_eq_dim` in
  `Papers/arxiv-2512.01723/BayesianLinear.lean` proves that for every $d \ge 1$, taking $n = d$
  and $\mathbf{X} = I_d$ yields an invertible Gram matrix $\mathbf{X}^T \mathbf{X}$ and a unique
  exact solution and Euclidean least-squares minimizer `olsNormalSolution X y` for every
  $\mathbf{y}$.
- **Formalization**: Invertibility of $\mathbf{X}^T \mathbf{X}$ holds if and only if
  $\mathrm{rank}(\mathbf{X}) = d$, which requires $n \ge d$
  (`Papers.arxiv_2512_01723.gramMatrix_isUnit_iff_rank_eq`,
  `Papers.arxiv_2512_01723.dim_le_of_isUnit_gramMatrix`). Whenever $n < d$ (the sparse-data
  regime emphasized by the paper, e.g. $n = 7, d = 8$), $\mathrm{rank}(\mathbf{X}) < d$,
  $\det(\mathbf{X}^T \mathbf{X}) = 0$, $\mathbf{X}^T \mathbf{X}$ is not invertible, and
  least-squares minimizers are non-unique (`Papers.arxiv_2512_01723.ols_nonidentifiable_of_lt`,
  `Papers.arxiv_2512_01723.ols_minimizer_not_unique_of_lt`). All downstream Bayesian results
  (Theorems 3.4 and 7.1) hold unconditionally for all $n, d$ including $n < d$.

## Source & Attribution

- **Title**: *Probabilistic Neuro-Symbolic Reasoning for Sparse Historical Data: A Framework Integrating Bayesian Inference, Causal Models, and Game-Theoretic Allocation*
- **Author(s)**: Saba Kublashvili
- **Copyright**: Copyright © 2025 Saba Kublashvili (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.01723 (`arXiv:2512.01723v1`); arXiv cs.AI (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled mathematical definition, proposition, theorem, and corollary in
`HistoricalML_ArXiv_FINAL.tex` (`arXiv:2512.01723v1`) is formalized
in `namespace Papers.arxiv_2512_01723` solely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external megatheorems.

- **Boundary repair (Proposition 3.2)**: The paper's literal requirement $n > d$ for least-squares
  identifiability fails at the boundary $n = d$ (witnessed by $\mathbf{X} = I_d$). Both the
  counterexample at $n = d$ (`prop_3_2_counterexample_eq_dim`) and the sharp characterization
  ($\mathbf{X}^T \mathbf{X}$ is invertible iff $\mathrm{rank}(\mathbf{X}) = d$, requiring
  $n \ge d$ and failing for all $n < d$) are proved and documented in `## Formalization Notes`.
- **Empirical case studies and software sections**: Sections 5–6, 8, and Appendix A–B present
  empirical historical datasets, Random Forest / PyTorch simulation outputs, ablation tables, and
  qualitative discussion; these simulation tables carry no mathematical theorem statements beyond
  the Colonial Power SCM example (`L243–256`, Table 2 `L416–418`) and the $n = 7$ exact Shapley
  evaluation count (`Corollary 7.3`, `L648–650`), both of which are formalized explicitly.

## Module Map

- `Papers/arxiv-2512.01723.lean`: Umbrella module re-exporting all paper modules.
- `Papers/arxiv-2512.01723/BayesianLinear.lean`:
  - **Proposition 3.2**: `gramMatrix_det_eq_zero_of_rank_lt`, `ols_nonidentifiable_of_lt`,
    `ols_minimizer_not_unique_of_lt`, `gramMatrix_isUnit_iff_rank_eq`,
    `dim_le_of_isUnit_gramMatrix`, and the $n = d$ boundary counterexample
    `prop_3_2_counterexample_eq_dim`.
  - **Definition 3.3 & Theorem 7.1**: `posteriorPrecision`, `posteriorCov`, `posteriorMean`,
    `bayesianPosteriorMeasure`, `gaussian_likelihood_mul_prior_eq`,
    `integral_gaussian_likelihood_mul_prior`, and `bayesian_identifiability` on canonical
    `ProbabilityTheory.multivariateGaussian` and `TauCeti.Probability.multivariateGaussianPDFReal`.
  - **Theorem 3.4**: `norm_posteriorMean_sub_le`, `posterior_concentration_informative_priors`,
    and the sparse-regime ($n = 7 < d = 8$) witness `posterior_concentration_sparse_witness`.
  - **Section 4.6 (ELBO)**: `bayesPosterior`, `elboLoss`, `log_evidence_eq_neg_elboLoss_add_klDiv`,
    `neg_elboLoss_le_log_evidence`, and `neg_elboLoss_eq_log_evidence_iff` via
    `InformationTheory.klDiv`.
- `Papers/arxiv-2512.01723/StructuralCausalModel.lean`:
  - **Definition 3.5 & Pearl's 3-Step Counterfactual Procedure**: `AdditiveNoiseSCM` on canonical
    `Digraph` / `Digraph.IsAcyclic`, unique endogenous solutions (`existsUnique_solution`),
    abduction (`existsUnique_abduct`), intervention (`intervene`), general counterfactual
    identifiability (`counterfactual_identifiable`), and non-descendant invariance
    (`counterfactual_eq_of_not_mem_descendantSet`).
  - **Colonial Power Example & Theorem 3.6**: `ColonialVar`, `colonialPowerGraph`,
    `isAcyclic_colonialPowerGraph`, `colonialPowerSCM`, `colonialPower_counterfactual_powerIndex`,
    `colonialPower_counterfactual_identifiability`, and
    `germany_counterfactual_britain_navalTonnage`.
- `Papers/arxiv-2512.01723/ShapleyAllocation.lean`:
  - **Definitions 3.7–3.8 & §4.5**: `historicalAllocationGame` on canonical
    `GameTheory.CooperativeGame`, `shapleyValue_historicalAllocationGame`, `allocationShare`, and
    `sum_allocationShare_eq_hundred`.
  - **Theorem 3.9**: `SatisfiesShapleyAxioms`, `satisfiesShapleyAxioms_shapleyValue`,
    `eq_shapleyValue_of_satisfiesShapleyAxioms`, and `shapley_uniqueness` proved from efficiency,
    symmetry, null player, and strict additivity alone (via Harsanyi-dividend decomposition).
  - **Corollary 3.10 & Appendix B.2**: `fairness_guarantee_shapley`,
    `no_singleton_regression_satisfies_efficiency_and_nullPlayer`, and
    `individual_feature_regression_constant_of_efficiency`.
  - **Theorem 7.2 & Corollary 7.3**: `shapleyMarginalEvalCount`, `shapleyCharFuncEvalCount`,
    exact formulas (`n * 2 ^ (n - 1)` and `n * 2 ^ n`), asymptotic `IsBigO` / `IsTheta` bounds,
    and `shapley_eval_count_seven` (`448` marginal evaluations and `896` characteristic-function
    evaluations for $n = 7$).
- `Papers/arxiv-2512.01723/MonteCarloAndAttention.lean`:
  - **Theorem 4.1**: `monteCarloEstimator`, `integral_monteCarloEstimator`,
    `variance_monteCarloEstimator`, `monteCarlo_chebyshev_bound`,
    `monteCarlo_chebyshev_bound_real`, and the numerical bound `monteCarlo_chebyshev_numerical`
    ($N = 1000, \sigma = 0.1, \epsilon = 0.01 \implies \le 0.1$).
  - **Theorem 7.4**: `monteCarlo_clt` (Lindeberg–Lévy CLT for all $\sigma \ge 0$ via
    `ProbabilityTheory.tendstoInDistribution_sum_mul_of_identDistrib`) and the non-vacuity witness
    `exists_iid_monteCarlo_witness` on `Measure.infinitePi`.
  - **Section 4.4 (Attention)**: `attentionWeights_fullMask_eq_rowSoftmax`,
    `scaledDotProductAttention_fullMask_eq_rowSoftmax_mul`, and
    `scaledDotProductAttention_fullMask_const_value` on canonical
    `NeuralNetwork.scaledDotProductAttention`, `NeuralNetwork.fullMask`, and `Matrix.rowSoftmax`.
