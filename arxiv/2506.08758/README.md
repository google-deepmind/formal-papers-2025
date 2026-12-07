# On the Batch Size Selection in Stochastic Gradient Methods Using No-Replacement Sampling (`arXiv:2506.08758v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the mathematical framework and results of Boresta, De Santis, and Lucidi on variance-controlled batch size selection for stochastic gradient descent (SGD) using sampling without replacement.

## Formalization Notes

1. **Proposition 2.1, Equation `(6)` (`main.tex`, lines 219–228, `arXiv:2506.08758v1`)**:
   - **Note**: In Section 2.1, the text specifies that the number of different batches with replacement is $N_B^c = \binom{N + N_S - 1}{N_S}$ (combinations with repetitions) and that the sampling distribution over this set of batches is uniform with probability $1/N_B^c$ per batch, writing in Proposition 2.1, Equation `(6)`:
     $$\mathrm{Var}_k[\nabla_{S_k^{(c)}} F(x)] = \sum_{j=1}^{N_B^c} \frac{1}{N_B^c} \|\nabla_{S_{k,j}^{(c)}} F(x^{(k)}) - \nabla F(x^{(k)})\|^2 = \frac{\mathrm{Var}[\nabla f_\imath(x^{(k)})]}{N_S}.$$
     While the expectation identity in Equation `(5)` holds under both the uniform distribution over the $N_B^c = \binom{N + N_S - 1}{N_S}$ unordered multisets and the uniform distribution over the $N^{N_S}$ ordered tuples $(i_1, \dots, i_{N_S}) \in \{1, \dots, N\}^{N_S}$ (independent draws with replacement), the uniform average over the $N_B^c = \binom{N + N_S - 1}{N_S}$ combinations with repetition does not equal $\frac{\mathrm{Var}[\nabla f_\imath(x^{(k)})]}{N_S}$ whenever $N \ge 2$, $N_S \ge 2$, and $\mathrm{Var}[\nabla f_\imath(x^{(k)})] > 0$. Instead, under the uniform measure on $\binom{N + N_S - 1}{N_S}$ combinations with repetition, distinct elements have positive covariance $\frac{\mathrm{Var}[\nabla f_\imath(x^{(k)})]}{N + 1}$, yielding the exact variance
     $$\sum_{j=1}^{N_B^c} \frac{1}{N_B^c} \|\nabla_{S_{k,j}^{(c)}} F(x^{(k)}) - \nabla F(x^{(k)})\|^2 = \frac{\mathrm{Var}[\nabla f_\imath(x^{(k)})]}{N_S} \cdot \frac{N + N_S}{N + 1}.$$
     (Moreover, under uniform multiset sampling, the batch variance never drops below $\frac{\mathrm{Var}[\nabla f_\imath(x^{(k)})]}{N + 1}$ as $N_S \to \infty$, so no finite batch size satisfies `(3)` once $(N + 1)\varepsilon_k \le \mathrm{Var}[\nabla f_\imath(x^{(k)})]$.)
   - **Lean Counterexample (`Papers.arxiv_2506_08758.prop1_multiset_counterexample`)**: On $\mathbb{R}^1$ (`EuclideanSpace ℝ (Fin 1)`) with $N = 2$ smooth linear components $f_1(x) = 0$ and $f_2(x) = 2x$ at $x = 0$ and batch size $N_S = 2$ (satisfying all standing assumptions $N \ge 2$, $1 \le N_S \le N$, and $N_B^c = \binom{2+2-1}{2} = 3$), we have $\mathrm{Var}[\nabla f_\imath(0)] = 1$, so $\frac{\mathrm{Var}[\nabla f_\imath(0)]}{N_S} = \frac{1}{2}$, whereas the uniform average over the $3$ multisets $\{1,1\}$, $\{1,2\}$, $\{2,2\}$ is $\frac{1}{3}(1 + 0 + 1) = \frac{2}{3} \ne \frac{1}{2}$. The general strict gap for all $N \ge 2$, $N_S \ge 2$, and $\mathrm{Var}[\nabla f_\imath(x)] > 0$ is proved in `Papers.arxiv_2506_08758.prop1_multiset_variance_gt_claimed`.
   - **Amended Statements**:
     - Under sequential independent draws with replacement (uniform measure on the $N^{N_S}$ ordered tuples $\{1, \dots, N\}^{N_S}$, matching the verbal sampling procedure in Section 2.1), the stated formula $\frac{\mathrm{Var}[\nabla f_\imath(x^{(k)})]}{N_S}$ holds (`Papers.arxiv_2506_08758.prop1_variance_tuple`, `Papers.arxiv_2506_08758.prop1_integral_variance_tuple`).
     - Under the uniform distribution over the $N_B^c = \binom{N + N_S - 1}{N_S}$ combinations with repetition, the exact variance is $\frac{\mathrm{Var}[\nabla f_\imath(x^{(k)})]}{N_S} \cdot \frac{N + N_S}{N + 1}$ (`Papers.arxiv_2506_08758.prop1_variance_multiset`, `Papers.arxiv_2506_08758.prop1_integral_variance_multiset`).

## Source & Attribution

- **Title**: *On the Batch Size Selection in Stochastic Gradient Methods Using No-Replacement Sampling*
- **Author(s)**: Marco Boresta, Alberto De Santis, Stefano Lucidi
- **Copyright**: Copyright © 2025 Marco Boresta, Alberto De Santis, Stefano Lucidi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.08758 (`arXiv:2506.08758v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, propositions, variance derivations, batch-size selection rules, smoothness/concavity comparisons, and numerical regime claims in the compiled preprint `main.tex` (`arXiv:2506.08758v1`, Sections 1–2; Section 3 is Conclusions, and the un-`\input`ed draft file `appendix.tex` is outside the compiled paper and is excluded). All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

In Section 2.1, the preprint describes sampling with replacement sequentially via independent draws while writing the sampling space as the uniform distribution over the $N_B^c = \binom{N + N_S - 1}{N_S}$ unordered combinations with repetition. Both models are formalized explicitly:
- Sequential independent with-replacement draws over $(S^k)^c \in \{1,\dots,N\}^{N_S}$ satisfy the stated variance $\frac{1}{N_S}\mathrm{Var}[\nabla f_\imath(x^{(k)})]$.
- Uniform unordered combinations with repetition over $\mathrm{Sym}^{N_S}(\{1,\dots,N\})$ remain unbiased but have exact variance $\frac{N + N_S}{(N + 1)N_S}\mathrm{Var}[\nabla f_\imath(x^{(k)})]$ (see `## Formalization Notes`).

## Section-to-Module Mapping

| Source Section / Item (`main.tex`) | Lean Module | Key Declarations (`Papers.arxiv_2506_08758`) |
|:--- |:--- |:--- |
| Section 2, Problem `(1)` & batch gradients | [`Problem.lean`](Papers/arxiv_2506_08758/Problem.lean) | `finiteSumObj`, `fullGrad`, `gradient_finiteSumObj_eq`, `batchObj`, `batchGrad`, `gradient_batchObj_eq`, `componentGradVar` |
| Section 2, SGD update `(2)` & Assumption 1 `(3)` | [`Problem.lean`](Papers/arxiv_2506_08758/Problem.lean) | `sgdStep`, `sgdIter`, `HasSummableVarianceControl`, `HasSummableVarianceControl.tendsto_zero` |
| Section 2.1, Proposition 2.1 `(5)`–`(6)` (i.i.d. tuple & multiset) | [`SamplingAnalysis.lean`](Papers/arxiv_2506_08758/SamplingAnalysis.lean) | `prop1_expectation_tuple`, `prop1_variance_tuple`, `prop1_expectation_multiset`, `prop1_variance_multiset`, `prop1_multiset_counterexample` |
| Section 2.1, Replacement batch bound `(7)` & growth | [`SamplingAnalysis.lean`](Papers/arxiv_2506_08758/SamplingAnalysis.lean) | `repl_varianceBound_iff`, `repl_batchSize_tendsto_atTop`, `repl_multiset_varianceBound_infeasible` |
| Section 2.2, Double sum `(10)` & covariance `(11)`–`(13)` | [`SamplingAnalysis.lean`](Papers/arxiv_2506_08758/SamplingAnalysis.lean) | `noRepl_double_sum_eq`, `noReplAvgPairCov`, `noReplBatchVariance_eq_add_cov`, `noReplAvgPairCov_eq` |
| Section 2.2, Proposition 2.2 `(8)`–`(9)` | [`SamplingAnalysis.lean`](Papers/arxiv_2506_08758/SamplingAnalysis.lean) | `prop2_expectation`, `prop2_integral`, `prop2_variance`, `prop2_integral_variance` |
| Section 2.2, Batch size condition `(14)` | [`BatchSizeSelection.lean`](Papers/arxiv_2506_08758/BatchSizeSelection.lean) | `noReplBatchSizeLower`, `noReplBatchSizeNat`, `abss_iff_noReplBatchVariance_le` |
| Section 2.2, Upper bound `< N` & saturation | [`BatchSizeSelection.lean`](Papers/arxiv_2506_08758/BatchSizeSelection.lean) | `noReplBatchSizeLower_lt_N`, `noReplBatchSizeNat_le_N`, `tendsto_noReplBatchSizeLower_nhdsWithin_zero` |
| Section 2.2 & Fig. 1, Comparison & smoothness | [`BatchSizeSelection.lean`](Papers/arxiv_2506_08758/BatchSizeSelection.lean) | `noReplBatchSizeLower_lt_replBatchSizeLower`, `noReplBatchSizeNat_le_min_replBatchSizeNat`, `abs_deriv_noReplBatchSizeLower_lt`, `strictConcaveOn_noReplGrowthCurve` |
| Section 2.2, SGD variance control & `N = 30,000, C = 10` regime | [`BatchSizeSelection.lean`](Papers/arxiv_2506_08758/BatchSizeSelection.lean) | `noRepl_sgd_abss_satisfies_assumption1`, `benchmark_regime_N30000_C10`, `benchmark_2d_quadratic_sgd_witness` |
