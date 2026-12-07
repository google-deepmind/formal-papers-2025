# Leave-One-Out Learning with Log-Loss (`arXiv:2511.12718v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Leave-One-Out Learning with Log-Loss*
- **Author(s)**: Yaniv Fogel, Meir Feder
- **Copyright**: Copyright © 2025 Yaniv Fogel, Meir Feder (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.12718 (`arXiv:2511.12718v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, theorems, corollaries, examples, and figure benchmarks in the compiled body and appendices of Yaniv Fogel and Meir Feder, *Leave-One-Out Learning with Log-Loss* (`arXiv:2511.12718v1`).

All Lean 4 declarations reside inside `namespace Papers.arxiv_2511_12718`, built on `Mathlib` (`Convexity.StdSimplex`, `SimpleGraph`, `hammingDist`, `Asymptotics`) and `PaperLib` (`Hypergraph`, `Hypergraph.trace`, `SimpleGraph.degeneracy`, `SimpleGraph.IsSubgraphDegenerate`, `ProbabilityTheory.HasVCDimLe`, `ProbabilityTheory.tupleTrace`, `Finset.unitDistPairs`, `Finset.powersetCardLe`).

## Formalization Notes

Two printed asymptotic statements in `arXiv:2511.12718v1` require mild clarifications/repairs verified with explicit compiling counterexamples and proved repairs in `Papers.arxiv_2511_12718`:

1. **Theorem 3** (`sections/Multinomial.tex`, lines 45–55): full-support assumption at order $1/N^2$
   - **Compiled claim**: Theorem 3 states unconditionally over empirical count vectors $\vec{v}$ that the linear shrinkage learner $q_{\vec{e}}(j) = \hat{\theta}_j + \frac{1}{N-1}(1 - m \hat{\theta}_j)$ attains
     $$R_{\mathrm{loo}}(\vec{v}, q) = \frac{m - 1}{N} - \frac{(m - 1)^2}{2(N - 1)^2} + o\!\left(\frac{1}{N^2}\right).$$
   - **Clarification**: In `appendix_sections/multinomial.tex:253–259`, the Taylor expansion factors $\theta_j = \vec{v}(j) / N$ out of the denominator inside $\log\!\bigl(1 - \frac{m-1}{N-1} + \frac{m(1 - \theta_j)}{\theta_j (N-1)^2}\bigr)$ and cancels $\theta_j / \theta_j$ across all $j \in \{0, \dots, m - 1\}$. That cancellation requires every symbol to appear at least once ($\vec{v}(j) \ge 1$). When $s(\vec{v}) := |\{j \mid \vec{v}(j) \ge 1\}| < m$, the $m - s(\vec{v})$ zero-count symbols contribute $0$ rather than $-\frac{m}{(N-1)^2}$, increasing the $O(1/N^2)$ coefficient by $+\frac{m (m - s(\vec{v}))}{(N-1)^2}$. (Separately, `appendix_sections/multinomial.tex:263` prints $+\frac{(m-1)^2}{2(N-1)^2}$ with $M$ for $N$ instead of $-\frac{(m-1)^2}{2(N-1)^2}$.)
   - **Counterexample (`Papers/arxiv_2511_12718/MultinomialBounds.lean`)**: `Papers.arxiv_2511_12718.not_modifiedAddOne_second_order_all_zero` proves at $m = 2$ on the boundary count vector $\vec{v}_N = (N, 0)$ (so $s(\vec{v}_N) = 1$) that $R_{\mathrm{loo}}(\vec{v}_N, q) - \bigl(\frac{1}{N} - \frac{1}{2(N-1)^2}\bigr) = \frac{2}{(N-1)^2} + O(N^{-3})$, which is not $o(1/N^2)$.
   - **Repaired statements**:
     - `Papers.arxiv_2511_12718.modifiedAddOne_regret_support_isBigO` (`MultinomialBounds.lean`): proves the exact support-aware expansion
       $$\left| R_{\mathrm{loo}}(\vec{v}, q) - \left(\frac{m - 1}{N} - \frac{(m - 1)^2}{2(N - 1)^2} + \frac{m(m - s(\vec{v}))}{(N - 1)^2}\right) \right| \le \frac{8(m^4 + m^3 + m)}{N^3}$$
       for every count vector $\vec{v}$ when $N \ge 2m + 2$.
     - `Papers.arxiv_2511_12718.modifiedAddOne_regret_full_support` (`MultinomialBounds.lean`): proves the exact printed $o(1/N^2)$ formula under the full-support hypothesis $\forall j,\, 1 \le \vec{v}(j)$ (matching the first-order minimax corollary `Papers.arxiv_2511_12718.multinomial_minimax_regret_first_order` for all sequences).

2. **Theorem 9** (`sections/non_deterministic_hypothesis_classes.tex`, lines 6–13): $o(\log N / N)$ vs. $o(1/N)$ remainder
   - **Compiled claim**: Theorem 9 states that for injective $x^N$ and a two-group probabilistic hypothesis class $\Theta$ with group-partition VC-dimension $d$,
     $$R_{\mathrm{loo}}^* \le \frac{d \log N}{N} + o\!\left(\frac{1}{N}\right).$$
   - **Clarification**: The remainder $o(1/N)$ does not hold when the two group outcome distributions $p_0, p_1 \in \Delta_Y$ are unknown to the learner: already at $d = 0$, $Y = \mathrm{Fin}\,2$, and $\mathcal{G} = \{\emptyset\}$ (where $\frac{d \log N}{N} = 0$ and $\Theta$ consists of all constant Bernoulli distributions), minimax estimation over the unknown binary distribution incurs leave-one-out regret at least $\frac{\log 4 - 1}{N} > 0$, which is $\Theta(1/N)$ rather than $o(1/N)$. Note that the paper's Abstract, Section VIII Discussion (`line 17`), and Section X Conclusions (`line 5`) state the weakened remainder $+ o(\log N / N)$. (In addition, the sequential exponential-weights argument sketched in `appendix_sections/stochastic_hypothesis_class.tex:20–25` evaluates experts at prefix step $i$ using $y^{N \setminus t}$, which depends on later labels; our formalization closes the gap via a warm-start block of length $M = \lfloor N / \sqrt{\log N} \rfloor$ and permutation averaging.)
   - **Counterexample (`Papers/arxiv_2511_12718/ProbabilisticZeroVC.lean`)**: `Papers.arxiv_2511_12718.probabilistic_twoGroup_zero_vcDim_lower_bound` proves `minimaxLooRegretReal x (twoGroupProbClass (Y := Fin 2) {∅}) ≥ (Real.log 4 - 1) / N` with `0 < Real.log 4 - 1` for all $N \ge 2$, and `Papers.arxiv_2511_12718.not_probabilistic_twoGroup_littleO_inv_N_zero_vcDim` instantiates $X = \mathbb{R}$, $d = 0$, $\mathcal{G} = \{\emptyset\}$, $x_t = t$ to refute any $+ o(1/N)$ bound.
   - **Repaired statements**:
     - `Papers.arxiv_2511_12718.probabilistic_twoGroup_vcDim_regret_bound` (`ProbabilisticTwoGroup.lean`): proves $R^*_{\mathrm{loo}}(x^N, \Theta) \le \frac{d \log N}{N} + o\!\left(\frac{\log N}{N}\right)$ for arbitrary finite nonempty $Y$ and nonempty $\mathcal{G}$ of VC-dimension at most $d$ when $x$ is injective.
     - `Papers.arxiv_2511_12718.probabilistic_twoGroup_fixedDist_regret_bound` (`ProbabilisticTwoGroup.lean`): proves the sharper remainder $O(1/N)$ (`≤ d * log N / N + d / N`) when the group distributions $p_0, p_1$ are fixed and positive.

## Module Map

| Module | Source Coverage | Key Formalized Results |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2511_12718/Defs.lean) | Sections IV–IX | `leaveOneOut`, `CondHypothesis`, `LooLearner`, `hypLooRegret`, `looRegret`, `minimaxLooRegret`, `IsDeterministicClass`, `HasBinaryVCDimLe`, `EmpiricalCountVec`, `multinomialLooRegret`, `modifiedAddOneLearner`, `oneInclusionGraph`, `oneInclusionHypergraph`, `barrierThresholdClass`, `dUniqueValuesClass`, `oneUniqueValueClass`, `twoGroupProbClass`, `pNMLProb`, `pNML2Prob` |
| [`MultinomialEqualizer.lean`](Papers/arxiv_2511_12718/MultinomialEqualizer.lean) | Section V, Theorem 1, Fig. 3 | `minimaxLooRegret_multinomialClass`, `empiricalCountGraph_connected`, `empiricalCountGraph_three_five`, `exists_minimax_multinomialCountLearner`, `multinomial_minimax_is_equalizer`, `multinomialLooRegret_eq_minimax_of_optimal` |
| [`MultinomialBounds.lean`](Papers/arxiv_2511_12718/MultinomialBounds.lean) | Section V, Theorems 2–3 | `multinomial_minimax_regret_lower_bound`, `multinomial_minimax_regret_first_order`, `modifiedAddOne_regret_support_isBigO`, `modifiedAddOne_regret_full_support`, `not_modifiedAddOne_second_order_all_zero` |
| [`DeterministicGraph.lean`](Papers/arxiv_2511_12718/DeterministicGraph.lean) | Section VI, Fig. 1, Theorems 4–6, Corollary 1 | `card_realizableSeq_barrierThresholdClass_fin_four`, `connected_oneInclusionGraph_barrierThresholdClass_fin_four`, `exists_isMinimaxLooOptimal_of_isDeterministicClass`, `deterministic_minimax_is_equalizer_of_connected`, `deterministic_minimax_asymptotic_of_subgraph_minDegree`, `deterministic_minimax_asymptotic_of_vcDim`, `deterministic_minimax_le_div_of_maxDegree` |
| [`LowerBoundAndMulticlass.lean`](Papers/arxiv_2511_12718/LowerBoundAndMulticlass.lean) | Sections VI–VII, Fig. 2, Theorems 7–8 | `hasExactBinaryVCDim_dUniqueValuesClass`, `card_realizableSeq_dUniqueValuesClass_two_five`, `minimaxLooRegretReal_dUniqueValuesClass_ge`, `exists_detClass_exact_vcDim_minimax_lower_bound`, `multiclass_hypergraph_avg_degree_nonasymptotic`, `multiclass_hypergraph_avg_degree_regret_bound` |
| [`GraphDegeneracyAndExamples.lean`](Papers/arxiv_2511_12718/GraphDegeneracyAndExamples.lean) | Sections VI–VII, Figs. 1–2, Theorems 4–8 | `hasSubgraphMinDegreeLe_iff_degeneracy_le`, `deterministic_minimax_le_of_degeneracy`, `deterministic_minimax_is_equalizer_of_connected_all_N`, `ncard_edgeSet_oneInclusionGraph_barrierThresholdClass_fin_four`, `degree_weightOne_dUniqueValuesClass_two_five`, `minimaxLooRegretReal_dUniqueValuesClass_asymptotic_le`, `exists_nontrivial_multiclass_hypergraph_avg_degree_witness` |
| [`ProbabilisticTwoGroup.lean`](Papers/arxiv_2511_12718/ProbabilisticTwoGroup.lean) | Section VIII, Theorem 9, Discussion | `expWeightsMixture_regret_le`, `probabilistic_twoGroup_fixedDist_regret_bound`, `probabilistic_twoGroup_vcDim_regret_bound`, `deterministic_minimax_asymptotic_of_vcDim_injective` |
| [`ProbabilisticZeroVC.lean`](Papers/arxiv_2511_12718/ProbabilisticZeroVC.lean) | Section VIII counterexample | `probabilistic_twoGroup_zero_vcDim_lower_bound`, `not_probabilistic_twoGroup_littleO_inv_N_zero_vcDim` |
| [`ProbabilisticAndMultinomialBridges.lean`](Papers/arxiv_2511_12718/ProbabilisticAndMultinomialBridges.lean) | Sections V & VIII, Theorems 1–3, 9 | `seq_minimax_is_equalizer_multinomial`, `minimaxLooRegretReal_multinomialClass_first_order`, `minimaxLooRegret_nonneg_of_nonempty`, `minimaxLooRegretReal_mono`, `probabilistic_twoGroup_subset_vcDim_regret_bound`, `exists_nontrivial_twoGroupProbClass_vcDim_one_witness` |
| [`PNMLComparison.lean`](Papers/arxiv_2511_12718/PNMLComparison.lean) | Section IX, Theorem 10 | `pNMLProb_and_pNML2Prob_oneUniqueValueClass_zeros_of_exists_ne`, `pNML_and_pNML2_regret_eq_log_two_of_exists_ne`, `pNML_and_pNML2_regret_eq_log_two_real`, `pNML_and_pNML2_regret_eq_log_two_fin`, `pNML_and_pNML2_regret_eq_log_two_of_card_gt` |
