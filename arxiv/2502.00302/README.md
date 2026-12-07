# Learning to Fuse Temporal Proximity Networks: A Case Study in Chimpanzee Social Interactions

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in **arXiv:2502.00302v3**, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All mathematical theorems and propositions in `arXiv:2502.00302v3` hold as stated under standard tacit assumptions (such as distinct node pairs $i \ne j$ and $n_t \ge 2$ active nodes at time step $t$ in the same-community probability formula, and $0$-based `Fin T` indexing in Lean corresponding to $1$-based indexing in the paper).

- **Proposition B.4 (`hasLaw_sameCommunityIndicator` in `CommunitySimilarity.lean`)**: The paper's statement loosely assumes that "all nodes have the same i.i.d. community assignment distribution," which taken literally with probabilities $|\mathcal{C}_k^t|/n_t$ would yield $\sum_{k=1}^{K_t} (|\mathcal{C}_k^t|/n_t)^2$ rather than the stated hypergeometric formula $\sum_{k=1}^{K_t} \frac{|\mathcal{C}_k^t|(|\mathcal{C}_k^t|-1)}{n_t(n_t-1)}$ computed in the paper's proof via $\binom{|\mathcal{C}_k^t|}{2} / \binom{n_t}{2}$. To match the paper's hypergeometric proof without weakening the intended claim, the formalization models the random community assignment as a uniform random permutation `Equiv.Perm s` of the active node set `s` onto a finite partition `P : Finpartition s` (with `i ≠ j` and `2 ≤ s.card`).

## Source & Attribution

- **Title**: *Learning to Fuse Temporal Proximity Networks: A Case Study in Chimpanzee Social Interactions*
- **Author(s)**: Yixuan He, Aaron Sandel, David Wipf, Mihai Cucuringu, John Mitani, Gesine Reinert
- **Copyright**: Copyright © 2025 Yixuan He, Aaron Sandel, David Wipf, Mihai Cucuringu, John Mitani, Gesine Reinert (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.00302 (`arXiv:2502.00302v3`); arXiv stat.ML (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all formalizable mathematical definitions, propositions, and theorems in `arXiv:2502.00302v3` under standard Lean axioms:

1. **Parametric Multiplex Network Fusion & ProxFuse Objective** (Sections 3–5, Appendix C.2): hierarchical cumulative weights, raw and ancillary adjacency fusion, synthetic network decomposition and exact ground-truth adjacency recovery, co-existing subnetworks, row cosine similarity, normalized weighted node degrees, the ProxFuse loss (`similarityLoss`, `degreeLoss`, `regLoss`, `proxFuseLoss`) with nonnegativity and scale invariance under positive scalar evolution, and smooth softplus/logistic reparametrizations.
2. **Count Similarity & Poisson–Binomial Distribution** (Section 6.1, Appendix B.1): cumulative success count $C_t$ for independent non-identically distributed Bernoulli trials, distributional identification with `TauCeti.Probability.poissonBinomialMeasure`, exact boundary masses and recurrence, and total probability normalization.
3. **Duration Similarity & Longest Consecutive Successes** (Section 6.1, Appendix B.2): longest consecutive success run $D_t$, range and independence from future trials, exact boundary probabilities and three-part recurrence for $\mathbb{P}(D_t = L)$, and total probability normalization.
4. **Same-Community Probability & Partition Similarity** (Section 6.2, Appendix B.3): same-community probability $p_{i,j}^t = \sum_{k=1}^{K_t} \frac{|\mathcal{C}_k^t|(|\mathcal{C}_k^t|-1)}{n_t(n_t-1)}$, exact Bernoulli law of the same-community indicator under uniform random node assignment to a finite partition, and end-to-end corollaries for temporal sequences of community partitions.

Empirical experiments on synthetic graphs and the Ngogo chimpanzee behavioral dataset (Sections 6.3, 7, and Appendix C) are computational/empirical evaluations outside the mathematical theorem scope.

## Module Structure

| Source Section / Result | Lean Module | Key Declarations (`Papers.arxiv_2502_00302`) |
|:--- |:--- |:--- |
| Sections 3–5, App. C.2 (Eqs. (1)–(5), synthetic model) | [`NetworkFusion.lean`](Papers/arxiv_2502_00302/NetworkFusion.lean) | `cumWeight`, `layerAdj`, `fusedAdj`, `synthRawAdj`, `fusedAdj_synth_eq`, `rowCosineSim`, `normWeightedDeg`, `similarityLoss`, `degreeLoss`, `regLoss`, `proxFuseLoss`, `proxFuseLoss_nonneg`, `similarityLoss_eq_zero_of_smul`, `degreeLoss_eq_zero_of_smul`, `softplus`, `logistic` |
| Section 6.1, App. B.1 (Theorem on count similarity) | [`CountSimilarity.lean`](Papers/arxiv_2502_00302/CountSimilarity.lean) | `countSuccesses`, `indepFun_countSuccesses_eval`, `hasLaw_countSuccesses`, `countSuccesses_prob_zero`, `countSuccesses_prob_self`, `countSuccesses_prob_succ`, `countSuccesses_prob_eq_zero_of_lt`, `sum_countSuccesses_prob_eq_one` |
| Section 6.1, App. B.2 (Proposition & Theorem on duration similarity) | [`DurationSimilarity.lean`](Papers/arxiv_2502_00302/DurationSimilarity.lean) | `trailingRunSeq`, `longestRunSeq`, `le_longestRunSeq_iff`, `longestRun`, `longestRun_le`, `indepFun_longestRun_eval`, `longestRun_prob_eq_zero_of_lt`, `longestRun_prob_self`, `longestRun_prob_zero`, `longestRun_prob_sub_one`, `longestRun_prob_one`, `longestRun_prob_recurrence`, `sum_longestRun_prob_eq_one` |
| Section 6.2, App. B.3 (Proposition on same-community probability) | [`CommunitySimilarity.lean`](Papers/arxiv_2502_00302/CommunitySimilarity.lean) | `sameCommunityProb`, `sameCommunityProbUnit`, `sameCommunityIndicator`, `hasLaw_sameCommunityIndicator`, `countSimilarity_hasLaw_of_partitions`, `durationSimilarity_recurrence_of_partitions` |
| Barrel import | [`../arxiv_2502_00302.lean`](Papers/arxiv_2502_00302/) | Re-exports all four modules |
