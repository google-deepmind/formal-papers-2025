# Average Precision at Cutoff $k$ under Random Rankings: Expectation and Variance (`arXiv:2511.02571v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tetiana Manzhos, Tetiana Ianevych, and Olga Melnyk, *Average Precision at Cutoff k under Random Rankings: Expectation and Variance* (`arXiv:2511.02571v1`).

## Formalization Notes

Source paper: Tetiana Manzhos, Tetiana Ianevych, and Olga Melnyk, *Average Precision at Cutoff k under Random Rankings: Expectation and Variance* (`arXiv:2511.02571v1`, `ManzhosIanevychMelnyk.tex`).

None.

## Source & Attribution

- **Title**: *Average Precision at Cutoff k under Random Rankings: Expectation and Variance*
- **Author(s)**: Tetiana Manzhos, Tetiana Ianevych, Olga Melnyk
- **Copyright**: Copyright © 2025 Tetiana Manzhos, Tetiana Ianevych, Olga Melnyk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.02571 (`arXiv:2511.02571v1`); arXiv cs.IR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled mathematical definition, lemma, and theorem in Sections 3–5 of `arXiv:2511.02571v1` (`ManzhosIanevychMelnyk.tex`) is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Section 6 (`Practical outcomes and discussion`, Tables 1–2 and Figures 1–2) consists of numerical evaluations and simulated histograms illustrating the closed-form formulas from Sections 4–5; those numerical tables and figures are non-theorem illustrations and are not formalized as theorems.

## Module Structure

- [`Papers/arxiv_2511_02571.lean`](Papers/arxiv_2511_02571/): Root export module re-exporting the formalization.
- [`Papers/arxiv_2511_02571/Defs.lean`](Papers/arxiv_2511_02571/Defs.lean): Definitions of $P@i$, $AP@k$ (normalized by $k$ and by $\min(m, k)$), $MAP@k$, second-order harmonic numbers $H_k^{(2)}$, the uniform $m$-subset and uniform permutation offline models, the product-Bernoulli online model, and the closed-form expectation and variance expressions.
- [`Papers/arxiv_2511_02571/HarmonicSums.lean`](Papers/arxiv_2511_02571/HarmonicSums.lean): Symmetric double-sum decompositions and all three parts of Lemma 4.5 (`lem1`).
- [`Papers/arxiv_2511_02571/WithoutReplacementMoments.lean`](Papers/arxiv_2511_02571/WithoutReplacementMoments.lean): Probability normalization, square-integrability, and one- through four-point joint indicator moments under sampling without replacement.
- [`Papers/arxiv_2511_02571/WithoutReplacementBridges.lean`](Papers/arxiv_2511_02571/WithoutReplacementBridges.lean): Pushforward of prefix relevance counts to the hypergeometric distribution and pushforward of uniform permutations to uniform $m$-subsets.
- [`Papers/arxiv_2511_02571/WithoutReplacement.lean`](Papers/arxiv_2511_02571/WithoutReplacement.lean): Offline (sampling without replacement) expectation and variance theorems (Theorems 4.2 and 4.4).
- [`Papers/arxiv_2511_02571/WithReplacement.lean`](Papers/arxiv_2511_02571/WithReplacement.lean): Online (sampling with replacement / i.i.d. Bernoulli) expectation and variance theorems (Theorems 5.1 and 5.2).

## Statement Correspondence

| Source Reference | Lean Declaration (`Papers.arxiv_2511_02571`) |
|:--- |:--- |
| Section 3, Equation (3.1) (`eq1`) | `precisionAt`, `averagePrecisionAt` |
| Section 3, Equation (3.2) (`eq2`) | `averagePrecisionAtMin`, `averagePrecisionAtMin_eq_averagePrecisionAt_of_le` |
| Section 3, Equation (3.3) (`eq3`) | `meanAveragePrecisionAt` |
| Section 4, Hypergeometric & permutation models | `map_prefixCount_worMeasure_eq_hypergeometric`, `map_permRelevantSet_permMeasure_eq_worMeasure` |
| Section 4, Theorem 4.2 (`th1wor`) | `integral_averagePrecisionAtMin_wor`, `integral_averagePrecisionAtMin_perm`, `mean_integral_averagePrecisionAtMin_wor` |
| Section 4, Lemma 4.5 (`lem1`) | `sum_Icc_Icc_inv_left`, `sum_Icc_Icc_inv_right`, `sum_Icc_Icc_inv_mul` |
| Section 4, Theorem 4.4 (`th2wor`) | `worTermCov_diag`, `worTermCov_offDiag`, `variance_averagePrecisionAtMin_wor`, `variance_averagePrecisionAtMin_perm` |
| Section 5, Theorem 5.1, Equation (5.1) (`th1wr`, `eq5`) | `integral_averagePrecisionAt_wr`, `mean_integral_averagePrecisionAt_wr` |
| Section 5, Theorem 5.2 (`th2wr`) | `wrTermCov_diag`, `wrTermCov_offDiag`, `variance_averagePrecisionAt_wr` |

## Related formalizations

- [https://github.com/shntnu/expected_ap](https://github.com/shntnu/expected_ap) — Independent Lean 4 formalization referencing arXiv:2511.02571.
