# Complexity of Learning Matchings and Half Graphs via Edge Queries (`arXiv:2507.03151v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Complexity of learning matchings and half graphs via edge queries*
- **Author(s)**: Nikhil S. Mande, Swagato Sanyal, Viktor Zamaraev
- **Copyright**: Copyright © 2026 Nikhil S. Mande, Swagato Sanyal, Viktor Zamaraev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.03151 (`arXiv:2507.03151v2`); arXiv cs.CC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This formalization covers all definitions, constructions, intermediate lemmas, algorithms, main theorems, and appendices in the compiled source `main-journal.tex` (`arXiv:2507.03151v2`), built on canonical graph, matrix, classical decision-tree, and quantum query complexity foundations from `Mathlib` and `PaperLib`. All paper-specific declarations live inside `namespace Papers.arxiv_2507_03151`, exported together via [`Papers/arxiv-2507.03151.lean`](Papers/arxiv_2507_03151/).

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv-2507.03151.lean`](Papers/arxiv_2507_03151/) | Top-level umbrella importing all five modules below |
| [`Defs.lean`](Papers/arxiv_2507_03151/Defs.lean) | Hamming weight, XOR, $\mathsf{D}/\mathsf{R}/\mathsf{Q}$ models, expected-cost Markov bridges, bipartite graphs, $\mathcal{M}_n$, $\mathcal{C}_n$, $\mathcal{H}_n$ |
| [`SearchSubroutines.lean`](Papers/arxiv_2507_03151/SearchSubroutines.lean) | Surjective range-counting lower bounds, BBHT quantum search, classical uniform sampling, monotone bitstring comparisons |
| [`Matching.lean`](Papers/arxiv_2507_03151/Matching.lean) | Greedy tree and unqueried-pair lower bound for $\mathsf{D}(\mathcal{M}_n)$, Aaronson CRA bound for $\mathsf{R}(\mathcal{M}_n)$, bipartite adversary + BBHT bounds for $\mathsf{Q}(\mathcal{M}_n)$ |
| [`SortingAndColHalfGraphs.lean`](Papers/arxiv_2507_03151/SortingAndColHalfGraphs.lean) | Threshold sorting and interleaved bipartite sorting equivalences, Ambainis adversary, tight $\Theta(n \log n)$ / $\Omega(n)$ bounds on $\mathcal{C}_n$, $O(n)$-sized $0$-certificate |
| [`GeneralHalfGraphs.lean`](Papers/arxiv_2507_03151/GeneralHalfGraphs.lean) | Comparison-sorting quantum $\Omega(n \log n)$ lower bound on $\mathcal{H}_n$, quantum & classical row-QuickSort algorithms, transpose recovery, tight $\Theta(n \log n)$ / $O(n \log^2 n)$ bounds |

## Key Formalized Results

| Source Item | Lean Declaration(s) |
|:--- |:--- |
| Definitions ($\mathcal{M}_n, \mathcal{C}_n, \mathcal{H}_n, \mathsf{D}, \mathsf{R}, \mathsf{Q}$) | `matchingFamily`, `colPermHalfGraphFamily`, `halfGraphFamily`, `detGraphComplexity`, `randGraphComplexity`, `quantumGraphComplexity` |
| Counting lower bound (Section 2 & Appendix A) | `logb_card_le_detComplexity`, `half_logb_card_le_randComplexity`, `lem_large_range_query_lower_bound` |
| Expected-time search subroutines (Section 2) | `bbht_fin_spec`, `lem_bbht`, `classicalSampleAlg_spec`, `lem_sample` |
| Matchings: deterministic bounds (Section 3.1) | `matchingGreedyTree`, `lem_matching_ub_det`, `lem_matching_lb_det`, `detGraphComplexity_matchingFamily` |
| Matchings: classical adversary & $\mathsf{R}(\mathcal{M}_n)$ (Section 3.2) | `thm_classical_adversary_bound`, `randGraphComplexity_matchingFamily_ge`, `thm_matching_rand` |
| Matchings: quantum bounds & Theorem 1.1 (Section 3.3 & 1.1) | `quantumGraphComplexity_matchingFamily_ge`, `lem_quantum_matching`, `matchingQuantumAlg`, `thm_matching_quantum`, `thm_matching` |
| Sorting problem equivalences (Section 4.1) | `lem_sorting_thr_equiv_colpermuted`, `lem_bip_sorting_thr_equiv_permuted` |
| Ambainis adversary & Theorem 1.2 (Section 4.2 & 1.1) | `lem_adversary`, `detGraphComplexity_colPermHalfGraphFamily_le`, `thm_col_permuted_half_graphs` |
| Monotone bitstring comparisons (Section 4.3) | `quantumMonotoneCompareAlg_spec`, `lem_bbht_useful`, `classicalMonotoneCompareAlg_spec`, `lem_sample_useful` |
| General half graphs: QuickSort & Theorem 1.3 (Section 4.3 & 1.1) | `quantumQuickSortRows`, `classicalQuickSortRowsSeeded`, `quantumHalfGraphAlg`, `classicalHalfGraphAlg`, `lem_quantum_lower_half_graphs`, `thm_general_half_graphs` |
| Small $0$-certificate for half graphs (Appendix B) | `lem_inductive_proof` |
