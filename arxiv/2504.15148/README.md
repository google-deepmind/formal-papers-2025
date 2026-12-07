# Uniformly Resolvable Decompositions of $K_v$ into $1$-Factors and Odd $n$-Star Factors

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Jehyun Lee and Melissa Keranen**, *"Uniformly resolvable decompositions of $K_v$ into $1$-factors and odd $n$-star factors"* (`arXiv:2504.15148v1`).

## Formalization Notes

- **Authors**: Jehyun Lee, Melissa Keranen
- **Source**: `arXiv:2504.15148v1` (https://arxiv.org/abs/2504.15148)

None.

## Source & Attribution

- **Title**: *Uniformly resolvable decompositions of $K_v$ into $1$-factors and odd $n$-star factors*
- **Author(s)**: Jehyun Lee, Melissa Keranen
- **Copyright**: Copyright © 2025 Jehyun Lee, Melissa Keranen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.15148 (`arXiv:2504.15148v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, lemma, and theorem of `arXiv:2504.15148v1` is formalized inside `namespace Papers.arxiv_2504_15148`:

- **Results proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)**:
  - **Section 1 & Section 3.1 Definitions (`Defs.lean`)**: canonical model graphs $K_2$ (`k2Graph`) and $K_{1, n}$ (`starK1n`), $H$-factors (`IsHFactor`), uniformly resolvable decompositions (`IsURD`, `HasURD`, `HasCompleteURD`), Lucas's $1$-factorization equivalence for $s = 0$ (`hasCompleteURD_k2Graph_zero_right_iff_even`), weighted graphs $G_{(t)}$ (`weightedGraph` via `SimpleGraph.lexProd`), zero- and nonzero-difference subgraphs $J(G_{(t)})$ (`zeroDiffGraph`) and $G_{(t)} \setminus J(G_{(t)})$ (`nonzeroDiffGraph`), almost uniformly resolvable decompositions (`HasAURD`), fiber cliques $K_t^x$ (`innerClique`, `innerCliquesUnion`), and $\overline{H}$ (`complementHGraph`).
  - **Section 2 Necessary Conditions (`NecessaryConditions.lean`)**: Equation (1) (`urd_linear_necessary_eq`) and Lemma 2.1 (`necessary_conditions_nat`, `necessary_conditions`).
  - **Section 3.1 Almost Uniformly Resolvable Decompositions (`WeightedCycleOneFactors.lean`, `StarEdgeFactors.lean`)**: Lemma 3.3 (`weightedCycle_aurd_oneFactors`), Lemma 3.4 (`weightedCycle_aurd_starFactors`), and Lemma 3.5 (`weightedOneFactor_aurd_oneFactors`).
  - **Section 4 Difference-$0$ and Inner-Clique Fillings (`ComplementFilling.lean`)**: Lemma 4.1 (`oddFilling`, `oddFilling_fin`) and Lemma 4.2 (`evenFilling`, `evenFilling_fin`).
  - **Section 5 Main Existence Theorems & Regime Characterizations (`MainResults.lean`)**: Equation (2) weighted Hamiltonian cycle decompositions (`exists_weightedCycle_decomposition_of_odd`, `exists_weightedCycle_decomposition_of_even`, proved via Walecki's Hamiltonian cycle decompositions in `PaperLib/Combinatorics/SimpleGraph/CycleDecomposition.lean`), Section 4 weighted-cycle union AURDs (`weightedCyclesUnion_aurd`), Theorem 5.1 (`oddResult_of_le`, `oddResult`), Theorem 5.2 (`evenResult_of_le`, `evenResult`), necessary-and-sufficient characterizations in the regimes $r \ge m + n - 1$ for odd $m \ge 3$ and $r \ge m + 2n - 1$ for even $m \ge 4$ (`hasCompleteURD_odd_iff_of_ge`, `hasCompleteURD_even_iff_of_ge`), and concrete existence and obstruction witnesses.
  - **Section 3 Preliminary Cycle Decompositions (`PreliminaryCycleDecompositions.lean`, Lemmas 3.1 and 3.2)**: the general fixed-length cycle-decomposition equivalences for $K_n$ ($3 \le m \le n$ odd, `odd_cycle_decomposition_completeGraph_iff`) and $K_n \setminus I$ ($4 \le m \le n$ even, `even_cycle_decomposition_completeGraph_sdiff_iff`), proved unconditionally under standard Lean axioms in `PaperLib/Combinatorics/SimpleGraph/AlspachCycleDecomposition.lean`.

## Module Map

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2504_15148.lean` | Umbrella module exporting the paper formalization |
| `Papers/arxiv_2504_15148/Defs.lean` | $H$-factors, URDs, weighted graphs $G_{(t)}$, $J(G_{(t)})$, AURDs, $K_t^x$, and $\overline{H}$ |
| `Papers/arxiv_2504_15148/NecessaryConditions.lean` | Degree/edge transfer for $H$-factors, Equation (1), and Lemma 2.1 |
| `Papers/arxiv_2504_15148/PreliminaryCycleDecompositions.lean` | Lemmas 3.1 and 3.2 (Alspach–Gavlas criteria) and $K_m$ / $K_m \setminus I$ specializations |
| `Papers/arxiv_2504_15148/WeightedCycleOneFactors.lean` | Lemma 3.3: $(K_2, K_{1, n})\text{-AURD}(C_{m(n + 1)}; 2n, 0)$ via $B_1$–$B_{11}$ |
| `Papers/arxiv_2504_15148/StarEdgeFactors.lean` | Lemma 3.4 ($n$-star AURD of $C_{m(n + 1)}$) and Lemma 3.5 ($1$-factor AURD of $I_{(n + 1)}$) |
| `Papers/arxiv_2504_15148/ComplementFilling.lean` | Lemmas 4.1 and 4.2: $1$-factor decompositions of $\overline{H}$ for odd and even $m$ |
| `Papers/arxiv_2504_15148/MainResults.lean` | Equation (2), Theorems 5.1 and 5.2, regime characterizations, and concrete witnesses |
| `## Formalization Notes` | Formalization notes report (`None.`) |
| `PaperLib/Combinatorics/SimpleGraph/CycleDecomposition.lean` | Reusable `IsHDecomposition` API, $1$-factor transitivity, and Walecki cycle decompositions |
| `PaperLib/Combinatorics/SimpleGraph/AlspachCycleDecomposition.lean` | Edge-count formulas, base cases, sharpness counterexamples, and Alspach–Gavlas theorem |
