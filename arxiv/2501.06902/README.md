# On Decycling and Forest Numbers of Cartesian Products of Trees (`arXiv:2501.06902`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On decycling and forest numbers of Cartesian products of trees*
- **Author(s)**: Ali Ghalavand, Sandi Klavžar, Ning Yang
- **Copyright**: Copyright © 2025 Ali Ghalavand, Sandi Klavžar, Ning Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.06902 (`arXiv:2501.06902v2`); DOI: https://doi.org/10.1007/s40840-025-01972-9; *Bull. Malays. Math. Sci. Soc.* **48** (2025) Paper 200, 9 pp.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, equations, lemmas, theorems, and corollaries of the compiled source (`GKN-Revised_version.tex`, revised manuscript updated `2025-12-10`, published in *Bull. Malays. Math. Sci. Soc.* **48** (2025) Paper 200). Section 5 notes an open conjecture of Wang and Wu (`f(P_n □ P_{n'}) ≤ f(T □ T')`) without assuming or claiming it; no theorem in the formalization depends on unproved conjectures or extra axioms.

## Formalization Notes

None.

## Module Overview

- `Papers/arxiv_2501_06902.lean` (`Papers.arxiv_2501_06902`): umbrella module re-exporting the entire formalization.
- `Papers/arxiv_2501_06902/StarUpperBound.lean`: complement identity (`∇(G) + f(G) = |V(G)|`), double-layer cross-subgraph cycle obstruction, star-center slice induced trees, sharp lower bound `∇(T □ T') ≥ n - 1 = ∇(T □ S_{n'})` for `2 ≤ n ≤ n'`, resolution of Conjecture 1.1 (`f(T □ T') ≤ f(S_n □ S_{n'})`), and exact formula `f(T □ S_{n'}) = |V(T)| n' - |V(T)| + 1` for `n' ≥ |V(T)|`.
- `Papers/arxiv_2501_06902/EqualityCharacterization.lean`: non-star strict lower bounds (`∇(T □ T') ≥ n`), complete characterization of equality in `∇(T □ T') ≥ n - 1` and `f(T □ T') ≤ n n' - n + 1`, and small-star factor bounds (`n' ≤ ∇(T □ S_{n'}) ≤ n - 1`, `∇(S_n □ T) = n`, and `f(S_n □ T) = n^2`).
- `Papers/arxiv_2501_06902/MatchingPrism.lean`: `4`-cycle packing lower bound `∇(G₁ □ G₂) ≥ α'(G₁) α'(G₂)`, tree-prism formula `∇(T □ K₂) = α'(T)` via Kőnig–Egerváry duality, and exact decycling numbers of small path grids (`P₂ □ P₂`, `P₂ □ P₄`, and `P₃ □ P₃`).
- `PaperLib/Combinatorics/SimpleGraph/ForestNumber.lean`: supporting general simple-graph definitions and theorems (`SimpleGraph.enatForestNum`, `SimpleGraph.decyclingNum`, `SimpleGraph.forestNum`, `SimpleGraph.decyclingNum_add_forestNum`, star-tree characterizations via distance `≤ 2` and forbidden induced `P₄`, Kőnig–Egerváry duality on bipartite simple graphs, and Cartesian product fiber isomorphisms).

## Source-to-Lean Correspondence

| Source Reference (`GKN-Revised_version.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Section 1, Equation (1) (`∇(G) + f(G) = |V(G)|`) | `Papers.arxiv_2501_06902.decyclingNum_add_forestNum_eq_card`, `SimpleGraph.decyclingNum_add_forestNum` |
| Section 1, Conjecture 1.1 & Section 2 proof (`f(T □ T') ≤ f(S_n □ S_{n'})`) | `Papers.arxiv_2501_06902.forestNum_boxProd_le_starGraph`, `Papers.arxiv_2501_06902.forestNum_boxProd_le_of_isStar`, `Papers.arxiv_2501_06902.decyclingNum_starGraph_boxProd_le`, `Papers.arxiv_2501_06902.decyclingNum_isStar_boxProd_le` |
| Section 2, Theorem 2.1 (`∇(T □ T') ≥ n - 1 = ∇(T □ S_{n'})`) | `Papers.arxiv_2501_06902.decyclingNum_boxProd_ge_and_eq_starGraph`, `Papers.arxiv_2501_06902.card_sub_one_le_decyclingNum_boxProd`, `Papers.arxiv_2501_06902.decyclingNum_boxProd_starGraph_eq`, `Papers.arxiv_2501_06902.decyclingNum_boxProd_isStar_eq` |
| Section 2, Corollary 2.2 (`f(T □ S_{n'}) = |V(T)| n' - |V(T)| + 1`) | `Papers.arxiv_2501_06902.forestNum_boxProd_starGraph_eq`, `Papers.arxiv_2501_06902.forestNum_boxProd_isStar_eq` |
| Section 3, Lemma 3.1 (`∇(T □ T') ≥ n` for `n' > n ≥ 2`, `T' ≇ S_{n'}`) | `Papers.arxiv_2501_06902.le_decyclingNum_boxProd_of_lt_of_not_iso_starGraph`, `Papers.arxiv_2501_06902.card_le_decyclingNum_boxProd_of_card_lt_of_not_isStar`, `Papers.arxiv_2501_06902.three_le_decyclingNum_pathGraph_three_boxProd_four` |
| Section 3, Lemma 3.2 (`∇(T □ T') ≥ n` for `n = n' ≥ 4`, `T, T' ≇ S_n`) | `Papers.arxiv_2501_06902.le_decyclingNum_boxProd_of_eq_of_not_iso_starGraph`, `Papers.arxiv_2501_06902.card_le_decyclingNum_boxProd_of_card_eq_of_not_isStar`, `Papers.arxiv_2501_06902.four_le_decyclingNum_pathGraph_four_boxProd_four` |
| Section 3, Theorem 3.3 (equality characterization for `∇(T □ T') = n - 1`) | `Papers.arxiv_2501_06902.decyclingNum_boxProd_eq_sub_one_characterization`, `Papers.arxiv_2501_06902.decyclingNum_boxProd_eq_card_sub_one_iff_of_card_eq`, `Papers.arxiv_2501_06902.decyclingNum_boxProd_eq_card_sub_one_iff_of_card_lt` |
| Section 3, Corollary 3.4 (equality characterization for `f(T □ T') = n n' - n + 1`) | `Papers.arxiv_2501_06902.forestNum_boxProd_le_and_eq_characterization`, `Papers.arxiv_2501_06902.forestNum_boxProd_eq_iff_of_card_eq`, `Papers.arxiv_2501_06902.forestNum_boxProd_eq_iff_of_card_lt` |
| Section 4, Theorem 4.1 (`n' ≤ ∇(T □ S_{n'}) ≤ n - 1`) | `Papers.arxiv_2501_06902.decyclingNum_boxProd_small_star_bounds`, `Papers.arxiv_2501_06902.card_le_decyclingNum_boxProd_isStar_and_le`, `Papers.arxiv_2501_06902.decyclingNum_pathGraph_four_boxProd_starGraph_two_bounds` |
| Section 4, Corollary 4.2 (`∇(S_n □ T) = n` and `f(S_n □ T) = n^2`) | `Papers.arxiv_2501_06902.decyclingNum_and_forestNum_starGraph_boxProd_succ`, `Papers.arxiv_2501_06902.decyclingNum_and_forestNum_isStar_boxProd_of_card_eq_succ`, `Papers.arxiv_2501_06902.decyclingNum_starGraph_three_boxProd_pathGraph_four`, `Papers.arxiv_2501_06902.forestNum_starGraph_three_boxProd_pathGraph_four` |
| Section 4, Theorem 4.3 (`∇(G₁ □ G₂) ≥ α'(G₁)α'(G₂)` and `∇(T □ P₂) = α'(T)`) | `Papers.arxiv_2501_06902.decyclingNum_boxProd_matching_and_pathGraph_two`, `Papers.arxiv_2501_06902.maxMatchingSize_mul_le_decyclingNum_boxProd`, `Papers.arxiv_2501_06902.decyclingNum_boxProd_pathGraph_two`, `Papers.arxiv_2501_06902.decyclingNum_boxProd_completeGraph_fin_two` |
