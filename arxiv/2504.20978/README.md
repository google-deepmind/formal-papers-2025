# Formalization of `arxiv-2504.20978`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of *Coloring graphs as complete graph invariants* by Shamil Asgarli, Sara Krehbiel, and Howard W. Levinson (`arXiv:2504.20978`), covering all compiled definitions, algorithms, lemmas, propositions, theorems, and corollaries, including formal counterexamples and an adjusted formulation for a minor uniqueness discrepancy in Lemma 4.18 (`lem:length-4-path`, inherited by Lemma 4.21 `lem:hexagons-in-linked-graph`; see `## Formalization Notes`). All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Shamil Asgarli, Sara Krehbiel, Howard W. Levinson, *"Coloring graphs as complete graph invariants"* (`arXiv:2504.20978`, `paper.tex`).

### 1. Literal uniqueness and minimum-length claims in `lem:length-4-path` (and `lem:hexagons-in-linked-graph`)

- **Locations**: `paper.tex:1284-1308` (`lem:length-4-path`), `paper.tex:1317-1340` (`algo:LLG`, Step 5(a)), and `paper.tex:1481-1515` (`lem:hexagons-in-linked-graph`).
- **Note**: In `lem:length-4-path`, given two neighbors $\alpha_1, \alpha_2 \in [\alpha]$ of $\alpha_0$ whose edges in $\mathcal{L}_{[\alpha]}$ change two distinct parts $P^i_{j_1}, P^i_{j_2}$ of the same component $H_i$ to the same free color $c_3$, the literal statement claims that:
  1. there is no $\alpha_0$-avoiding path of length less than $4$ between $\alpha_1$ and $\alpha_2$ in $\mathcal{L}_{[\alpha]}$, and
  2. there is a unique $\alpha_0$-avoiding path of length $4$ (equivalently, in `lem:hexagons-in-linked-graph`, a unique $6$-cycle containing $\alpha_1 \alpha_0 \alpha_2$).

  Both claims fail as literally stated when either $k \ge \chi(H_i) + 2$ (extra free color in $H_i$) or $G$ has a second connected component $H_j$ ($j \neq i$):
  - **Counterexample 1 ($G = K_2$, $k = 4 > \chi(K_2) = 2$)**: With $\alpha_0 = (0, 1)$, $\alpha_1 = (2, 1)$, $\alpha_2 = (0, 2)$ (using $0$-indexed colors in $\mathrm{Fin}\, 4$), color $3$ is a second free color in $H_1$. Then
    $$(2, 1) - (3, 1) - (3, 2) - (0, 2)$$
    is an $\alpha_0$-avoiding path of length $3 < 4$ in $\mathcal{L}_{[\alpha]}$. Moreover, both $(2, 1) - (2, 0) - (1, 0) - (1, 2) - (0, 2)$ and $(2, 1) - (2, 3) - (1, 3) - (1, 2) - (0, 2)$ complete $(\alpha_1, \alpha_0, \alpha_2)$ to distinct induced $6$-cycles in $\mathcal{L}_{[\alpha]}$.
    - Formalized counterexamples (under standard Lean axioms):
      - `Papers.arxiv_2504_20978.standing_hypotheses_nonvacuous` (`Papers/arxiv_2504_20978/Errata.lean`)
      - `Papers.arxiv_2504_20978.erratum_length_three_path_K2_four_colors` (`Papers/arxiv_2504_20978/Errata.lean`)
      - `Papers.arxiv_2504_20978.erratum_two_induced_six_cycles_K2_four_colors` (`Papers/arxiv_2504_20978/Errata.lean`)
  - **Counterexample 2 ($G = K_2 \sqcup K_1$, $k = 3 > \chi(G) = 2$)**: With $\alpha_0 = (0, 1; 0)$, $\alpha_1 = (2, 1; 0)$, $\alpha_2 = (0, 2; 0)$, there is only one free color in $K_2$ and indeed no $\alpha_0$-avoiding walk of length $\le 3$ exists, yet there are two distinct $\alpha_0$-avoiding paths of length $4$:
    $$(2, 1; 0) - (2, 0; 0) - (1, 0; 0) - (1, 2; 0) - (0, 2; 0)$$
    and
    $$(2, 1; 0) - (2, 1; 1) - (0, 1; 1) - (0, 2; 1) - (0, 2; 0),$$
    where the second path temporarily shifts the independent component $K_1$ and therefore passes through vertices adjacent to neighbors of $\alpha_0$.
    - Formalized counterexamples (under standard Lean axioms):
      - `Papers.arxiv_2504_20978.standing_hypotheses_nonvacuous_sum` (`Papers/arxiv_2504_20978/Errata.lean`)
      - `Papers.arxiv_2504_20978.k2PlusK1_no_avoiding_walk_le_three` (`Papers/arxiv_2504_20978/Errata.lean`)
      - `Papers.arxiv_2504_20978.erratum_two_length_four_paths_K2_plus_K1_three_colors` (`Papers/arxiv_2504_20978/Errata.lean`)

- **Formalization**: Replace "$\alpha_0$-avoiding length-$4$ path" by the intrinsic graph condition `IsClosedNeighborhoodAvoidingLength4Path` (`Papers/arxiv_2504_20978/LabeledLinkGraph.lean`), which requires $\alpha_1 - \beta - \gamma - \delta - \alpha_2$ to avoid the closed neighborhood $N[\alpha_0]$ and requires $\alpha_1$ (resp. $\alpha_2$) to be the unique common neighbor of $\alpha_0$ and $\beta$ (resp. $\alpha_0$ and $\delta$). Under this purely graph-theoretic condition (detectable directly in the unlabeled link graph $\mathcal{L}_{[\alpha]}$ without knowing $G$ or $k$):
  - No such avoiding path of length $2$ or $3$ exists (`no_avoiding_length2_path`, `no_closedNeighborhood_avoiding_length3_path`),
  - A unique such length-$4$ path exists and carries the exact intended edge labels (`exists_length4Path_of_same_target`, `unique_length4Path`),
  - Algorithm 3 (`unique_LLG_labeling`, `unique_LLG_labeling_of_iso`) and Lemma 4.21 (`lem_hexagons_in_linked_graph`) hold in complete generality, and all downstream results through `thm:main` and `thm:main-intro` are fully proved.

## Source & Attribution

- **Title**: *Coloring graphs as complete graph invariants*
- **Author(s)**: Shamil Asgarli, Sara Krehbiel, Howard W. Levinson
- **Copyright**: Copyright © 2026 Shamil Asgarli, Sara Krehbiel, Howard W. Levinson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.20978 (`arXiv:2504.20978v2`); DOI: https://doi.org/10.1016/j.disc.2026.115245; Discrete Mathematics (Rank #107)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview of Results

The paper proves that for any finite nonempty graph $G$ and any $k > \chi(G)$, the $k$-coloring graph $\mathcal{C}_k(G)$ is a complete graph invariant: if $\mathcal{C}_k(G) \cong \mathcal{C}_{k'}(G')$ for any finite graph $G'$ and $k' \in \mathbb{N}$, then $G \cong G'$ and $k = k'$. Conversely, at the chromatic level $k = \chi(G)$, non-uniqueness occurs for every pair $\chi_1, \chi_2 \ge 3$ via townhouse graphs, even though $\mathcal{C}_3(C_5)$ uniquely determines $C_5$.

A minor uniqueness discrepancy in the literal statement of Lemma 4.18 (`lem:length-4-path`, inherited by Lemma 4.21 `lem:hexagons-in-linked-graph`) is formally refuted on $K_2$ with $k = 4$ and $K_2 \sqcup K_1$ with $k = 3$ and amended using closed-neighborhood avoidance; see `## Formalization Notes`.

## Paper-to-Lean Correspondence

| Paper label / result (`paper.tex`) | Lean 4 declaration (`Papers.arxiv_2504_20978`) | Module |
| --- | --- | --- |
| Theorem 1.1 (`thm:main-intro`, L139) | `thm_main_intro`, `surplus_coloringGraph_complete_invariant` | `MainTheorem.lean` |
| Theorem 1.2 (`thm:townhouse`, L154) | `exists_distinct_chromatic_iso_recoloringGraph` | `BasementTownhouse.lean` |
| Lemma 3.1 (`lem:townhouse`, L467) | `recoloringGraph_townhouseGraph_iso`, `exists_chromaticThree_card_recoloringGraph` | `Townhouse.lean` |
| Corollary 3.2 (`cor:3-chromatic-isolated`, L633) | `exists_connected_chromaticThree_recoloringGraph_edgeless` | `BasementTownhouse.lean` |
| Corollary 3.3 (`cor:k-chromatic-isolated`, L682) | `exists_connected_chromatic_recoloringGraph_edgeless` | `BasementTownhouse.lean` |
| Theorem 3.4 (disconnected vs. connected, L694) | `exists_disconnected_connected_iso_recoloringGraph` | `BasementTownhouse.lean` |
| Theorem 3.5 (`thm:C3(C5)`, L704) | `iso_cycleFive_of_recoloringGraph_chromaticNumber`, `iso_cycleFive_of_recoloringGraph_toNat_chromaticNumber` | `ChromaticLevel.lean` |
| Definition 4.1 (`def:link-coloring`, L728) | `IsLinkColoring`, `AreEquivalentColorings` | `Defs.lean` |
| Algorithm 1 (`algo:link-vertex`, L736) & Definition 4.2 (`def:link-vertex`, L750) | `step1Set`, `step2Set`, `reconstructedGraphAt`, `step3Set`, `ValidColorSelection`, `alg1F`, `step6Set`, `Alg1SucceedsAt`, `IsAbstractLinkVertex` | `Defs.lean` |
| Lemma 4.3 (`lem:link-equivalence`, L755) | `isAbstractLinkVertex_iff_isLinkColoring` | `Reconstruction.lean` |
| Theorem 4.4 (`thm:reconstruction`, L780) | `reconstruction_unique` | `Reconstruction.lean` |
| Lemma 4.6 (`lem:subgraphs`, L874) | `lem_subgraphs`, `subgraphEmbed_component_iso` | `Subgraphs.lean` |
| Lemma 4.7 (`lem:rainbow-star`, L887) | `exists_rainbow_vertex_of_chromaticNumber_eq` | `Subgraphs.lean` |
| Lemma 4.8 (`lem:subgraphs:order-comparison`, L894) | `card_add_chromaticNumber_le_of_recoloringGraph_iso` | `Subgraphs.lean` |
| Corollary 4.9 (`cor:equal-number-of-vertices`, L903) | `not_iso_recoloringGraph_of_card_eq` | `Subgraphs.lean` |
| Definition 4.10 (`def:comp-partition`, L914) | `compColorClass`, `compPartition`, `compIntPartition`, `areEquivalentColorings_iff_compPartition_eq` | `Defs.lean`, `ComponentPartition.lean` |
| Algorithm 2 (`algo:partitions`, L961) & Lemma 4.11 (`lem:extract-partition`, L975) | `IsValidAlg2Partition`, `isValidAlg2Partition_recoloringGraph_iff`, `existsUnique_isValidAlg2Partition` | `Defs.lean`, `Partition.lean` |
| Lemma 4.12 (`lem:partition-G'`, L1090) | `lem_partition_G'` | `PartitionTransfer.lean` |
| Lemma 4.13 (`lem:cube-adjacency`, L1198) | `reachable_componentPermAct_swap` | `LabeledLinkGraph.lean` |
| Corollary 4.14 (`cor:equivalent-links-connected`, L1223) | `reachable_of_areEquivalentColorings` | `LabeledLinkGraph.lean` |
| Corollary 4.15 (`cor:equivalent-links-connected-hypercubes`, L1233) | `embed_recoloringGraph_completeBipartite_of_isLinkColoring` | `LabeledLinkGraph.lean` |
| Definition 4.16 (`def:labeled-link-graph`, L1252) | `linkOrbit`, `linkGraph`, `HasLLGEdgeLabel` | `Defs.lean` |
| Lemma 4.17 (unlabeled link graph, L1267) | `linkGraph_iso_recoloringGraph_disjointUnion` | `LabeledLinkGraph.lean` |
| Lemma 4.18 (`lem:length-4-path`, L1284; adjusted formulation & counterexamples) | `IsClosedNeighborhoodAvoidingLength4Path`, `exists_length4Path_of_same_target`, `no_avoiding_length2_path`, `no_closedNeighborhood_avoiding_length3_path`, `unique_length4Path`; counterexamples in `Errata.lean` | `LabeledLinkGraph.lean`, `Errata.lean` |
| Algorithm 3 (`algo:LLG`, L1317) & Lemma 4.19 (`lem:unique-LLG-labeling`, L1459) | `LLGLabeling`, `IsAlgo3ValidLabeling`, `canonicalLLGLabeling_isAlgo3Valid`, `unique_LLG_labeling`, `unique_LLG_labeling_of_iso` | `LinkLabeling.lean` |
| Definition 4.20 (`L'_{[α]}`, L1475) | `HasLLGPrimeEdgeLabel`, `hasLLGPrimeEdgeLabel_of_hasLLGEdgeLabel` | `Defs.lean`, `PartitionTransfer.lean` |
| Lemma 4.21 (`lem:hexagons-in-linked-graph`, L1481) | `lem_hexagons_in_linked_graph`, `lem_hexagons_in_linked_graph_of_labels` | `CycleLabels.lean` |
| Lemma 4.22 (`lem:squares-in-linked-graph`, L1639) | `lem_squares_in_linked_graph_part1`, `lem_squares_in_linked_graph_part2`, `lem_squares_in_linked_graph_part3` | `CycleLabels.lean` |
| Lemma 4.23 (`lem:gluing-lifting-data`, L1676) | `gluingColorMap`, `lem_gluing_lifting_data_edges`, `lem_gluing_lifting_data` | `Gluing.lean` |
| Corollary 4.24 (`cor:gluing-relations`, L1700) | `cor_gluing_relations` | `Gluing.lean` |
| Corollary 4.25 (`cor:equivalent-links-agree-on-L`, L1717) | `lockedSet`, `cor_equivalent_links_agree_on_L` | `Gluing.lean` |
| Corollary 4.26 (`cor:locked-vertices`, L1730) | `disjoint_palettes_of_adj`, `locked_neighbor_notMem_palette`, `every_color_locked`, `cor_locked_vertices` | `Gluing.lean` |
| Lemma 4.27 (`lem:all_extend`, L1752) | `liftColoring`, `liftColoringEmbed`, `liftColoring_isAbstractLinkVertex`, `lem_all_extend` | `Surgery.lean` |
| Theorem 4.28 (`thm:main`, L1893) | `thm_main`, `thm_main_toNat` | `MainTheorem.lean` |

## Shared Library Additions

Reusable graph-theoretic infrastructure (recoloring graphs of binary sums and indexed disjoint unions, connected-component decompositions, and chromatic numbers of disjoint unions and complete joins) is formalized in `PaperLib.Combinatorics.SimpleGraph.RecoloringProduct`.

## Verification

- Umbrella target: `Papers.arxiv_2504_20978` (`Papers/arxiv_2504_20978.lean`)
- Axioms: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
