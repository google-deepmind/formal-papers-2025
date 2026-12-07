# Criticality for Maker-Breaker domination games with predomination

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Criticality for Maker-Breaker domination games with predomination* (`arXiv:2503.11907v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms and zero external conjecture assumptions.

## Source & Attribution

- **Title**: *Criticality for Maker-Breaker domination games with predomination*
- **Author(s)**: Csilla Bujtás, Pakanun Dokyeesun, Sandi Klavžar, Miloš Stojaković
- **Copyright**: Copyright © 2025 Csilla Bujtás, Pakanun Dokyeesun, Sandi Klavžar, Miloš Stojaković (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.11907 (`arXiv:2503.11907v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, corollaries, remarks, algorithm correctness/complexity claims, open-problem equivalence, and illustrative graph witnesses from `main.tex` (`arXiv:2503.11907v1`) are proved unconditionally in `Papers/arxiv-2503.11907/` using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Open Problem 5.4 (`main.tex:1009-1013`) is formalized as a verified logical equivalence (`cactus_substructure_problem_iff_atomic_inClassC`) rather than an assumed conjecture.

## Module Map

- `Papers/arxiv-2503.11907.lean`: Top-level umbrella re-exporting all 15 modules.
- `Papers/arxiv-2503.11907/Defs.lean`: MBD game with predomination, closed-neighborhood hypergraph `𝒩(G, D)`, Observation 3.1, `IsMBDCritical`, `IsAtomicMBDCritical`, `IsMBDDominatorCritical`, and subset/superset/extension properties.
- `Papers/arxiv-2503.11907/Substructures.lean`: Edge-subdivided trees `S(T)`, family `𝒮`, tree substructures `IsTreeSubstructure`, and hypergraph family `ℱ`.
- `Papers/arxiv-2503.11907/CriticalHypergraphs.lean`: Section 2 critical and atomic critical hypergraphs (Proposition 2.2, Corollary 2.3), Section 3 MBD critical properties (Proposition 3.2), `(P₁, ∅)` uniqueness, atomic-core reduction, and `𝒩(G, D)` criticality transfer.
- `Papers/arxiv-2503.11907/SubdividedTreeWins.lean`: Staller-win strategy on `𝒮` and Maker-win strategy on `ℱ` (Proposition 4.4 / Theorem 4.3 `(←)`).
- `Papers/arxiv-2503.11907/TreeColoring.lean`: Compatibility of substructure bipartitions (Proposition 4.5) and the black/white/gray tree partition.
- `Papers/arxiv-2503.11907/SubstructureExtension.lean`: Transport of tree substructures under embeddings and isomorphisms, leaf-adjoining extension, and Claim 1 (`claim_one_substructure_hit`).
- `Papers/arxiv-2503.11907/TreeWinningCriterion.lean`: Characterization of Staller-win predominated trees (Theorem 4.6) and unpredominated trees (Theorem 4.3).
- `Papers/arxiv-2503.11907/CriticalTrees.lean`: Characterization of MBD critical and atomic MBD critical trees (Theorem 4.7) and finite forests (Remark 4.8), with concrete `P_3` and `P_2` witnesses.
- `Papers/arxiv-2503.11907/TreeAlgorithm.lean`: Graph-level Algorithm 1 equivalence and executable `Array (Array (Fin n))` linear-time decision procedure (`checkTreeCriticalAlg`, Theorem 4.9, verified `≤ 6 * n + 2` step bound).
- `Papers/arxiv-2503.11907/OddReplacements.lean`: `k`-odd replacement operator, inductive family `𝒜` (Definition 6.1), bipartite/connectedness/degree invariants, matchings `M(A, x)` avoiding `x ∈ X(A)`, and Dominator winning strategies on `(A, insert x Xᶜ)`.
- `Papers/arxiv-2503.11907/OddReplacementCriticality.lean`: White cut-vertex invariant and Staller's strategy on `𝒜`, Theorem 6.2 (`isAtomicMBDCritical_of_inClassA`), and Proposition 6.9 (`isAtomicMakerBreakerCritical_closedNeighborHypergraph_of_inClassA`).
- `Papers/arxiv-2503.11907/CactusSubstructures.lean`: Double-odd replacements on `𝒮`, class `𝒞` (Definition 5.1), inclusion `𝒮 ⊆ 𝒞 ⊆ 𝒜`, proof that every graph in `𝒞` is a cactus graph (`SimpleGraph.IsCactus`), and cactus substructures (`IsCactusSubstructure`).
- `Papers/arxiv-2503.11907/CriticalCacti.lean`: Theorem 5.2, Corollary 5.3, connected cactus subgraphs, Problem 5.4 equivalence (`cactus_substructure_problem_iff_atomic_inClassC`), and the Figure 4 cactus witnesses `H₁` and `H₂`.
- `Papers/arxiv-2503.11907/DominatorCriticality.lean`: Observation 6.4, substructure hypergraph `𝒳_T` and Proposition 6.5 (`Hypergraph.IsMinimalVertexCover`), the 13-vertex twice-subdivided 4-star `R`, and the Figure 6 (`fig:D-critical`) witness.
- `Papers/arxiv-2503.11907/HypergraphFamilies.lean`: Recursive graph-join characterization of `𝒮` (Definition 6.6, `inClassSRec_iff_inClassS`), hypergraph join and family `ℒ` (Definition 6.7), equivalence `ℒ = ℱ`, and Proposition 6.8 (`isAtomicMakerBreakerCritical_of_inClassL`).
- Reusable game-theoretic prerequisites reside in `PaperLib.Combinatorics.PositionalGame.HypergraphMakerBreaker` (`Hypergraph.MakerWins`, `Hypergraph.BreakerWins`, pairing and disjoint-component decompositions).

## Source-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2503_11907.*`) |
|:--- |:--- |
| Sec. 1 (`main.tex:154-181`): MBD game, criticality, subset/superset/extension, `𝒩(G, D)` | `StallerWins`, `DominatorWins`, `closedNeighborHypergraph`, `IsMBDCritical`, `not_isMBDCritical_of_ssubset`, `not_isMBDCritical_of_ssuperset`, `exists_isMBDCritical_superset_of_stallerWins` |
| Def. 2.1, Prop. 2.2, Cor. 2.3 (`sec:critical-hgs`) | `IsMakerBreakerCritical`, `makerWins_iff_exists_isMakerBreakerCritical_subhypergraph`, `isMakerBreakerCritical_iff_induce_sdiff_of_isIsolated`, `disconnected_isMakerBreakerCritical_components`, `IsAtomicMakerBreakerCritical`, `IsAtomicMakerBreakerCritical.isConnected` |
| Obs. 3.1, Prop. 3.2, Def. 3.3, `(P₁, ∅)` & core (`sec:MBD-critical-graphs`) | `stallerWins_iff_makerWins_closedNeighborHypergraph`, `dominatorWins_iff_breakerWins_closedNeighborHypergraph`, `isMBDCritical_deleteEdges_pair_iff`, `isMBDCritical_induce_compl_singleton_iff`, `disconnected_isMBDCritical_connectedComponents`, `IsAtomicMBDCritical`, `subsingleton_and_eq_empty_of_isAtomicMBDCritical_of_isIsolated`, `isAtomicMBDCritical_atomicCoreGraph` |
| Defs. 4.1–4.2, Thm. 4.3, Prop. 4.4 (`def:cS`, `thm:cS`, `prop:cF`) | `subdivideGraph`, `InClassS`, `IsTreeSubstructure`, `InClassF`, `stallerWins_tree_empty_iff`, `makerWins_of_contains_inClassF` |
| Prop. 4.5, Claim 1, Thm. 4.6 (`prop:coloring-substructures`, `thm:tree-St-wins`) | `mem_black_iff_of_isTreeSubstructure`, `treeBlack_white_gray_partition`, `claim_one_substructure_hit`, `stallerWins_tree_iff` |
| Thm. 4.7, Rem. 4.8 (`thm:critical-trees`) | `isMBDCritical_tree_iff`, `isAtomicMBDCritical_tree_iff`, `stallerWins_forest_iff`, `isMBDCritical_forest_iff`, `isAtomicMBDCritical_forest_iff` |
| Alg. 1, Thm. 4.9 (`alg:trees`, `thm:critical-tree-linear`) | `isMBDCritical_tree_iff_algCondition`, `checkTreeCriticalAlg`, `checkTreeCriticalAlg_correct`, `checkTreeCriticalAlg_steps_le` |
| Def. 5.1, Thm. 5.2, Cor. 5.3, Prob. 5.4, `fig:cactus` (`sec:MBD-critical-cactuses`) | `InClassC`, `InClassC.isCactus`, `IsCactusSubstructure`, `isAtomicMBDCritical_of_inClassC`, `isMBDCritical_of_isCactusSubstructure`, `cactus_substructure_problem_iff_atomic_inClassC`, `isAtomicMBDCritical_figCactusOne`, `isAtomicMBDCritical_figCactusTwo` |
| Def. 6.1, Thm. 6.2 (`def:cA`, `thm:cA`) | `kOddReplace`, `InClassA`, `InClassA.exists_matching_avoiding`, `InClassA.dominatorWins_insert`, `InClassA.stallerWins`, `isAtomicMBDCritical_of_inClassA` |
| Def. 6.3, Obs. 6.4, Prop. 6.5, `R`, `fig:D-critical` | `IsMBDDominatorCritical`, `not_isMBDDominatorCritical_of_ssubset`, `not_isMBDDominatorCritical_of_ssuperset`, `exists_isMBDDominatorCritical_iff_stallerWins_empty`, `treeSubstructureHypergraph`, `isMBDDominatorCritical_tree_iff`, `isMBDDominatorCritical_starFourSubdividedTwice`, `isMBDDominatorCritical_figTree` |
| Sec. 6.3: Def. 6.6 (recursive `𝒮`), Def. 6.7, Prop. 6.8, Prop. 6.9 (`def:cL`, `prop:cL`, `prop:cactus-hg`) | `InClassSRec`, `inClassSRec_iff_inClassS`, `InClassL`, `inClassL_iff_inClassF`, `isAtomicMakerBreakerCritical_of_inClassL`, `isAtomicMakerBreakerCritical_closedNeighborHypergraph_of_inClassA` |
