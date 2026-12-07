# Bell Coloring Graphs: Realizability and Reconstruction (`arXiv:2512.10177v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Bell coloring graphs: realizability and reconstruction*
(`bell-graph.tex`, `arXiv:2512.10177v1`) by Shamil Asgarli,
Sara Krehbiel, and Simon MacLean.

## Source & Attribution

- **Title**: *Bell coloring graphs: realizability and reconstruction*
- **Author(s)**: Shamil Asgarli, Sara Krehbiel, Simon MacLean
- **Copyright**: Copyright © 2025 Shamil Asgarli, Sara Krehbiel, Simon MacLean (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.10177 (`arXiv:2512.10177v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (statements and proofs translated and formalized in Lean 4). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, and illustrative examples from
`bell-graph.tex` (`arXiv:2512.10177v1`) are formalized in namespace `Papers.arxiv_2512_10177`
with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`),
with no external axiom pillars or conjecture axioms.

Four minor statement discrepancies in `arXiv:2512.10177v1` are verified with explicit
counterexamples and formalized under their sharp repaired hypotheses (see [Formalization Notes](#formalization-notes)):
- `lem:double_edge` (`bell-graph.tex:330-336`): requires allowing `P` and `Q` to be swapped (`double_edge_asymmetric_counterexample`, `adjAt_double_edge_decomp`).
- `lem:odd-cycles` (`bell-graph.tex:884-886`): `B_{k+1}(\overline{C_{2k+1}}) ≃g C_{2k+1}` requires `k ≥ 2` (`bellGraphComplCycleThreeIsoK4`, `isEmpty_bellGraphComplCycleThreeIsoCycleThree`, `bellGraphComplCycleIso`); `C_3` is still Bell-realizable via `B_3(K_3 ⊔ K_1)` (`isBellRealizable_odd_cycle`).
- `ex:Bell-2-color-indep` (`bell-graph.tex:1417-1453`): `B_2(\overline{K}_m)` is `m`-regular if and only if `m ≥ 3` (`not_isRegularOfDegree_bellGraph_bot_two_of_le_two`, `isRegularOfDegree_bellGraph_bot_two_iff`).
- `thm:tree-reconstruction` (`bell-graph.tex:220-222, 1628-1630`): fails between `K_1` and `K_2` (`exists_bellGraph_tree_iso_not_iso_one_two`), and holds for all equal-order trees (`bellGraph_tree_iso_iff_of_card_eq`) and all nontrivial trees of order `n ≥ 2` (`bellGraph_tree_iso_iff_of_nontrivial`).

## Canonical Upstream Carriers Used

- `SimpleGraph`, `SimpleGraph.Iso` (`≃g`), `SimpleGraph.IsIndContained` (`⊴`), `SimpleGraph.IsTree`,
  `SimpleGraph.IsBipartiteWith`, `SimpleGraph.starGraph`, `SimpleGraph.cycleGraph`,
  `SimpleGraph.pathGraph`, `SimpleGraph.lineGraph`, `SimpleGraph.deleteEdges`,
  `SimpleGraph.Subgraph.IsMatching`, `SimpleGraph.IsUniversal` (from `Mathlib`)
- `Graph` (`Mathlib.Combinatorics.Graph.Simple`) and `Graph.Iso`
  (`TauCeti.Combinatorics.Graph.Isomorphism`), `TauCeti.Combinatorics.SimpleGraph.PathGraph`,
  `TauCeti.Combinatorics.SimpleGraph.CycleGraph`
- `SimpleGraph.lineGraph_iso_iff` (`PaperLib.Combinatorics.LineGraph.Whitney` and `.Krausz`)
- `SimpleGraph.foldedCubeGraph` (`PaperLib.Combinatorics.SimpleGraph.FoldedGraph`) and
  `SimpleGraph.hypercubeGraph` (`PaperLib.Combinatorics.SimpleGraph.HammingGraph`)
- `SimpleGraph.onePointUnionPair` (`PaperLib.Combinatorics.SimpleGraph.OnePointUnion.Basic`)
- `SimpleGraph.diamondGraph` (`PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection`)

## Module Map

- `Papers/arxiv_2512_10177/Defs.lean`: `StablePartition`, `AdjAt`, `bellGraph`, `bellMultigraph`,
  `IsBellRealizable`, `IsBellRealizableFinite`, universal-vertex reductions, `UniversalCoreIso`.
- `Papers/arxiv_2512_10177/DoubleEdgesAndExamples.lean`: doubly realized edge characterization
  (`adjAt_double_edge_decomp`, `eq_or_eq_of_adjAt_three`, `ncard_adjAt_le_two`), asymmetric
  counterexample (`double_edge_asymmetric_counterexample`), and small examples (`K₂`, `K₃`, `C₄`,
  `K₄`, multigraph separation).
- `Papers/arxiv_2512_10177/CliqueClassification.lean`: `IsSClique`, `IsTClique`,
  `IsCyclicTTriangle`, `IsRadialTTriangle`, `IsSplitTTetrahedron`, `IsFusedTTetrahedron`,
  `anchor_uniqueness`, `triangle_realizers`, `triple_vertex`, `fourth_vertex`, and
  `bellGraphBotFin3ThreeIso` (`B_3(\overline{K}_3) ≃g K_5 - e`).
- `Papers/arxiv_2512_10177/CliqueExtension.lean`: `T`-triangle neighbor decomposition
  (`tTriangle_neighbor_parts_decomp`) and non-adjacency of common neighbors
  (`tTriangle_common_neighbors_not_adj`).
- `Papers/arxiv_2512_10177/CliqueTheorem.lean`: 4-clique dichotomy, upper bound `≤ 4` on
  `T`-cliques, and full clique classification (`clique_classification`, `clique_classification_finset`).
- `Papers/arxiv_2512_10177/ForbiddenSubgraphs.lean`: `isEmpty_bellGraph_iso_diamondGraph` (`K₄ - e`),
  `isEmpty_embedding_completeGraph_six_deleteEdges` (`K₆ - e`),
  `not_isIndContained_completeGraph_deleteEdges` (`Kₙ - e` for `n ≥ 6`), and
  `not_isIndContained_k7MinusK22` (`K₇ - K₂,₂`).
- `Papers/arxiv_2512_10177/MatchingGraphs.lean`: `matchingGraph` (`M_k(G)`), `matchingGraphBellGraphIso`
  (`prop:matchings`), `nearPerfectMatching_adj_tfae` (`lem:dist-2`), `matchingGraphCycleIso`,
  `bellGraphComplCycleIso`, and `isBellRealizable_odd_cycle` (`lem:odd-cycles`).
- `Papers/arxiv_2512_10177/EvenCycles.lean`: ear graphs (`earGraph`, `def:ear-graph`),
  `bellGraphComplEarGraphIso`, `isBellRealizable_even_cycle` (`lem:even-cycles`), and
  `isBellRealizable_cycleGraph`.
- `Papers/arxiv_2512_10177/NearPerfectMatchings.lean`: `IsUniquelyUnmatched` and
  `matchingGraphOnePointUnionIso` (`prop:near-perfect-matchings`).
- `Papers/arxiv_2512_10177/TreeSubdivision.lean`: `subdivideAllEdges` (`T_s`),
  `bellGraphComplSubdivideAllEdgesIso` (`cor:tree-subdivision`), and `isBellRealizable_tree`.
- `Papers/arxiv_2512_10177/TreesAndCycles.lean`: `isBellRealizableFinite_tree_or_cycle` and
  `isBellRealizable_tree_or_cycle` (`thm:trees-cycles` / Intro Theorem A).
- `Papers/arxiv_2512_10177/TreeBipartitions.lean`: `treeBipartition`, `treeSmallerPart`,
  `treeLargerPart`, and `natCard_stablePartition_tree` (`|V(B_3(T))| = 2^(n-2)` for `n ≥ 2`).
- `Papers/arxiv_2512_10177/TreeDegrees.lean`: `degree_bellGraph_tree_le` (`lem:max-degree-B3T`),
  `degree_bellGraph_tree_le_sub_one_of_empty_notMem` (`lem:degree-n-implies-bipartition`), and
  `degree_treeBipartition_eq` (`lem:degree-of-bipartition`).
- `Papers/arxiv_2512_10177/TreeStars.lean`: `bellGraphBotTwoIsoFoldedCube` (`ex:Bell-2-color-indep`),
  `bellGraphStarIsoFoldedCube`, regularity thresholds, and star characterization.
- `Papers/arxiv_2512_10177/TreeDegreeClassification.lean`: `degreeSequence`,
  `degree_classification` (`lem:degree-classification`), and isomorphism invariance of tree types.
- `Papers/arxiv_2512_10177/DoubleBrooms.lean`: `doubleBroomGraph`,
  `card_edgeFinset_bellGraph_doubleBroom` (`lem:double-broom-reconstruction`), and
  `doubleBroomGraph_iso_of_bellGraph_iso`.
- `Papers/arxiv_2512_10177/TreeReconstruction.lean`: `exists_common_neighbor_ne_treeBipartition_iff`
  (`lem:generic-tree-reconstruction`), `bellGraph_tree_iso_iff_of_three_le_card_treeSmallerPart`,
  `exists_bellGraph_tree_iso_not_iso_one_two`, `tree_iso_of_card_eq_le_five`,
  `bellGraph_tree_iso_iff_of_card_eq`, and `bellGraph_tree_iso_iff_of_nontrivial`
  (`thm:tree-reconstruction` / Intro Theorem C).
- `Papers/arxiv_2512_10177/MultigraphReconstructionDefs.lean`: `singletonPartition`,
  `IsTotallyDoubled` (`lem:D-max-two`), `areDominatingTwins_of_max_degree_isTotallyDoubled`
  (`lem:pair-dominating-twins-max`), and `exists_bellMultigraph_aut_apply_eq_singletonPartition`
  (`lem:involution-max-degree`).
- `Papers/arxiv_2512_10177/MultigraphReconstruction.lean`: `neighborSingletonIsoLineGraph`
  (`prop:NQ-is-linegraph`), Whitney ambiguity resolution (`lem:distinguish-triangles`), and
  `bellMultigraph_iso_iff_universalCoreIso` (`thm:general-reconstruction-multigraph:intro` / Intro Theorem D).

## Main Paper Statements

| Paper Label | Location (`bell-graph.tex`) | Lean Declaration (`Papers.arxiv_2512_10177.*`) |
| --- | --- | --- |
| `def:stable-partition` | L249–251 | `StablePartition`, `AdjAt`, `bellGraph`, `bellMultigraph` |
| `lem:double_edge`, `rem:double-edge-responsible` | L330–370 | `adjAt_double_edge_decomp`, `ncard_adjAt_le_two`, `double_edge_asymmetric_counterexample` |
| `thm:clique_classification` | L700–709 | `clique_classification`, `clique_classification_cases` |
| `thm:K4-e` | L745–747 | `isEmpty_bellGraph_iso_diamondGraph` |
| `thm:forbidden` | L214–216, L767–769 | `isEmpty_embedding_completeGraph_six_deleteEdges`, `not_isIndContained_completeGraph_deleteEdges` |
| `prop:matchings` | L846–848 | `matchingGraphBellGraphIso` |
| `lem:dist-2` | L863–870 | `nearPerfectMatching_adj_tfae` |
| `lem:odd-cycles` | L884–886 | `matchingGraphCycleIso`, `bellGraphComplCycleIso`, `isBellRealizable_odd_cycle` |
| `lem:even-cycles` | L986–988 | `matchingGraphEarGraphIso`, `bellGraphComplEarGraphIso`, `isBellRealizable_even_cycle` |
| `prop:near-perfect-matchings` | L1220–1226 | `matchingGraphOnePointUnionIso` |
| `cor:tree-subdivision` | L1296–1297 | `bellGraphComplSubdivideAllEdgesIso` |
| `thm:trees-cycles` | L206–208, L1309–1311 | `isBellRealizableFinite_tree_or_cycle`, `isBellRealizable_tree_or_cycle` |
| `lem:degree-classification` | L1383–1390 | `degree_classification` |
| `ex:Bell-2-color-indep` | L1417–1453 | `bellGraphBotTwoIsoFoldedCube`, `isRegularOfDegree_bellGraph_bot_two_iff` |
| `lem:double-broom-reconstruction` | L1507–1512 | `card_edgeFinset_bellGraph_doubleBroom`, `doubleBroomGraph_iso_of_bellGraph_iso` |
| `lem:generic-tree-reconstruction` | L1579–1581 | `exists_common_neighbor_ne_treeBipartition_iff`, `bellGraph_tree_iso_iff_of_three_le_card_treeSmallerPart` |
| `thm:tree-reconstruction` | L220–222, L1628–1630 | `bellGraph_tree_iso_iff_of_card_eq`, `bellGraph_tree_iso_iff_of_nontrivial`, `exists_bellGraph_tree_iso_not_iso_one_two` |
| `lem:D-max-two`, `lem:pair-dominating-twins-max`, `lem:involution-max-degree` | L1659–1734 | `encard_part_le_two_of_isTotallyDoubled`, `areDominatingTwins_of_max_degree_isTotallyDoubled`, `exists_bellMultigraph_aut_apply_eq_singletonPartition` |
| `prop:NQ-is-linegraph` | L1768–1771 | `neighborSingletonIsoLineGraph` |
| `lem:distinguish-triangles` | L1898–1904 | `exists_common_neighbor_ne_singletonPartition_of_triangle`, `eq_singletonPartition_of_common_neighbor_claw` |
| `thm:general-reconstruction-multigraph:intro` | L237–239, L1928–1930 | `bellMultigraph_iso_iff_universalCoreIso` |

## Formalization Notes

Formalizing *Bell coloring graphs: realizability and reconstruction*
(`bell-graph.tex`, `arXiv:2512.10177v1`) identified four minor
statement-level boundary discrepancies where the stated hypotheses omit a symmetry or small-order
side condition. All four are backed by verified counterexamples and sharp repaired theorems under
standard Lean axioms in namespace `Papers.arxiv_2512_10177`.

1. **Symmetry of `P` and `Q` in doubly realized edges (`lem:double_edge`, `bell-graph.tex:330–336`, `arXiv:2512.10177v1`)**
   - *Source claim*: For distinct partitions $P, Q \in \mathcal{P}_k(G)$ with $P \sim_v Q$ and
     $P \sim_w Q$ ($v \neq w$), the lemma writes $P = \{\{v, w\}, \emptyset\} \cup R$ and
     $Q = \{\{v\}, \{w\}\} \cup R$.
   - *Discrepancy*: The hypothesis $P \sim_v Q \wedge P \sim_w Q$ is symmetric in $P$ and $Q$, so
     their roles can be reversed. Remark `rem:double-edge-responsible` (`bell-graph.tex:361–370`)
     explicitly inserts "up to relabeling of parts" (meaning swapping $P$ and $Q$).
   - *Counterexample*: `Papers.arxiv_2512_10177.double_edge_asymmetric_counterexample`
     (`Papers/arxiv_2512_10177/DoubleEdgesAndExamples.lean`), with $G = \overline{K}_2$,
     $P = \{\{0\}, \{1\}\}$, and $Q = \{\{0, 1\}, \emptyset\}$ satisfying $P \sim_0 Q$ and
     $P \sim_1 Q$ while $\emptyset \notin P$.
   - *Sharp repair*: Allow swapping $P$ and $Q$ in the disjunctive characterization, proved in
     `Papers.arxiv_2512_10177.adjAt_double_edge_decomp` and
     `Papers.arxiv_2512_10177.adjAt_and_adjAt_iff_decomp`.

2. **Small-order boundary `k = 1` in odd-cycle realization (`lem:odd-cycles`, `bell-graph.tex:884–886`, `arXiv:2512.10177v1`)**
   - *Source claim*: Asserts $\mathcal{B}_{k+1}(\overline{C_{2k+1}}) \cong \mathcal{M}_k(C_{2k+1}) \cong C_{2k+1}$
     for every $k \ge 1$.
   - *Discrepancy*: At $k = 1$, $C_3 \cong K_3$ contains a triangle, so Proposition `prop:matchings`
     (which requires triangle-freeness) does not apply. In fact, $\overline{C_3} = \overline{K}_3$,
     whose Bell $2$-coloring graph is $K_4$ rather than $C_3$.
   - *Counterexample*: `Papers.arxiv_2512_10177.bellGraphComplCycleThreeIsoK4` and
     `Papers.arxiv_2512_10177.isEmpty_bellGraphComplCycleThreeIsoCycleThree`
     (`Papers/arxiv_2512_10177/MatchingGraphs.lean`).
   - *Sharp repair*: $\mathcal{M}_k(C_{2k+1}) \cong C_{2k+1}$ holds for all $k \ge 1$
     (`Papers.arxiv_2512_10177.matchingGraphCycleIso`), and
     $\mathcal{B}_{k+1}(\overline{C_{2k+1}}) \cong C_{2k+1}$ holds sharply for all $k \ge 2$
     (`Papers.arxiv_2512_10177.bellGraphComplCycleIso`). The $k = 1$ case $C_3$ is still
     realizable as $\mathcal{B}_3(K_3 \sqcup K_1) \cong K_3 \cong C_3$ (`ex:K3`), so every odd
     cycle ($k \ge 1$) is Bell-realizable (`Papers.arxiv_2512_10177.isBellRealizable_odd_cycle`).

3. **Degree regularity threshold for $\mathcal{B}_2(\overline{K}_m)$ (`ex:Bell-2-color-indep`, `bell-graph.tex:1417–1453`, `arXiv:2512.10177v1`)**
   - *Source claim*: States for every $m \ge 1$ that $\mathcal{B}_2(\overline{K}_m)$ is obtained
     from the hypercube $Q_{m-1}$ by adding edges between antipodal vertices and is $m$-regular.
   - *Discrepancy*: For $m = 1$, $Q_0$ has a single vertex with no antipodal partner, so
     $\mathcal{B}_2(\overline{K}_1)$ is $0$-regular. For $m = 2$, $Q_1 \cong K_2$ already contains
     the edge between its two antipodal vertices, so adding it creates no new simple edge and
     $\mathcal{B}_2(\overline{K}_2) \cong K_2$ is $1$-regular (not $2$-regular).
   - *Counterexamples*: `Papers.arxiv_2512_10177.ncard_neighborSet_bellGraph_bot_one_two`,
     `Papers.arxiv_2512_10177.ncard_neighborSet_bellGraph_bot_two_two`, and
     `Papers.arxiv_2512_10177.not_isRegularOfDegree_bellGraph_bot_two_of_le_two`
     (`Papers/arxiv_2512_10177/TreeStars.lean`).
   - *Sharp repair*: $\mathcal{B}_2(\overline{K}_m)$ is isomorphic to the folded hypercube
     `foldedCubeGraph m` for all $m \ge 1$ (`Papers.arxiv_2512_10177.bellGraphBotTwoIsoFoldedCube`),
     is $(m - 1)$-regular for $1 \le m \le 2$ (`isRegularOfDegree_bellGraph_bot_two_of_le_two`), and
     is $m$-regular if and only if $m \ge 3$ (`Papers.arxiv_2512_10177.isRegularOfDegree_bellGraph_bot_two_iff`).
     Accordingly, star Bell $3$-coloring graphs $\mathcal{B}_3(K_{1, n-1})$ are $(n - 1)$-regular
     for $n \ge 4$ (`isRegularOfDegree_bellGraph_star`).

4. **Small-order exception `K₁` vs `K₂` in tree reconstruction (`thm:tree-reconstruction`, `bell-graph.tex:220–222, 1317, 1628–1630`, `arXiv:2512.10177v1`)**
   - *Source claim*: States $\mathcal{B}_3(T_1) \cong \mathcal{B}_3(T_2) \iff T_1 \cong T_2$ for
     all finite trees $T_1, T_2$, using $|\mathcal{B}_3(T)| = 2^{n-2}$ (cited as holding for
     trees of order $n$) to equate $|V(T_1)|$ and $|V(T_2)|$.
   - *Discrepancy*: For a $1$-vertex tree $K_1$, $\mathcal{B}_3(K_1)$ has one vertex
     $\{V(K_1), \emptyset, \emptyset\}$, matching $\mathcal{B}_3(K_2)$ (one vertex
     $\{\{v_1\}, \{v_2\}, \emptyset\}$), so $\mathcal{B}_3(K_1) \cong K_1 \cong \mathcal{B}_3(K_2)$
     even though $K_1 \not\cong K_2$. (The formula $|V(\mathcal{B}_3(T))| = 2^{n-2}$ holds for
     $n \ge 2$, whereas $|V(\mathcal{B}_3(K_1))| = 1 = 2^0$.)
   - *Counterexample*: `Papers.arxiv_2512_10177.exists_bellGraph_tree_iso_not_iso_one_two`
     (`Papers/arxiv_2512_10177/TreeReconstruction.lean`), plus
     `natCard_stablePartition_tree_of_card_eq_one` vs `natCard_stablePartition_tree`
     (`Papers/arxiv_2512_10177/TreeBipartitions.lean`).
   - *Sharp repair*: Both exact sharpenings hold unconditionally and are proved in
     `Papers/arxiv_2512_10177/TreeReconstruction.lean`: for all finite trees of equal order ($n \ge 1$)
     via `Papers.arxiv_2512_10177.bellGraph_tree_iso_iff_of_card_eq` (including explicit small-order
     reconstruction `tree_iso_of_card_eq_le_five` for $n \le 5$), and for all nontrivial finite
     trees ($n \ge 2$) via `Papers.arxiv_2512_10177.bellGraph_tree_iso_iff_of_nontrivial`.
