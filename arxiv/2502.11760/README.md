# An Edge Labeling of Graphs from Rado's Partition Regularity Condition (`arXiv:2502.11760v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, observations, theorems, and
corollaries of Arun J Manattu and Aparna Lakshmanan S, *"An Edge Labeling of Graphs from Rado's
Partition Regularity Condition"* (`arXiv:2502.11760v1`, `math.CO`, 17 Feb 2025), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems
or conditional hypotheses.

## Formalization Notes

**Source**: Arun J Manattu, Aparna Lakshmanan S, *"An edge labeling of graphs from Rados partition regularity condition"*, `arXiv:2502.11760v1` (`math.CO`, 17 Feb 2025).

### Statement Discrepancies and Adjusted formulations

#### 1. Perfect Ternary Tree at Depth $r = 1$ (`An_Edge_Labeling_arxiv.tex:435-437`)

- **Compiled statement** (Section 6, Theorem 6.3, lines 435–437):
  > *"The perfect ternary trees $T_{r,3}$ are AR-graphs, for every $r \in \mathbb{N}$."*
- **Discussion**: Under the paper's definition of the perfect $t$-ary tree $T_{r,t}$ of depth $r$ (`An_Edge_Labeling_arxiv.tex:381`), $T_{1,3}$ consists of a single root vertex of depth $0$ adjacent to three leaf vertices of depth $1$, so $T_{1,3}$ is isomorphic to the star graph $K_{1,3}$ with $m = 3$ edges all incident on the root. Any bijection $f : E(T_{1,3}) \to \{1, 2, 3\}$ assigns the set $\{1, 2, 3\}$ of incident edge labels to the root, where the subset sums of $\{1, 2\}$ and $\{3\}$ coincide ($1 + 2 = 3$). Consistent with the paper's own observation in Section 7 (`An_Edge_Labeling_arxiv.tex:484`) that stars $K_{1,n}$ with $n > 2$ are not AR-graphs, and with the proof of Theorem 6.3 (`An_Edge_Labeling_arxiv.tex:440-442`, which also contains the minor typo `$T_{r,2}$` for `$T_{2,3}$`) constructing explicit labelings for depths $r \ge 2$ starting from $r = 3$, $T_{1,3}$ is not an AR-graph, whereas $T_{r,3}$ is an AR-graph for every $r \ge 2$ (as well as the trivial $0$-edge tree $r = 0$).
- **Formalization**:
  - Compiling counterexample for $r = 1$: `Papers.arxiv_2502_11760.not_isARGraph_perfectTree_one_three` in `Papers/arxiv_2502_11760/TernaryTrees.lean` (`¬ IsARGraph (perfectTree 1 3)`).
  - Sharp amended theorem: `Papers.arxiv_2502_11760.isARGraph_perfectTree_three` (`2 ≤ r → IsARGraph (perfectTree r 3)`) and `Papers.arxiv_2502_11760.isARGraph_perfectTree_three_iff` (`IsARGraph (perfectTree r 3) ↔ r ≠ 1`) in `Papers/arxiv_2502_11760/TernaryTrees.lean`.

#### 2. Generalized Glued Ternary Tree at $(r, n) = (1, 1)$ (`An_Edge_Labeling_arxiv.tex:450-452`)

- **Compiled statement** (Section 6, Theorem 6.4, lines 450–452):
  > *"The generalized glued ternary trees $GT_{r,3}^{(n)}$ are AR-graphs, for $n \leq 4$."*
- **Discussion**: In Section 6 (`An_Edge_Labeling_arxiv.tex:382`), generalized glued $t$-ary trees $GT_{r,t}^{(n)}$ of depth $r \ge 1$ are introduced as the result of gluing $n \ge 2$ copies of $T_{r,t}$ along their leaves (and the proof at lines 455–458 explicitly treats $GT_{1,3}^{(4)}$, $GT_{1,3}^{(3)}$, and $GT_{1,3}^{(2)}$). If the degenerate single-copy case $n = 1$ is included in $1 \le n \le 4$, then at depth $r = 1$ the graph $GT_{1,3}^{(1)}$ is isomorphic to $T_{1,3} \cong K_{1,3}$ and is therefore not an AR-graph, whereas $GT_{r,3}^{(n)}$ is an AR-graph for all $r \ge 1$ and $2 \le n \le 4$, and also for $n = 1$ whenever $r \ge 2$ (as well as the trivial $0$-edge cases $r = 0$ or $n = 0$).
- **Formalization**:
  - Compiling counterexample for $(r, n) = (1, 1)$: `Papers.arxiv_2502_11760.not_isARGraph_gluedTree_one_three_one` in `Papers/arxiv_2502_11760/GluedTernaryTrees.lean` (`¬ IsARGraph (gluedTree 1 3 1)`).
  - Sharp amended theorems: `Papers.arxiv_2502_11760.isARGraph_gluedTree_three` (`1 ≤ r → 2 ≤ n → n ≤ 4 → IsARGraph (gluedTree r 3 n)`) and `Papers.arxiv_2502_11760.isARGraph_gluedTree_three_of_ne_one_one` (`n ≤ 4 → ¬ (r = 1 ∧ n = 1) → IsARGraph (gluedTree r 3 n)`) in `Papers/arxiv_2502_11760/GluedTernaryTrees.lean`.

## Source & Attribution

- **Title**: *An Edge Labeling of Graphs from Rado's Partition Regularity Condition*
- **Author(s)**: Arun J Manattu, Aparna Lakshmanan S
- **Copyright**: Copyright © 2025 Arun J Manattu, Aparna Lakshmanan S (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.11760 (`arXiv:2502.11760v1`); arXiv `math.CO` (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

- **Axiomatic foundation**: Verified under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`) with no external pillars or unproved assumptions.
- **Canonical carriers**: Formulated on `SimpleGraph V`, `SimpleGraph.EdgeLabeling`,
  `SimpleGraph.pathGraph`, `SimpleGraph.cycleGraph`, `SimpleGraph.boxProd`,
  `SimpleGraph.completeGraph`, `SimpleGraph.completeBipartiteGraph`, `SimpleGraph.IsRegularOfDegree`,
  `SimpleGraph.IsHamiltonian`, `SimpleGraph.Walk.IsCycle`, `SimpleGraph.sierpinskiGraph`, and
  `SimpleGraph.perfectBinaryTree`.
- **Source figures and base-case constructions**: All twelve `.png` figure files referenced by
  `An_Edge_Labeling_arxiv.tex` are present in the source archive (`Binary_tree.png`
  and `Glued_binary_tree.png` differ in letter casing from `\includegraphics` in the LaTeX source,
  and `Binary_tree.png` draws depth-$4$ $T_{4,2}$ despite its caption `$T_{3,2}$`). The finite
  base-case edge labelings are realized as follows:
  - $K_4$ and the two order-$6$ cubic graphs (`K4.png`, `cubic_graphs.png`): proved to be AR-graphs
    non-constructively in `CubicGraphs.lean` (`isARGraph_completeGraph_four`,
    `isARGraph_of_isCubic_of_card_le_six`) via Dirac's theorem, vertex-disjoint cycle partitions,
    and Hall's matching theorem.
  - $S(2,3)$ and $S(3,3)$: `SierpinskiGraphs.lean` constructs a modified base labeling
    `sierpinskiWeightTwo` on $S(2,3)$ (blocks `{1,2,5}`, `{6,3,7}`, `{4,8,9}` and bridges
    `10,11,12`) so the consecutive corner-pair induction invariant holds for all $n \ge 2$, and
    uses distinct bridge labels `{37,38,39}` at $S(3,3)$ (whereas `S_3,3_.png` uses `{1,2,3}`,
    `{4,5,6}`, `{7,8,9}` and repeats `38` on two bridges).
  - $K_{2,3}$: `BinaryTrees.lean` constructs an explicit AR-labeling `k23Weight` (incident edge-label
    partition `{1,3,6}` / `{2,4,5}`) rather than the `{1,2,4}` / `{3,5,6}` assignment in
    `K23_and_K24.png`.
  - $S_2$, $S_3$, $K_{2,4}$, $T_{3,3}$, $GT(3,2)$, $GT(2,3)$, and $GT_{1,3}^{(n)}$ for
    $2 \le n \le 4$: verified directly via explicit edge labelings matching the source figures.
- **Statement discrepancies (`## Formalization Notes`)**: In Section 6, the perfect ternary tree $T_{1,3}$ at
  depth $r = 1$ (and single-copy glued tree $GT_{1,3}^{(1)}$) is isomorphic to the star $K_{1,3}$,
  which is not an AR-graph (`not_isARGraph_perfectTree_one_three` in `TernaryTrees.lean`,
  `not_isARGraph_gluedTree_one_three_one` in `GluedTernaryTrees.lean`). Sharp characterizations
  (`r ≠ 1` for $T_{r,3}$ and `¬ (r = 1 ∧ n = 1)` for $GT_{r,3}^{(n)}$ with $n \le 4$) are proved
  in `TernaryTrees.lean` and `GluedTernaryTrees.lean`; see `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2502_11760.lean` — Top-level umbrella re-exporting all formalization modules.
- `Papers/arxiv_2502_11760/Defs.lean` — Section 1.1 & Section 7 core predicates and invariants:
  `DistinctSubsetSums`, `IsARVertex`, `IsARLabeling`, `IsARLabelingWithBound`, `IsARGraph`, graph
  isomorphism invariance (`IsARGraph.of_iso`), and the AR-index `arIndex`.
- `Papers/arxiv_2502_11760/BasicResults.lean` — Section 2 AR-vertex criteria and independent-edge
  assignment lemmas: degree-$\le 2$, three odd labels, general degree-$3$ and three-term AP
  criteria, independent-edge labelings avoiding vertex labels of multiplicity at most $2$ for
  $k = 4$ and $k \ge 4$, shift invariance for $|A| \le 4$, parity extension, at-most-$10$ forbidden
  fourth values (`forbiddenFourthValues`) with degree-$4$ corollaries, and super-sum extension.
- `Papers/arxiv_2502_11760/InfiniteClasses.lean` — Section 3 infinite families of AR-graphs:
  graphs of maximum degree at most $2$ (paths and cycles), attaching a path to a cycle, attaching a
  path to a pendant vertex or a path of length $\ge 2$ to a degree-$2$ vertex of an AR-graph,
  attaching paths of positive length to every vertex of a cycle, and prisms $C_n \square K_2$.
- `Papers/arxiv_2502_11760/CubicGraphs.lean` — Section 4 cubic and subcubic cycle-partitioned
  AR-graphs: cubic edge count and odd-label bound `3n - 1`, `HasCycleVertexPartition`, $K_4$ and
  order-$\le 6$ cubic graphs, Hamiltonian cubic graphs, cubic cycle-partitioned graphs, and graphs
  with $\Delta(G) \le 3$ admitting a vertex-disjoint cycle partition.
- `Papers/arxiv_2502_11760/SierpinskiGraphs.lean` — Section 5 explicit recursive AR-labelings for
  all Sierpiński graphs $S(n, 3)$ and all Sierpiński gasket graphs $S_n$ ($n \ge 1$).
- `Papers/arxiv_2502_11760/PerfectTrees.lean` — Section 6 shared $t$-ary tree and $n$-copy
  generalized glued $t$-ary tree definitions (`perfectTree`, `gluedTree`), base-$t$ word indexing,
  edge bijections, exact edge counts, incident-label formulas, and canonical graph isomorphisms to
  `SimpleGraph.perfectBinaryTree` and `SimpleGraph.completeBipartiteGraph`.
- `Papers/arxiv_2502_11760/BinaryTrees.lean` — Section 6 AR-graph theorems for all perfect binary
  trees $T_{r,2}$ (and `SimpleGraph.perfectBinaryTree r`), complete bipartite graphs $K_{2,3}$ and
  $K_{2,4}$, and all generalized glued binary trees $GT_{r,2}^{(n)}$ for $n \le 4$.
- `Papers/arxiv_2502_11760/TernaryTrees.lean` — Section 6 sharp AR-graph characterization and
  $K_{1,3}$ counterexample for perfect ternary trees $T_{r,3}$, together with shared `Sym2`
  ternary-tree labeling infrastructure.
- `Papers/arxiv_2502_11760/GluedTernaryTrees.lean` — Section 6 sharp AR-graph characterization and
  $K_{1,3}$ counterexample for generalized glued ternary trees $GT_{r,3}^{(n)}$ ($n \le 4$).
- `Papers/arxiv_2502_11760/Concluding.lean` — Section 7 universal existence of AR-labelings via
  powers of two, attainment and sharp bounds $m(G) \le \mathrm{ARI}(G) \le 2^{m - 1}$ for `arIndex`,
  characterization $\mathrm{ARI}(G) = m(G)$ of AR-graphs, and non-AR star graphs $K_{1,n}$ ($n > 2$).
