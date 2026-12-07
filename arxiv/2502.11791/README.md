# Forbidden configurations and dominating bicliques in undirected 2-quasi best match graphs

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Annachiara Korchmaros and Peter F. Stadler, *Forbidden configurations and dominating bicliques in undirected 2-quasi best match graphs* (`arXiv:2502.11791`, preprint dated `2025-12-05`), imported via [`Papers.arxiv_2502_11791`](Papers/arxiv_2502_11791/). All paper-local definitions, theorems, and instances reside inside `namespace Papers.arxiv_2502_11791`.

## Formalization Notes

All references below are to the compiled LaTeX source `arxiv.tex` (before `\end{document}`) of Annachiara Korchmaros and Peter F. Stadler, *Forbidden configurations and dominating bicliques in undirected 2-quasi best match graphs* (`arXiv:2502.11791`, preprint dated `2025-12-05`). Every discrepancy is backed by a compiling Lean 4 counterexample in [`Errata.lean`](Papers/arxiv_2502_11791/Errata.lean) on canonical `Digraph` and `SimpleGraph` carriers satisfying all standing assumptions of the paper, together with a proved amended formulation.

---

### 1. Proposition 1.1 (`\label{pro23112025}`, `arxiv.tex` L124–125): Printed `(N1)` Condition

- **Source statement**: Condition `(N1)` in Proposition 1.1 reads "$u \notin N^+(v),\, u \notin N^+(v)$ implies $N^+(u) \cap N^+(N^+(v)) = N^+(v) \cap N^+(N^+(u)) = \emptyset$."
- **Note**: The premise duplicates $u \notin N^+(v)$ where symmetric non-adjacency ($u \notin N^+(v)$ and $v \notin N^+(u)$) is intended, as stated immediately afterward on L135 ("$u, v$ are independent"). Under the literal duplicated condition, a one-way arc $u \to v$ with $v \not\to u$ is permitted while still requiring disjointness.
- **Lean counterexample**: `prop11_printed_n1_counterexample` (`Errata.lean`) proves that the canonical `2qBMG` `p4QBMG 0` (`1 → 0, 2 → 1, 2 → 3` on `Fin 4`) provides a counterexample to the duplicated premise at `u = 2, v = 1`: `2 ≠ 1` and `2 ∉ N^+(1)`, yet `0 ∈ N^+(1) ∩ N^+(N^+(2))`.
- **Amended formalization**: `IsN1Free` (`GraphPrelims.lean`) and `isColoredQBMG_iff_n1_n2_n3` (`QuasiBestMatch.lean`) formalize `(N1)` with the symmetric independence condition `¬ D.Adj u v ∧ ¬ D.Adj v u`.

---

### 2. Proposition 3.8 & Figure `fig:c4`(a) (`\label{thm:C4-cases}`, `arxiv.tex` L557–643, L680–683): Incomplete and Redundant `C_4` Diagrams

- **Source statement**: Proposition 3.8 states that the ten graphs in Figure 3(a) are the exact non-isomorphic `2qBMG`s on four vertices with underlying undirected graph `C_4`. The caption specifies that dashed edges in (a) are optional and taken one at a time in the middle-right panels (Panels 2 and 3) or in pairs (north-east, north-west, east-west) in the left panel (Panel 1).
- **Note**:
  1. Under vertex identification `0 = a, 1 = b, 2 = d, 3 = c`, every panel of Figure 3(a) already contains a directed `2`-step path $x \to y \to z$ among its required black arcs. Consequently, no choice of panel and no subset of optional dashed edges produces the valid `2qBMG` `c4QBMG 4` (`1 → 0, 1 → 2, 3 → 0, 3 → 2`), which has no directed `2`-step path.
  2. Several panels with valid dashed-edge choices produce duplicate isomorphism types across panels (for instance, Panel 1 base and Panel 3 base are both isomorphic to `c4QBMG 0`, while Panel 2 + North and Panel 3 + North are both isomorphic to `c4QBMG 3`). Under the caption's dashed-edge rule, Panels 1–4 yield `4 + 3 + 3 + 1 = 11` drawings (with duplicates) and still miss `c4QBMG 4`; taking arbitrary subsets of dashed edges produces non-`2qBMG`s violating `(N2)` when both dashed edges are taken in Panel 2 or all three are taken in Panel 1.
- **Lean counterexample**: `c4QBMG_four_not_iso_figC4Panel` and `figC4Panel_isomorphisms_and_non2qbmg` (`Errata.lean`), modeling all four TikZ panels via `figC4PanelDigraph`.
- **Amended formalization**: `c4QBMG` (`SmallGraphs.lean`) gives the complete list of `10` pairwise non-isomorphic `2qBMG`s on `cycleGraph 4`, with `c4QBMG_not_iso_of_ne` and `existsUnique_iso_c4QBMG_of_isTwoQBMG_cycleGraph_four` / `existsUnique_iso_c4QBMG_of_iso` establishing exact classification up to isomorphism.

---

### 3. Theorem 4.1, Theorem 4.3, and Corollary 4.5 (`\label{cor:consistent_orientation}`, `arxiv.tex` L695–740): Missing Connectedness and Nontriviality Hypotheses

- **Source statements**: Theorems 4.1 and 4.3 and Corollary 4.5 state the existence of a dominating biclique $K$ (and a $K \oplus S$ partition) for arbitrary `2qBMG`s (resp., those admitting a consistent orientation or satisfying `(*)`), without assuming connectedness or having at least two vertices (equivalently at least one edge when connected).
- **Note**:
  1. A disconnected `2qBMG` need not admit a $K \oplus S$ partition or any dominating biclique, even when non-degenerate (no isolated vertices). Any biclique lies inside a single connected component, so its complement contains an edge in another component and cannot be a stable set, nor can a biclique in one component dominate vertices in another component.
  2. On a connected `1`-vertex graph `K_1`, there are no edges and therefore no nonempty-parts biclique $K$ ($K_{p,q}$ with $p, q \ge 1$; note `K_1` is a degenerate `K ⊕ S` graph because its sole vertex is isolated).
- **Lean counterexamples**:
  - `twoK2Digraph_counterexample` (`Errata.lean`) verifies that `twoK2Digraph` (`K_2 ⊔ K_2` on `Fin 4` with arcs `0 → 1, 2 → 3`) is a non-degenerate `2qBMG` satisfying `(*)` and admitting a consistent orientation (itself), yet fails `IsKPlusSGraph` and admits no dominating biclique.
  - `singleton_bot_counterexample` (`Errata.lean`) verifies that `(⊥ : Digraph Unit)` (`K_1`) is a connected `2qBMG` satisfying `(*)` and admitting a consistent orientation (itself), yet admits no dominating biclique.
- **Amended formalization**: `StructuralDecomp.lean` adds connectedness and `Nontrivial V` to Theorem 4.1 (`IsTwoQBMG.hasBicliqueStablePartition_of_connected_nontrivial`, `isUnTwoQBMG_hasBicliqueStablePartition_of_connected_nontrivial`), Theorem 4.3 (`exists_isAcyclic_dominatingBiclique_of_isConsistentOrientation`), and Corollary 4.5 (`exists_consistent_acyclic_dominatingBiclique_of_hasDisjointSymmetricPairs`), and establishes the component-wise $K \oplus S$ decomposition for arbitrary finite `un2qBMG`s (`IsUnTwoQBMG.forall_component_isKPlusSGraph`).

---

### 4. Proof of Theorem 4.3 (`\label{thm:odd-even}`, `arxiv.tex` L720): General Orientations of Bi-Transitive Bipartite Digraphs Need Not Be Acyclic

- **Source proof step**: Line 720 asserts (citing Korchmaros 2021, Theorem 4) that "every (possible) orientation of a bi-transitive bipartite digraph is acyclic-oriented," concluding that $\overrightarrow{\Gamma}$ is acyclic.
- **Note**: Without the consistency assumption, a bi-transitive bipartite digraph (and even a connected `2qBMG`) can admit a cyclic orientation. For example, orienting the complete bipartite $K_{2,2}$ cyclically preserves bi-transitivity of the original symmetric digraph while creating a directed $4$-cycle.
- **Lean counterexample**: `proof_thm43_cyclic_orientation_counterexample` (`Errata.lean`) verifies that `c4QBMG 9` (`K_{2,2}`) is a bi-transitive bipartite `2qBMG` admitting the orientation `c4CyclicOrientation` (`0 → 1 → 2 → 3 → 0`), which is cyclic.
- **Amended proof**: `isAcyclic_of_isConsistentOrientation_of_isBiTransitive_of_isBipartite` (`StructuralDecomp.lean`) proves directly that every **consistent** orientation of a bi-transitive bipartite digraph is acyclic (because any directed $4$-cycle in an orientation $\Gamma$ of a bi-transitive digraph forces opposite cycle vertices to be digraph twins in $D$, contradicting consistency), yielding the full repaired proof of Theorem 4.3.

---

### 5. Lemma 4.4 and Corollary 4.5 (`\label{cor:consistent_orientation}`, `arxiv.tex` L723–740): Condition `(*)` Alone Does Not Guarantee a Consistent Orientation

- **Source statements and proof**: Lemma 4.4 asserts that every `2qBMG` $\overrightarrow{G}$ satisfying condition `(*)` (no two pairs of symmetric edges share a vertex) admits a consistent orientation, reasoning on line 732 (citing Korchmaros 2021, Lemma 2.2) that if some orientation is not consistent then two pairs of symmetric edges must share a vertex. Corollary 4.5 inherits this conclusion.
- **Note**:
  1. Condition `(*)` guarantees that every orientation preserves vertex equivalence in the forward direction (`D.SameNeighbor u v → Γ.SameNeighbor u v`, formalized in `sameNeighbor_imp_of_hasDisjointSymmetricPairs`), but does not prevent non-equivalent vertices of $D$ from acquiring identical neighborhoods in $\Gamma$. Even with only a single pair of symmetric edges, orienting that symmetric pair can equate two vertices that already had the same underlying undirected neighborhood in $G$ but differed in the orientation of an edge on that symmetric pair.
  2. Consequently, both the proof assertion (L732) and the statements of Lemma 4.4 and Corollary 4.5 fail as stated, even within the subclass of connected, color-sink-free `2-BMG`s satisfying `(*)`.
- **Lean counterexamples**:
  - `proof_lem44_nonconsistent_orientation_counterexample` (`Errata.lean`): `d3Digraph` (`0 ↔ 1, 2 → 1` on `Fin 3`) is a connected, color-sink-free `2-BMG` satisfying `(*)` (a single symmetric pair `{0, 1}`), yet its orientation `d3NonConsOrientation` (`0 → 1, 2 → 1`) equates non-twins `0` and `2`, giving a counterexample to the L732 claim.
  - `lem44_cor45_fin4_no_consistent_orientation` (`Errata.lean`): `d4Digraph` (`0 ↔ 1, 2 → 1, 1 → 3` on `Fin 4`) is a connected non-degenerate `2qBMG` satisfying `(*)` that admits zero consistent orientations (`0 → 1` equates `0` and `2`; `1 → 0` equates `0` and `3`).
  - `d7Digraph_isBMG` and `lem44_cor45_fin7_bmg_no_consistent_orientation` (`Errata.lean`): `d7Digraph` on `Fin 7` is a connected, color-sink-free `2-BMG` (realized explicitly by the `12`-vertex rooted phylogenetic tree `d7Tree`) satisfying `(*)` (its two symmetric pairs `{0, 1}` and `{5, 6}` are vertex-disjoint), yet admits zero consistent orientations (`0 → 1` equates `0` and `2`; `1 → 0` equates `0` and `3`).
- **Amended formalization**: `StructuralDecomp.lean` characterizes consistency under `(*)` (`isConsistentOrientation_iff_of_hasDisjointSymmetricPairs`) and repairs Lemma 4.4 (`exists_isConsistentOrientation_of_hasDisjointSymmetricPairs`) and Corollary 4.5 (`exists_consistent_acyclic_dominatingBiclique_of_hasDisjointSymmetricPairs`) by adding the sufficient undirected-twin compatibility hypothesis that undirected twins in `D.toSimpleGraphInclusive` are already digraph twins in `D` (showing under this condition that every orientation of `D` is consistent).

## Source & Attribution

- **Title**: *Forbidden configurations and dominating bicliques in undirected 2-quasi best match graphs*
- **Author(s)**: Annachiara Korchmaros, Peter F. Stadler
- **Copyright**: Copyright © 2025 Annachiara Korchmaros, Peter F. Stadler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.11791 (`arXiv:2502.11791v3`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Cited results**: Cited background theorems used in the paper — including Proposition 1.1 (laminar cluster tree construction for `(N1)`–`(N3)`), Takaoka's Lemma 7 for finite connected nontrivial `(P_6, C_6)`-free bipartite graphs, and acyclicity of bi-transitive bitournaments and consistently oriented bi-transitive bipartite digraphs — are proved unconditionally from first principles rather than assumed.
- **Source clarifications & repairs**: Five statements, figure claims, or proof steps in `arXiv:2502.11791` (preprint dated `2025-12-05`) require corrected premises or corrected case lists under the paper's definitions: the printed `(N1)` typo in Proposition 1.1, the missing 10th `C_4` diagram (`c4QBMG 4`) and duplicates/invalid dashed combinations in Figure 3(a) (Proposition 3.8), connectedness and nontriviality (`Nontrivial V`) in Theorem 4.1, Theorem 4.3, and Corollary 4.5, the consistency condition in the proof of Theorem 4.3, and an undirected-twin compatibility hypothesis in Lemma 4.4 and Corollary 4.5. All five are verified with compiling counterexamples in [`Errata.lean`](Papers/arxiv_2502_11791/Errata.lean) and documented in `## Formalization Notes`; all amended versions are proved in [`GraphPrelims.lean`](Papers/arxiv_2502_11791/GraphPrelims.lean), [`SmallGraphs.lean`](Papers/arxiv_2502_11791/SmallGraphs.lean), and [`StructuralDecomp.lean`](Papers/arxiv_2502_11791/StructuralDecomp.lean).
- **Rooted leaf convention**: Section 2 introduces a leaf as a degree-`1` vertex and a phylogenetic tree as a rooted tree whose every vertex is either a leaf or has at least two children. On a `1`-vertex tree, the sole vertex has `0` children and undirected degree `0`; the formalization uses the rooted zero-children leaf predicate `hT.IsLeaf ρ w` (`PhylogeneticTrees.lean`) and proves equivalence with `T.degree w = 1` whenever the tree has at least two vertices (`IsRootedPhylogeneticTree.isLeaf_iff_degree_eq_one`).

## Source-to-Module Map

| Source section / label | Lean module | Main formalized results |
|:--- |:--- |:--- |
| Section 1–2 (`pro23112025`, `sec:background`) | [`GraphPrelims.lean`](Papers/arxiv_2502_11791/GraphPrelims.lean) | `IsPathFree`, `IsCycleFree`, `IsChordalBipartite`, `IsBicliqueSet`, `HasBicliqueStablePartition`, `IsKPlusSGraph`, `IsDominatingBiclique`, `IsProperTwoColoring`, `HasN1Config`, `IsN1Free`, `IsBiTransitive`, `HasNestedOutNeighbors`, `IsDigraphOrientation`, `IsConsistentOrientation`, `HasDisjointSymmetricPairs`, `IsBitournament`, `IsBiTransitive.isAcyclic_of_isOriented_isBipartite`, `IsBitournament.isAcyclic` |
| Section 1–2 (`sec:background`, Def. 2.1, `pro23112025` fwd) | [`PhylogeneticTrees.lean`](Papers/arxiv_2502_11791/PhylogeneticTrees.lean) | `treeLe`, `IsRootedPhylogeneticTree` (and `isLeaf_iff_degree_eq_one`), `treeLca`, `treeLcaPair`, `IsTruncationMap`, `IsBestMatch`, `IsQuasiBestMatch`, `qBMG`, `IsColoredQBMG`, `IsBMG`, `IsTwoQBMG`, `IsUnTwoQBMG`, `n1_n2_n3_of_isColoredQBMG` |
| Proposition 1.1 (`pro23112025`), Proposition 3.1 (`prop:un2qbmg_hereditary`) | [`QuasiBestMatch.lean`](Papers/arxiv_2502_11791/QuasiBestMatch.lean) | `isColoredQBMG_iff_n1_n2_n3`, `isTwoQBMG_iff`, `isTwoQBMG_iff_loopless_bipartite`, `isUnTwoQBMG_iff_exists_digraph`, `IsTwoQBMG.induce`, `IsUnTwoQBMG.induce`, isomorphism transport, `exists_fin_three_n1_n2_n3_not_isTwoQBMG` |
| Section 3 (`thm:P6free`, `cor:chordal_bip`, `thm:extra_forbidden`, `cor:strictly_P6_C6`, `fig:sunlet4+`) | [`ForbiddenSubgraphs.lean`](Papers/arxiv_2502_11791/ForbiddenSubgraphs.lean) | `isPathFree_six_of_isUnTwoQBMG`, `isCycleFree_six_of_isUnTwoQBMG`, `isCycleFree_of_six_le_of_isUnTwoQBMG`, `isChordalBipartite_of_isUnTwoQBMG`, `sunletFourGraph`, `not_isUnTwoQBMG_sunletFourGraph`, `isSunletFourFree_of_isUnTwoQBMG`, `exists_isChordalBipartite_isPathFree_six_not_isUnTwoQBMG` |
| Section 3 (`prop:P5`, `thm:P4-cases`, `thm:C4-cases`, `fig:p5`, `fig:c4`) | [`SmallGraphs.lean`](Papers/arxiv_2502_11791/SmallGraphs.lean) | `p4QBMG` (`Fin 4`), `c4QBMG` (`Fin 10`), `p5QBMG` (`Fin 6`), pairwise non-isomorphism (`*_not_iso_of_ne`), exact unique classifications `existsUnique_iso_{p4,c4,p5}QBMG_of_*` |
| Section 4 (`thm:connected-typeA`, `prop:delta_bmg`, `thm:odd-even`, `lem:consistent_orientation`, `cor:consistent_orientation`) | [`StructuralDecomp.lean`](Papers/arxiv_2502_11791/StructuralDecomp.lean) | `isUnTwoQBMG_iff_connectedComponents`, `hasBicliqueStablePartition_of_connected_nontrivial_isBipartite` (Takaoka Lemma 7), `IsTwoQBMG.hasBicliqueStablePartition_of_connected_nontrivial`, `IsUnTwoQBMG.forall_component_isKPlusSGraph`, `IsBicliqueSet.isUnTwoQBMG_induce`, `IsTwoQBMG.induce_of_isBicliqueSet_of_isOriented`, `isAcyclic_of_isConsistentOrientation_of_isBiTransitive_of_isBipartite`, `exists_isAcyclic_dominatingBiclique_of_isConsistentOrientation`, `isAcyclic_iff_exists_topologicalOrdering`, `sameNeighbor_imp_of_hasDisjointSymmetricPairs`, `isConsistentOrientation_iff_of_hasDisjointSymmetricPairs`, `exists_isConsistentOrientation_of_hasDisjointSymmetricPairs`, `exists_consistent_acyclic_dominatingBiclique_of_hasDisjointSymmetricPairs`, intended-domain witnesses |
| Verified counterexamples | [`Errata.lean`](Papers/arxiv_2502_11791/Errata.lean) | `prop11_printed_n1_counterexample`, `c4QBMG_four_not_iso_figC4Panel`, `figC4Panel_isomorphisms_and_non2qbmg`, `twoK2Digraph_counterexample`, `singleton_bot_counterexample`, `proof_thm43_cyclic_orientation_counterexample`, `proof_lem44_nonconsistent_orientation_counterexample`, `lem44_cor45_fin4_no_consistent_orientation`, `d7Digraph_isBMG`, `lem44_cor45_fin7_bmg_no_consistent_orientation` |
