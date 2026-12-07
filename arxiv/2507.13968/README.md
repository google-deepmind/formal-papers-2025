# Continuity of Functions on Bare Representation of Graphs under Star Topology

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Rodolfo E. Maza**, *Continuity of Functions on Bare Representation of Graphs under Star Topology*, `arXiv:2507.13968v1`.

## Formalization Notes

This document records statement discrepancies identified while formalizing Rodolfo E. Maza, *Continuity of Functions on Bare Representation of Graphs under Star Topology*, `arXiv:2507.13968v1` (`Main.tex`, lines 1–910). For each item, the Lean modules include both a counterexample on finite nonempty simple graphs satisfying the paper's standing assumptions and the sharp amended theorem proved under standard Lean axioms.

---

### 1. Incidence Maps on Monochromatic Edges (`Remark 4.3` and `Section 5.2` / `Theorem 5.1`)

- **Compiled source location (`arXiv:2507.13968v1`)**:
  - Section 4, Definition 4.2 (definition of *incidence map*, `Main.tex`, line 432) and Remark 4.3 (independence of vertex fibers and homomorphism equivalence, `Main.tex`, lines 438–441).
  - Section 5.2, chromatic number characterization and Theorem 5.1 (`Main.tex`, lines 872–886).
- **Description**:
  Definition 4.2 defines an *incidence map* $f : B(G) \to B(H)$ as a continuous map that sends vertices to vertices and edges to edges. Because singleton edge sets $\{e\}$ are open in the star topology (Theorem 3.4), a continuous vertex-and-edge map can send two adjacent vertices $u, v \in V(G)$ to the *same* vertex $w \in V(H)$ while sending the edge $uv \in E(G)$ to *any* edge $ww' \in E(H)$ incident to $w$. Consequently:
  1. Under Definition 4.2 alone, vertex fibers $f^{-1}(w)$ of an incidence map need not be independent sets, and an incidence map need not restrict to a strong graph homomorphism $V(G) \to V(H)$ (contrary to Remark 4.3).
  2. In Section 5.2, $G = K_2$ has $\chi(K_2) = 2$ yet admits a non-surjective incidence map $B(K_2) \to B(K_2)$ (contrary to the forward direction of Theorem 5.1 under literal Definition 4.2), while $G = K_3$ has $\chi(K_3) = 3$ yet admits a surjective incidence map $B(K_3) \twoheadrightarrow B(K_2)$ (contrary to line 872's characterization of $\chi(G)$ via arbitrary surjective incidence maps).
- **Lean counterexamples**:
  - `Papers.arxiv_2507_13968.danglingIncidenceMapK2`, `isIncidenceMap_danglingIncidenceMapK2`, `not_isIndepSet_preimage_danglingIncidenceMapK2`, `not_exists_hom_danglingIncidenceMapK2` (`ContinuousMaps.lean`).
  - `Papers.arxiv_2507_13968.not_forall_isIncidenceMap_surjective_completeGraph_fin2` and `exists_surjective_isIncidenceMap_k3_to_k2` (`Coloring.lean`).
- **Sharp amended statements**:
  Adding monochromatic-edge collapse `CollapsesMonoEdges f` (`IsFaithfulIncidenceMap f`, equivalently requiring adjacent vertices to have distinct images or $f = \Phi_g$ for $g : G \to_g H$) restores Remark 4.3 (`isFaithfulIncidenceMap_iff_exists_hom`, `isIncidenceMap_and_forall_isIndepSet_iff_exists_hom` in `ContinuousMaps.lean`) as well as both line 872's characterization of $\chi(G)$ and Theorem 5.1 (`isLeast_chromaticNumber_toNat_faithfulIncidenceMap`, `chromaticNumber_eq_iff_forall_coloring_homBareMap_surjective`, `chromaticNumber_eq_iff_forall_isFaithfulIncidenceMap_surjective` in `Coloring.lean`).

---

### 2. Isolated Vertices under Injective and Surjective Continuous Maps (`Theorem 4.14` and `Section 5.1`)

- **Compiled source location (`arXiv:2507.13968v1`)**:
  - Section 4, Theorem 4.14 (`Main.tex`, lines 637–649).
  - Section 5.1, vertex-modification edge-size argument (`Main.tex`, line 868).
- **Description**:
  1. Theorem 4.14 states for arbitrary graphs $G, H$ that if $f : B(G) \to B(H)$ is injective and continuous, then $f|_{V(G)} : V(G) \to V(H)$ is an injective graph homomorphism; line 646 of the proof explicitly invokes *"Since $G$ has no isolated vertex, there is an edge $e$ incident to $v$ in $G$"* (and Corollary 4.15 on line 656 likewise reduces to the case of no isolated vertices before applying Theorem 4.14), but this hypothesis was omitted from Theorem 4.14's statement. When $G$ has an isolated vertex $u$, $\{u\}$ is open in $B(G)$ (Corollary 3.8), so $f$ can map $u$ injectively and continuously to an edge of $H$.
  2. Similarly, in Section 5.1 (line 868), replacing a continuous surjection $f : B(G) \to B(K_n)$ by a continuous vertex map via Theorem 4.13 need not preserve surjectivity when $G$ has isolated vertices: on the 3-vertex edgeless graph $\overline{K_3}$, $B(\overline{K_3})$ is discrete of size $3$ and surjects continuously onto $B(K_2)$, even though $|E(\overline{K_3})| = 0 < 1 = |E(K_2)|$ and no surjective vertex map $B(\overline{K_3}) \to B(K_2)$ exists.
- **Lean counterexamples**:
  - `Papers.arxiv_2507_13968.exists_injective_continuous_k1_to_k2_not_isVertexMap` ($K_1 \to K_2$) and `exists_injective_continuous_sum_not_isVertexMap` ($K_2 \oplus_g K_1 \to P_3$) (`ContinuousMaps.lean`).
  - `Papers.arxiv_2507_13968.exists_continuous_surjective_bot_fin3_to_k2` and `not_exists_continuous_isVertexMap_surjective_bot_fin3_to_k2` (`Coloring.lean`).
- **Sharp amended statements**:
  - For Theorem 4.14: assuming either `∀ u, ¬ IsIsolated G u` (matching line 646 of the proof) or `IsVertexMap f`, every injective continuous map $f : B(G) \to B(H)$ is induced by an injective strong graph homomorphism `G →g H` (`exists_injective_hom_of_injective_continuous_of_no_isolated`, `exists_injective_hom_of_injective_continuous_isVertexMap` in `ContinuousMaps.lean`). Notably, Corollary 4.15 (`isoOfBareHomeomorph` in `ContinuousMaps.lean`) holds unconditionally for all graphs even in the presence of isolated vertices.
  - For Section 5.1: the total cardinality bound $n + \binom{n}{2} \le |B(G)|$ holds for every continuous surjection $B(G) \twoheadrightarrow B(K_n)$ (`le_natCard_bareRep_of_mem_completeSurjectionSet`), ensuring $\theta(G)$ is well-defined and attained on every finite graph (`isGreatest_completeSurjectionNumber`), while the separate edge bound $\binom{n}{2} \le |E(G)|$ holds whenever $f$ is a vertex map or $G$ has no isolated vertices (`card_le_of_exists_continuous_isVertexMap_surjective`, `card_le_of_continuous_surjective_of_no_isolated` in `Coloring.lean`).

---

### 3. Descent along Vertex-Identification and Contraction-Incidence Factorization (`Lemma 4.17`, `Theorem 4.18` Part 1, `Corollary 4.19` Part 1)

- **Compiled source location (`arXiv:2507.13968v1`)**:
  - Section 4, Lemma 4.17 (`Main.tex`, lines 677–726).
  - Section 4, Theorem 4.18 Part 1 (`Main.tex`, lines 759–774; note also the minor target-graph typo `g' : B(G) -> B(L)` for `B(L')` on lines 775 and 782).
  - Section 4, Corollary 4.19 Part 1 (`Main.tex`, lines 821–827; note also the clerical typos "$v$ be a vertex of $G$" for "$H$" on line 822 and `1 ≤ i < j ≠ k` for `1 ≤ i < j ≤ k` on lines 824 and 826, cf. line 835).
- **Description**:
  1. Lemma 4.17's statement omits the hypothesis $f(u) = f(v)$ used on line 688 of its proof. Moreover, even when $f(\mathrm{vert}\ u) = f(\mathrm{vert}\ v) = \mathrm{vert}\ w$ for adjacent vertices $u, v$ in a finite connected graph without isolated vertices, if $x$ is a common neighbor of $u$ and $v$ with $f(\mathrm{vert}\ x) = \mathrm{vert}\ w$, continuity permits $f(\mathrm{edge}\ xu) = \mathrm{vert}\ w$ while $f(\mathrm{edge}\ xv) = \mathrm{edge}\ (ww')$, preventing $f$ from descending along $\phi_{u,v}$ (which identifies $xu$ and $xv$).
  2. The same map $B(K_3) \to B(K_2)$ does not factor as a contraction map followed by an incidence map (Theorem 4.18 Part 1): any contraction map collapsing $uv$ and $xu$ identifies all three vertices of $K_3$, so by Theorem 4.16 it must also collapse $xv$ to a vertex, whereas $f(xv)$ is an edge. Likewise, in Corollary 4.19 Part 1, a dangling monochromatic edge lies in $B(G_i)$ without belonging to $f^{-1}(\{\mathrm{vert}\ v\})$.
- **Lean counterexamples**:
  - `Papers.arxiv_2507_13968.not_exists_factor_vertexIdBareMap_of_vert_ne`, `not_exists_factor_vertexIdBareMap_id_k2`, `danglingVertexMapK3`, `not_exists_factor_vertexIdBareMap_danglingVertexMapK3`, `not_exists_contraction_incidence_factor_danglingVertexMapK3`, and `not_preimage_eq_iUnion_induce_danglingIncidenceMapK2` (`Factorization.lean`).
- **Sharp amended statements**:
  - Lemma 4.17: `exists_factor_vertexIdBareMap_iff` gives the exact necessary and sufficient fiber-constancy condition for descent along $\phi_{u,v}$, and `exists_factor_vertexIdBareMap_of_collapsesMonoEdges` proves that `f (.vert u) = f (.vert v)` suffices whenever `CollapsesMonoEdges f` holds.
  - Theorem 4.18: under `CollapsesMonoEdges f`, Part 1 holds for all finite graphs (`exists_contraction_faithfulIncidence_factor`, `exists_contraction_incidence_factor_of_connected`), while Part 2 (`exists_incidence_contraction_factor`) and Corollary 4.20 (`isoOfContractionIncidenceFactor`) hold unconditionally without `CollapsesMonoEdges` (whereas requiring `IsFaithfulIncidenceMap g'` in Part 2 again necessitates `CollapsesMonoEdges f`, as shown by `exists_faithfulIncidence_contraction_factor` in `Factorization.lean` vs. `not_exists_faithfulIncidence_contraction_factor_danglingVertexMapK3` in `IncidenceAndWalks.lean`).
  - Corollary 4.19: both the connected-component vertex-fiber partition (together with the full bare-preimage identity under `CollapsesMonoEdges f`, `exists_connected_component_partition_vert_fiber`) and the complete independent-set partition (`exists_complete_indepSet_partition_vert_fiber`) hold for all finite graphs.

---

### 4. Converse of Weak-Homomorphism Characterization (`Theorem 4.21`)

- **Compiled source location (`arXiv:2507.13968v1`)**:
  - Section 4, Theorem 4.21 (`Main.tex`, lines 842–851).
- **Description**:
  Theorem 4.21 states that a vertex map $f : B(G) \to B(H)$ is continuous if and only if its restriction to $V(G)$ is a weak graph homomorphism. While the forward implication holds unconditionally for every continuous vertex map, Definition 4.2 constrains a vertex map only on $V(G)$ and leaves $f|_{E(G)}$ unrestricted: on $G = H = K_2$, sending both vertices to $0$ (a constant weak homomorphism) while sending the edge $s(0, 1)$ to vertex $1$ yields a discontinuous vertex map. Line 850 of the proof cites Theorem 4.4, which instead shows that every weak homomorphism $f_0 : V(G) \to V(H)$ extends to the continuous vertex map $\Phi_{f_0}$.
- **Lean counterexample**:
  - `Papers.arxiv_2507_13968.nonContinuousWeakHomMapK2` and `exists_isVertexMap_isWeakHom_not_continuous` (`Factorization.lean`).
- **Sharp amended statements**:
  - Unconditional forward direction: `isWeakHom_vertRestrict` (`ContinuousMaps.lean`).
  - Exact equivalences: `isWeakHom_iff_exists_continuous_bareRep` ($f_0 : V(G) \to V(H)$ is a weak homomorphism iff it extends to a continuous map $B(G) \to B(H)$) and `continuous_of_isVertexMap_of_collapsesMonoEdges_iff` (`Factorization.lean`).

---

### 5. Homomorphism Open-Star Preimage Identity (`Example 4.1`)

- **Compiled source location (`arXiv:2507.13968v1`)**:
  - Section 4, Example 4.1 (`Main.tex`, line 427).
- **Description**:
  Example 4.1 asserts that for any graph homomorphism $f : G \to H$, the induced map $\Phi_f : B(G) \to B(H)$ satisfies $\Phi_f^{-1}(S_H(\Phi_f(x))) = S_G(x)$ for every vertex $x \in V(G)$. When $f$ is not injective, the preimage instead equals the union of open stars over the entire fiber $f^{-1}(f(x))$. For the strong graph homomorphism $f : P_3 \to K_2$ mapping center $0 \mapsto 0$ and leaves $1, 2 \mapsto 1$, $\Phi_f^{-1}(S_{K_2}(\Phi_f(1)))$ contains vertex $2 \notin S_{P_3}(1)$. Continuity of $\Phi_f$ itself remains unconditionally true.
- **Lean counterexample**:
  - `Papers.arxiv_2507_13968.p3ToK2Hom` and `Papers.arxiv_2507_13968.exists_hom_preimage_openStar_ne` (`IncidenceAndWalks.lean`).
- **Sharp amended statements**:
  - Exact fiber-union formula for all homomorphisms: `preimage_openStar_homBareMap` (`ContinuousMaps.lean`).
  - Exact single-star identity under injectivity: `preimage_openStar_homBareMap_of_injective` (`ContinuousMaps.lean`), and unconditional continuity: `continuous_homBareMap` (`ContinuousMaps.lean`).

---

### 6. Cycle Surjections and Shortest Spanning Closed Walks (`Section 5.1`)

- **Compiled source location (`arXiv:2507.13968v1`)**:
  - Section 5.1, Walks and Cycles (`Main.tex`, lines 863, 866).
- **Description**:
  Section 5.1 identifies the smallest natural number $m$ admitting a continuous surjective map $B(C_m) \to B(G)$ with the length of the shortest closed walk covering all edges of $G$ (the Chinese Postman Problem). Under arbitrary continuous surjections (even literal incidence maps under Definition 4.2), dangling monochromatic edges allow strictly shorter cycles than any edge-covering closed walk. On $G = K_4$, every vertex has odd degree $3$, so any edge-covering closed walk must traverse at least $4$ incident edge occurrences per vertex and therefore has length at least $8$ (attained by an explicit closed walk of length $8$). Nevertheless, $B(C_6)$ admits a surjective incidence map onto $B(K_4)$ sending vertices $(0,1,2,3,4,5) \mapsto (0,0,2,2,1,3)$ and mapping the six edges of $C_6$ bijectively onto the six edges of $K_4$ (with $s(0,1)$ and $s(2,3)$ acting as dangling edges incident to $0$ and $2$).
- **Lean counterexample**:
  - `Papers.arxiv_2507_13968.c6ToK4DanglingMap`, `Papers.arxiv_2507_13968.eight_le_length_closedWalk_completeGraph_fin4`, `Papers.arxiv_2507_13968.exists_closedWalk_completeGraph_fin4_length_eight`, and `Papers.arxiv_2507_13968.exists_surjective_isIncidenceMap_c6_to_k4_and_closedWalk_length_ge_eight` (`IncidenceAndWalks.lean`).
- **Sharp amended statements**:
  - Forward direction from closed spanning walks: `exists_surjective_homBareMap_cycleGraph_of_closed_walk` (`Coloring.lean`).
  - Converse bound under `IsVertexMap` and `CollapsesMonoEdges`: every continuous surjective vertex map $B(C_m) \to B(G)$ ($m \ge 3$) collapsing monochromatic edges yields a closed spanning walk of $G$ of length at most $m$ covering all vertices and edges (`exists_closedWalk_le_of_continuous_surjective_collapsesMonoEdges` in `IncidenceAndWalks.lean`).

## Source & Attribution

- **Title**: *Continuity of Functions on Bare Representation of Graphs under Star Topology*
- **Author(s)**: Rodolfo E. Maza
- **Copyright**: Copyright © 2025 Rodolfo E. Maza (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.13968 (`arXiv:2507.13968v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all compiled sections (Sections 2–5, up to `\end{document}`) of `arXiv:2507.13968v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external axiom assumptions or unformalized sections. All paper-specific types, definitions, instances, and theorems live inside `namespace Papers.arxiv_2507_13968` on Mathlib's `SimpleGraph` and `TopologicalSpace` carriers.

Given a simple graph $G = (V, E)$, its **bare representation** $B(G) = V(G) \sqcup E(G)$ (`BareRep G`) is equipped with the **star topology** (`instTopologicalSpaceBareRep`), generated by the open stars
$$S_G(v) = \{v\} \cup \{e \in E(G) \mid v \in e\}.$$
Foundational topological results (basis structure, open/closed subgraph duality, isolated-vertex clopenness, Alexandrov-discrete and $T_0$/$T_2$ separation, connectedness equivalence, incidence preservation, weak-homomorphism continuity, vertex-identification quotient maps, homeomorphism-isomorphism correspondence, and uniqueness of contraction-incidence factorizations) are proved for arbitrary simple graphs without unnecessary finiteness restrictions; results relying on finite induction or finite invariants (factorization existence, fiber decompositions, chromatic number characterizations, and the complete-surjection invariant $\theta(G)$) are proved for finite graphs (`[Finite V]`).

Where compiled statements in Sections 4 and 5 require explicit side conditions concerning injectivity, isolated vertices, or monochromatic edges mapped to incident edges, both compiling counterexamples on finite simple graphs and the sharp amended statements are proved and documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section (`Main.tex`) | Lean Module | Highlights |
|:--- |:--- |:--- |
| Section 2 (Preliminaries, lines 77–203) & Section 3 (Star Topology on Bare Representations, lines 205–410) | `Papers/arxiv_2507_13968/StarTopology.lean` | `IsIsolated`, `p3ExampleGraph`, `IsWeakHom`, `BareRep`, `openStar`, `instTopologicalSpaceBareRep`, `starBasis`, `isTopologicalBasis_starBasis`, `isOpen_bareRep_iff`, `isOpen_iff_exists_subgraph_compl`, `isClosed_iff_exists_subgraph`, `compl_openStar_petersenGraph_outer_four`, `isClosed_singleton_vert`, `isOpen_singleton_vert_iff_isIsolated`, `instAlexandrovDiscreteBareRep`, `instT0SpaceBareRep`, `t2Space_bareRep_iff_eq_bot`, `connected_iff_connectedSpace_bareRep` |
| Section 4, Example 4.1 – Theorem 4.16 (Continuous Maps, lines 412–673) | `Papers/arxiv_2507_13968/ContinuousMaps.lean` | `continuous_preserves_incidence`, `continuous_bareRep_iff_preserves_incidence`, `homBareMap`, `isoBareHomeomorph`, `IsVertexMap`, `IsEdgeMap`, `IsIncidenceMap`, `CollapsesMonoEdges`, `IsFaithfulIncidenceMap`, `isFaithfulIncidenceMap_iff_exists_hom`, `weakHomBareMap`, `continuous_weakHomBareMap`, `vertexIdBareMap`, `isQuotientMap_vertexIdBareMap`, `fig2GraphContractIso`, `IsVertexIdSeq`, `IsContractionMap`, `IsSubdivision`, `subdivideEdgeCollapseToEdgeMap`, `modifyToVertexBareMap`, `exists_continuous_isVertexMap`, `exists_injective_hom_of_injective_continuous_of_no_isolated`, `isoOfBareHomeomorph`, `IsContractionMap.preimage_vert_eq_induce_and_connected` |
| Section 4, Lemma 4.17 – Theorem 4.21 (Continuous Maps, lines 675–852) | `Papers/arxiv_2507_13968/Factorization.lean` | `exists_factor_vertexIdBareMap_iff`, `exists_factor_vertexIdBareMap_of_collapsesMonoEdges`, `fig3SevenGraphContractIso`, `exists_contraction_faithfulIncidence_factor`, `exists_incidence_contraction_factor`, `exists_faithfulIncidence_contraction_factor`, `exists_connected_component_partition_vert_fiber`, `exists_complete_indepSet_partition_vert_fiber`, `isoOfContractionIncidenceFactor`, `nonempty_iso_of_contraction_incidence_factor`, `isWeakHom_iff_exists_continuous_bareRep`, `continuous_of_isVertexMap_of_collapsesMonoEdges_iff` |
| Section 5, Walks, Cycles, $\theta(G)$, and Coloring (lines 853–896) | `Papers/arxiv_2507_13968/Coloring.lean` | `closedWalkCycleHom`, `exists_surjective_homBareMap_cycleGraph_of_closed_walk`, `completeSurjectionNumber`, `isGreatest_completeSurjectionNumber`, `chromaticNumber_eq_iff_forall_coloring_homBareMap_surjective`, `chromaticNumber_eq_iff_forall_isFaithfulIncidenceMap_surjective`, `chromaticNumber_le_completeSurjectionNumber`, `exists_cycleGraph_completeSurjectionNumber_eq`, `forall_exists_cycleGraph_gap_ge`, `completeGraph_fin3_benchmark`, `cycleGraph5_benchmark` |
| Sections 4 & 5.1 boundaries, closed-walk equivalence, and witnesses (lines 427, 584, 775–786, 863, 866) | `Papers/arxiv_2507_13968/IncidenceAndWalks.lean` | `p3ToK2Hom`, `exists_hom_preimage_openStar_ne`, `vertexIdHomOfNotAdj`, `vertexIdBareMap_eq_homBareMap_of_not_adj`, `not_isEdgeMap_vertexIdBareMap_of_adj`, `c6ToK4DanglingMap`, `eight_le_length_closedWalk_completeGraph_fin4`, `exists_closedWalk_completeGraph_fin4_length_eight`, `exists_surjective_isIncidenceMap_c6_to_k4_and_closedWalk_length_ge_eight`, `exists_closedWalk_le_of_continuous_surjective_collapsesMonoEdges`, `isVertexIdSeq_fig2Graph_pathGraph4`, `exists_isContractionMap_fig3SevenGraph`, `isSubdivision_subdivideEdge_k2`, `not_exists_faithfulIncidence_contraction_factor_danglingVertexMapK3` |
