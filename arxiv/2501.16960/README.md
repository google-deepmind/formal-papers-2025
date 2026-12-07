# Partitions and Covers in $\Delta$-Convexity (`arXiv:2501.16960v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Partitions and covers in $\Delta$ convexity*
- **Author(s)**: Bijo S. Anand, Manoj Changat, Mitre C. Dourado, Prasanth G. Narasimha-Shenoi, Sabeer S. Ramla
- **Copyright**: Copyright © 2026 Bijo S. Anand, Manoj Changat, Mitre C. Dourado, Prasanth G. Narasimha-Shenoi, Sabeer S. Ramla (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.16960 (`arXiv:2501.16960v2`, `partition.tex`, submitted 2026-04-22, updated 2026-04-23); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from `arXiv:2501.16960v2` (`partition.tex`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the complete mathematical content of `partition.tex` (`arXiv:2501.16960v2`) in Lean 4 under `namespace Papers.arxiv_2501_16960`, building on `Mathlib` and two paper-independent `PaperLib` modules:

- `PaperLib.Combinatorics.SimpleGraph.Chordal.DuallyChordal`: maximum neighborhood orderings, dually chordal graphs, compatible spanning trees, and triangle-closure properties for $2$-vertex-connected dually chordal graphs.
- `PaperLib.Computability.Complexity.KColoring`: Graph $k$-Colorability (`Computability.kColorableLanguage`), uniform $\mathrm{NP}$-membership, and $\mathrm{NP}$-completeness for all $k \ge 3$.

All declarations across `Papers.arxiv_2501_16960.*` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero custom axioms, and zero megatheorems.

## Module Structure

| Module | Source Coverage (`partition.tex`, `arXiv:2501.16960v2`) | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers.arxiv_2501_16960.Defs` | Section 1 (Introduction & preliminaries) | `deltaInterval`, `IsDeltaConvex`, `deltaHull`, `IsDeltaHullSet`, `deltaHullNum`, `IsDeltaExtreme`, `IsDeltaConvexCover`, `IsDeltaConvexPartition`, `deltaCoverNum`, `deltaPartitionNum`, standing-assumption helper `ne_bot_of_connected_nontrivial`, chromatic bounds, exact complete-graph values `deltaCoverNum_top` / `deltaPartitionNum_top`, and edgeless boundary witness `edgeless_two_chromatic_counterexample`. |
| `Papers.arxiv_2501_16960.Complexity` | Section 2, Theorem 1 & Corollary 2 | `convexPCoverLanguage_inNP`, `convexPPartitionLanguage_inNP`, universal-apex equivalence (`colorable_iff_isDeltaConvexCover_addUniversalApex`, `colorable_iff_isDeltaConvexPartition_addUniversalApex`), connectivity/order boundary witnesses, unconditional Karp reductions `colorToDeltaFinGraph`, and $\mathrm{NP}$-completeness (`convexPCoverLanguage_isNPComplete`, `convexPPartitionLanguage_isNPComplete`) for all $p \ge 4$. |
| `Papers.arxiv_2501_16960.TriangleGraph` | Section 2, Lemma 3, $T(G)$, Theorem 4, Algorithm 1, Theorems 5–6 | Lemma 3 biconditional (`isDeltaConvexPartition_two_iff_forall_triangle`, `isDeltaConvexPartition_pair_iff_forall_triangle`), auxiliary triangle graph (`TriangleGraphVertex`, `triangleGraph`), Theorem 4 (`exists_isDeltaConvexPartition_two_iff_not_connected_triangleGraph`, `deltaPartitionNum_eq_two_iff_not_connected_triangleGraph`), parametric Algorithm 1 (`convexTwoPartitionFromTriangles`) with $\Delta$-extreme early return and BFS over triangle-incidence lists, Theorem 5 (`convexTwoPartitionFromTriangles_correct`), and Theorem 6 (`convexTwoPartitionFromTriangles_steps_le`, `convexTwoPartitionFromTriangles_memory_eq`, `convexTwoPartitionFromTriangles_asymptotic_equiv`). |
| `Papers.arxiv_2501_16960.Algorithm` | Section 2, explicit cubic solver & $\mathrm{P}$-membership | Self-contained worklist semantics (`ConvexTwoPartitionSpecRun`, `convexTwoPartition`), genuine $O(n^3)$-step solver `convexTwoPartitionCubic` (`n^3 ≤ steps ≤ 5 * n^3`), formal $\mathrm{P}$-membership `convexPPartitionLanguage_two_inP`, and triangle benchmarks (`diamondTailGraph`, `bowtieGraph`). |
| `Papers.arxiv_2501_16960.BlockAndChordal` | Section 3, Theorems 7–8 & Corollary 9 | `IsBlockGraph`, `deltaCoverNum_of_isBlockGraph`, Theorem 7 (`deltaPartitionNum_eq_minBlockOrder`), Theorem 8 (`isDeltaHullSet_pair_of_isVertexConnected_two`), chromatic equality bridge, amended Corollary 9 under `IsVertexConnected 2` (`deltaCoverNum_eq_deltaPartitionNum_eq_chromaticNumber_of_isVertexConnected_two`), and `pawGraph_corollary_nine_counterexample`. |
| `Papers.arxiv_2501_16960.HullAndCounterexample` | Section 3, Lemma 10 & Figure 2 | Lemma 10 (`three_le_deltaHullNum_of_deltaCoverNum_eq_two`, `three_le_deltaHullNum_of_deltaPartitionNum_eq_two`), faithful 14-vertex v2 Figure 2 graph `figLemma2Graph` (`deltaHullNum_figLemma2Graph_eq_three`, `deltaCoverNum_figLemma2Graph_eq_two`), and repaired 14-vertex converse counterexample `converseCounterexampleGraph` (`converseCounterexampleGraph_deltaHullNum`, `converseCounterexampleGraph_deltaCoverNum`, `exists_converse_counterexample_lem_p2`). |
| `Papers.arxiv_2501_16960.Products` | Section 3.1, Theorems 11–12, Corollaries 13–14, Theorems 15–16 | Cartesian fiber classification and cylinder lifting; Theorem 11 (`deltaCoverNum_and_deltaPartitionNum_boxProd_of_isDeltaExtreme`); Theorem 12 exact equalities (`deltaCoverNum_boxProd_eq_min`, `deltaPartitionNum_boxProd_eq_min`) and auxiliary lemma `deltaPartitionNum_boxProd_eq_two`; Corollary 13 (`deltaCoverNum_boxProd_eq_two_of_isCutVertex`); Corollary 14(1)–(3) (`deltaCoverNum_boxProd_completeGraph`, `deltaCoverNum_boxProd_isTree`, `deltaCoverNum_boxProd_cycleGraph_eq_two`) plus $C_3 \Box C_3$ counterexample `deltaCoverNum_boxProd_cycleGraph_three`; Theorems 15–16 (`isDeltaHullSet_pair_strongProd`, `isDeltaHullSet_pair_lexProd`, `deltaCoverNum_and_deltaPartitionNum_strongProd`, `deltaCoverNum_and_deltaPartitionNum_lexProd`). |

## Formalization Notes

These notes document statement and proof subtleties encountered while formalizing `partition.tex` (`arXiv:2501.16960v2`), together with compiled Lean witnesses and repaired theorems where literal statements in the manuscript fail.

### 1. Standing Assumption and Chromatic Comparison on Edgeless Graphs

- **Source context** (`partition.tex`, Section 1): The manuscript adopts a standing assumption that all graphs considered are finite, simple, connected, and of order $n \ge 3$ (which implies $G \neq \bot$; formalized in `ne_bot_of_connected_nontrivial` in `Defs.lean`).
- **Sharp boundary**: Under the definition that $\Phi_c(G)$ and $\Theta_c(G)$ minimize over $p \ge 2$, the chromatic bounds $\Phi_c(G) \le \Theta_c(G) \le \chi(G)$ and the equality $\Phi_c(G) = \Theta_c(G) = \chi(G)$ when every adjacent pair is a hull set require only $G \neq \bot$. On the edgeless graph $\overline{K}_2$, $\chi(\overline{K}_2) = 1 < 2 = \Phi_c(\overline{K}_2) = \Theta_c(\overline{K}_2)$ (`edgeless_two_chromatic_counterexample` in `Defs.lean`).

### 2. Universal-Apex Reduction Hypotheses (Theorem 1 & Corollary 2)

- **Source statement** (`partition.tex`, Section 2, Theorem 1): Adjoining a universal vertex $u$ to a $k$-Colorability instance $G$ ($k \ge 3$) yields a graph $G'$ with a $\Delta$-convex $(k+1)$-cover/partition iff $G$ is $k$-colorable.
- **Boundary conditions**: The direct universal-apex equivalence holds when $G$ is connected **and** $|V(G)| \ge k$ (`colorable_iff_isDeltaConvexCover_addUniversalApex`, `colorable_iff_isDeltaConvexPartition_addUniversalApex` in `Complexity.lean`). Both conditions are necessary: on the disconnected non-$3$-colorable graph $K_4 \sqcup \overline{K}_3$, $G \vee \{u\}$ admits a $\Delta$-convex $4$-partition (`not_colorable_three_and_partition_four_disconnected`), while on $K_2$ (connected, $3$-colorable, order $2 < 3$), $K_2 \vee \{u\} \cong K_3$ admits no $4$-cover (`colorable_three_and_not_cover_four_k2`).
- **Unconditional Karp reduction**: `colorToDeltaFinGraph` (`Complexity.lean`) prepends the polynomial-time gadget `connectifyFinGraph`, proving unconditional $\mathrm{NP}$-completeness (`convexPCoverLanguage_isNPComplete`, `convexPPartitionLanguage_isNPComplete`) for every $p \ge 4$.

### 3. Parametric Algorithm 1 and Memory Model (Theorems 5–6)

- **Source statement** (`partition.tex`, Section 2, Algorithm 1 & Theorems 5–6): Given a triangle enumeration routine taking time $T_{\mathrm{enum}}$ and memory $M_{\mathrm{enum}}$, Algorithm 1 checks whether any vertex is $\Delta$-extreme (not in any triangle) and otherwise performs a triangle-based BFS from an arbitrary triangle.
- **Formalization**: `TriangleGraph.lean` formalizes this directly via `convexTwoPartitionFromTriangles` over any valid enumerated triangle list `ValidTriangleList G tris`, storing per-vertex incident triangle lists (`buildTriangleIncidence`) and running BFS (`bfsTriangles`). Correctness (`convexTwoPartitionFromTriangles_correct`, Theorem 5) and exact linear overhead bounds (`steps ≤ 4n + 12|T| + 3`, `memory = 3n + 3|T|`) yield `convexTwoPartitionFromTriangles_asymptotic_equiv` (Theorem 6: $T_{\mathrm{enum}} \le T_{\mathrm{total}} \le 15\,T_{\mathrm{enum}}$ and $M_{\mathrm{enum}} \le M_{\mathrm{total}} \le 4\,M_{\mathrm{enum}}$ for any materializing triangle enumerator with $T_{\mathrm{enum}} \ge n + |T|$ and $M_{\mathrm{enum}} \ge n + |T|$). In addition, `Algorithm.lean` provides a self-contained $O(n^3)$-step worklist solver and formal `InP` proof `convexPPartitionLanguage_two_inP`.

### 4. Omitted $2$-Connectivity Hypothesis in Corollary 9

- **Source statement** (`partition.tex`, Section 3, Corollary 9): Immediately after Theorem 8 (which assumes $G$ is $2$-connected), Corollary 9 states without repeating $2$-connectivity that for a chordal or dually chordal graph $G$, $\Phi_c(G) = \Theta_c(G) = \chi(G)$.
- **Counterexample & repair**: Even under the paper's standing assumption (connected, order $\ge 3$), the $4$-vertex paw graph (`SimpleGraph.pawGraph`, a triangle with a pendant edge) is connected, chordal, and dually chordal, yet has $\Phi_c = \Theta_c = 2 < 3 = \chi$ (`pawGraph_corollary_nine_counterexample` in `BlockAndChordal.lean`). The amended theorem `deltaCoverNum_eq_deltaPartitionNum_eq_chromaticNumber_of_isVertexConnected_two` holds under `G.IsVertexConnected 2` and `G.IsChordal ∨ G.IsDuallyChordal`.

### 5. Figure 2 Graph Has $\Phi_c(G) = 2$ (Converse of Lemma 10)

- **Source statement** (`partition.tex`, Section 3, Figure 2): To show the converse of Lemma 10 fails, Figure 2 exhibits a 14-vertex graph (six $K_4$ cliques plus a central $4$-cycle connecting the inner vertices) with caption *"Graph $G$ such that $h(G) \ge 3$ and $\Phi_c(G) \ge 3$."*
- **Counterexample & repair**: The literal v2 Figure 2 graph (`figLemma2Graph` in `HullAndCounterexample.lean`) indeed has $h(G) = 3$ (`deltaHullNum_figLemma2Graph_eq_three`), but its central $4$-cycle $u_2\text{--}v_1\text{--}w_4\text{--}w_3\text{--}u_2$ lacks the diagonals $u_2 w_4$ and $v_1 w_3$, allowing $S_1 = \{u_1, u_2, u_3, u_4, v_3, w_3, x_1, x_2\}$ and $S_2 = \{u_4, v_1, v_2, v_3, v_4, w_4, z_1, z_2\}$ (overlapping at $\{u_4, v_3\}$) to form an overlapping $\Delta$-convex $2$-cover (`figLemma2Graph` admits no $\Delta$-convex $2$-partition), so $\Phi_c(\mathrm{figLemma2Graph}) = 2$ (`deltaCoverNum_figLemma2Graph_eq_two`). The repaired 14-vertex graph `converseCounterexampleGraph` (five $K_4$ cliques—replacing the central $C_4$ with $K_4$ on $\{u_2, v_1, w_3, w_4\}$—plus four bridging edges $v_3 x_1, v_3 x_2, u_4 z_1, u_4 z_2$) satisfies both $h(G) = 3$ (`converseCounterexampleGraph_deltaHullNum`) and $\Phi_c(G) = 3$ (`converseCounterexampleGraph_deltaCoverNum`), establishing that the converse of Lemma 10 genuinely fails (`exists_converse_counterexample_lem_p2`).

### 6. Fiberwise Proof of Theorem 12 (Cartesian Product Exact Equalities)

- **Source statement** (`partition.tex`, Section 3.1, Theorem 12): For nontrivial graphs $G$ and $H$, $\Phi_c(G \Box H) = \min\{\Phi_c(G), \Phi_c(H)\}$ and $\Theta_c(G \Box H) = \min\{\Theta_c(G), \Theta_c(H)\}$.
- **Proof repair**: The manuscript's proof of the lower bound projects parts of a cover/partition of $G \Box H$ onto $V(G)$ via $\pi_G$; however, projection does not in general preserve $\Delta$-convexity or disjointness. Both equalities are nevertheless unconditionally true and are proved in `Products.lean` (`deltaCoverNum_boxProd_eq_min`, `deltaPartitionNum_boxProd_eq_min`) via a fiberwise argument: either some vertical slice $G \times \{h\}$ is properly split by the cover/partition (inducing a cover/partition of $G$ of size $\le p$), or every part is a union of full vertical fibers (inducing a cover/partition of $H$ of size $\le p$).

### 7. Corollary 14(3) Counterexample at $C_3 \Box C_3$

- **Source statement** (`partition.tex`, Section 3.1, Corollary 14(3)): The manuscript claims $\Phi_c(C_m \Box C_n) = 2$ for cycles $C_m, C_n$.
- **Counterexample & repair**: Since $C_3 \cong K_3$ has $\Phi_c(C_3) = 3$, Theorem 12 gives $\Phi_c(C_3 \Box C_3) = \min\{3, 3\} = 3 \neq 2$ (`deltaCoverNum_boxProd_cycleGraph_three` in `Products.lean`). For all $m, n \ge 2$ with $m \neq 3 \lor n \neq 3$, at least one factor satisfies $\Phi_c = 2$, yielding the repaired statement $\Phi_c(C_m \Box C_n) = 2$ (`deltaCoverNum_boxProd_cycleGraph_eq_two`).

## Verification

Verified via:
- `lake build --no-ansi`
- `lake exe axioms --root Papers` (confirming only standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`)
- `lake exe runLinter --no-build`
