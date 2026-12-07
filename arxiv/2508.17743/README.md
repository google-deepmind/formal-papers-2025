# Hook Immanantal Equalities for Linear Combination Matrices of (Di)Graphs (`arXiv:2508.17743v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Hook immanantal equalities for linear combination matrices of (di)graphs and their applications* (`arXiv:2508.17743v1`), covering all definitions, lemmas, theorems, corollaries, and Tables 1–2 specializations over arbitrary commutative rings $R$ strictly inside `namespace Papers.arxiv_2508_17743`.

## Formalization Notes

All items below refer specifically to compiled text in `arXiv:2508.17743v1` (*Hook immanantal equalities for linear combination matrices of (di)graphs and their applications*, `Hook_immanantal_equalities_for_linear_matrices_of__di_graphs_and_their_applications.tex`). Each mathematical statement or proof discrepancy is backed by a compiling counterexample on genuine `SimpleGraph` / `Digraph` / `Matrix` carriers over $\mathbb{R}$ satisfying the standing assumptions and by a proved adjusted formulation under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Mathematical Statement & Proof Discrepancies

#### 1. Literal zero-extension on $0 \times 0$ Hamiltonian-cycle minors (`\label{thm1.1}`(i) & `\label{thm1.2}`(i))
- **Source location**: `arXiv:2508.17743v1`, Section 1, line 233; `\label{thm1.1}`(i) (lines 268–274); `\label{thm1.2}`(i) (lines 320–326).
- **Note**: Line 233 stipulates that $d_k(M) = 0$ whenever $k < 1$ or $k > n$ for an $n \times n$ matrix $M$. When a graph $G$ contains a Hamiltonian cycle $C$ ($V(C) = V(G)$), the cycle-deleted principal submatrix $H_{V(C)}(G)$ has size $0 \times 0$ ($n = 0$). Applying the literal $n = 0$ rule ($k < 1 \text{ or } k > 0 \implies d_k = 0$) sets $\Phi_{k-|V(C)|}(H_{V(C)}(G), x) = \Phi_k(H_{V(C)}(G), x) = 0$ and $d_{k-|V(C)|}(H_{V(C)}(G)) = d_k(H_{V(C)}(G)) = 0$, causing the Hamiltonian-cycle terms in `\label{thm1.1}`(i) and `\label{thm1.2}`(i) to drop out. Under the Murnaghan–Nakayama empty-product convention, a $0 \times 0$ matrix instead has $d_m = (-1)^m$ for $m \le 0$ (`hookImmanant_isEmpty`, `hookImmanantPoly_isEmpty`). (The same empty-product boundary convention applies symmetrically to Hamiltonian directed cycles in `\label{thm1.3}`(i) and `\label{thm1.4}`(i).)
- **Counterexamples**:
  - `Papers.arxiv_2508_17743.not_thm1_1_literal_empty_cycleGraph_three` (`UndirectedImmanant.lean`): on the connected $3$-vertex cycle `cycleGraph 3` over $\mathbb{R}$ with $k = 1$ ($1 \le k \le 3$), $v = 0$, $\beta = 0$, and $\gamma = 1$, replacing `hookImmanantPoly` by `hookImmanantPolyLiteral` (which vanishes on $0 \times 0$ matrices for every $k \in \mathbb{Z}$) provides a counterexample to `\label{thm1.1}`(i).
  - `Papers.arxiv_2508_17743.not_thm1_2_literal_empty_cycleGraph_three` (`UndirectedImmanant.lean`): on `cycleGraph 3` over $\mathbb{R}$ with $k = 1$, $v = 0$, $\beta = 0$, and $\gamma = 1$, replacing `hookImmanant` by `hookImmanantLiteral` provides a counterexample to `\label{thm1.2}`(i).
- **Amended formalization**: `hookImmanantPoly_linearCombMatrix_expand_vertex` (`UndirectedRecursion.lean`) and `hookImmanant_linearCombMatrix_expand_vertex` (`UndirectedImmanant.lean`) hold unconditionally for all finite simple graphs (including Hamiltonian cycles), while `hookImmanantLiteral_eq_hookImmanant` and `hookImmanantPolyLiteral_eq_hookImmanantPoly` confirm agreement with the literal stipulation on every nonempty matrix ($n \ge 1$).

#### 2. Directed $2$-cycles omitted in the proof of Theorem 1.3 (`\label{thm1.3}`(i))
- **Source location**: `arXiv:2508.17743v1`, Section 3, proof of `\label{thm1.3}`(i), lines 634–635 (vs. `\label{thm1.3}`, lines 303–317, and definition of $\mathcal{C}_{\overrightarrow{G}}(v)$, line 263).
- **Note**: In Section 1 (line 263), $\mathcal{C}_{\overrightarrow{G}}(v)$ denotes the set of consistently directed cycles in $\overrightarrow{G}$ containing $v$, without excluding directed $2$-cycles formed by pairs of antiparallel arcs $(u, v)$ and $(v, u)$ in a loopless digraph. In the proof of `\label{thm1.3}`(i) (lines 634–635), however, the cycle set $S_{\overrightarrow{C}}$ is restricted to directed cycles of length $l \ge 3$. Excluding directed $2$-cycles omits valid permutation $2$-cycles in the expansion of $d_k(xI_n - H(\overrightarrow{G}))$.
- **Counterexample**: `Papers.arxiv_2508_17743.not_thm1_3_restrict_length_ge_three` (`DirectedRecursion.lean`) exhibits a $3$-vertex loopless digraph $D$ on `Fin 3` with arcs $(0, 1)$, $(1, 0)$, and $(1, 2)$, proves that no directed cycle of length $\ge 3$ contains vertex $0$ while the $1 \times 1$ minor complementary to $\{0, 1\}$ is nonempty, and shows that restricting the sum in `\label{thm1.3}`(i) to $l \ge 3$ fails over $\mathbb{R}$ at $k = 1$, $\beta = 0$, $\gamma = 1$, $v = 0$.
- **Amended formalization**: `hookImmanantPoly_digraphLinearCombMatrix_expand_vertex` and `hookImmanant_digraphLinearCombMatrix_expand_vertex` (`DirectedRecursion.lean`) quantify over `DirectedCycle D`, which covers all consistently directed cycles of length $l \ge 2$ (`DirectedCycle.two_le_length`).

#### 3. Printed edge-deletion formula for $\Phi_2(L(G), x)$ (Section 4.1, Wu et al. corollary)
- **Source location**: `arXiv:2508.17743v1`, Section 4.1, unnumbered corollary `(ii)` attributed to Wu et al. (`\cite{wu2}`), lines 748–753.
- **Note**: For an edge $e = u_j v_j$, lines 751–753 print
  $$\Phi_2(L(G), x) = \Phi_2(L(G-e), x) + \left[\sum_{i=1}^{n-2}(x - d_{u_i})\varphi(L_{u_i}(G)) - \sum_{i=1}^{n-2}(x - d_{u_i} + 1)\varphi(L_{u_i}(G - e))\right] + \varphi(L_{v_j}(G - e)) - \varphi(L_{u_j}(G - e)) - 2(x - d(u_j) + 1)\varphi(L_{u_j v_j}(G)) + 2\sum_{C \in \mathfrak{C}_G(e)} (-1)^{|V(C)|}\varphi(L_{V(C)}(G)).$$
  Applying `\label{coro4.1}` (`charpoly_lapMatrix_deleteEdge` and single-vertex minor updates) instead yields: (1) $(x - d(u_i))$ rather than $(x - d(u_i) + 1)$ in the subtracted sum over $u_i \notin \{u_j, v_j\}$ (whose degrees are unchanged in $G - e$); (2) exact cancellation of $\varphi(L_{v_j}(G-e))$ and $\varphi(L_{u_j}(G-e))$; and (3) coefficient $-(2x - d(u_j) - d(v_j))$ on $\varphi(L_{u_j v_j}(G))$ rather than $-2(x - d(u_j) + 1)$.
- **Counterexample**: `Papers.arxiv_2508_17743.not_wu_hookImmanantPoly_two_lapMatrix_deleteEdge_printed` (`LaplacianApplications.lean`) refutes the printed equality over $\mathbb{R}$ on the connected graph `pathGraph 3` along the edge $s(0, 1)$.
- **Amended formalization**: `Papers.arxiv_2508_17743.hookImmanantPoly_two_lapMatrix_deleteEdge` (`LaplacianApplications.lean`).

#### 4. Sign of $2\alpha$ in the $A_\alpha(G)$ single-edge-deletion polynomial recursion (`\label{the4.6}`(ii))
- **Source location**: `arXiv:2508.17743v1`, Section 4.1, `\label{the4.6}`(ii), line 926.
- **Note**: Line 926 prints $(2\alpha^2 + 2\alpha + 1)\Phi_{k-2}((A_\alpha)_{uv}(G))$. Substituting $\beta = \alpha$ and $\gamma = 1 - \alpha$ into `\label{thm1.1}`(ii) gives $\beta^2 + \gamma^2 = \alpha^2 + (1 - \alpha)^2 = 2\alpha^2 - 2\alpha + 1$, so the $+2\alpha$ term has the opposite sign.
- **Counterexample**: `Papers.arxiv_2508_17743.not_the4_6_printed_pathGraph_three` (`AdjacencyApplications.lean`) refutes the printed equality over $\mathbb{R}$ on the connected graph `pathGraph 3` along the edge $(0, 1)$ at $\alpha = 1/2 \in [0, 1]$ and $k = 3 \in [1, 3]$.
- **Amended formalization**: `Papers.arxiv_2508_17743.hookImmanantPoly_aAlphaMatrix_deleteEdge` (`AdjacencyApplications.lean`).

#### 5. Sign of $2\alpha$ in the $A_\alpha(G)$ single-edge-deletion hook-immanant recursion (`\label{the4.7}`(ii))
- **Source location**: `arXiv:2508.17743v1`, Section 4.2, `\label{the4.7}`(ii), line 1017.
- **Note**: Line 1017 prints $(2\alpha^2 + 2\alpha + 1)d_{k-2}((A_\alpha)_{uv}(G))$. As in `\label{the4.6}`(ii), $\beta^2 + \gamma^2 = \alpha^2 + (1 - \alpha)^2 = 2\alpha^2 - 2\alpha + 1$.
- **Counterexample**: `Papers.arxiv_2508_17743.not_the4_7_printed_pathGraph_three` (`ImmanantApplications.lean`) refutes the printed equality over $\mathbb{R}$ on `pathGraph 3` along the edge $(0, 1)$ at $\alpha = 1/2 \in [0, 1]$ and $k = 3 \in [1, 3]$.
- **Amended formalization**: `Papers.arxiv_2508_17743.hookImmanant_aAlphaMatrix_deleteEdge` (`ImmanantApplications.lean`).

### Typographical and Notation Notes

The following minor typesetting slips in `arXiv:2508.17743v1` do not affect the intended mathematical statements and are absorbed silently in the corresponding Lean theorems:
- **Section 2, `\label{cla3.1}` (lines 568–569)**: the summation conditions print $u \notin V(H)$ and $V(C) \cap V(H) = \emptyset$ for $u \notin V(R)$ and $V(C) \cap V(R) = \emptyset$ (as confirmed by `\label{equ3.1}` and `\label{equ3.9}`–`\label{equ3.10}`).
- **Section 1, `\label{thm1.4}`(i) (line 358)**: the left-hand side prints $d_k(H(G))$ instead of $d_k(H(\overrightarrow{G}))$, and line 360 writes $|V(C)|$ for $|V(\overrightarrow{C})|$.
- **Section 3, proof of `\label{thm1.3}`(i) (line 641)**: displays $\chi_{(k-1, 1^{n-k})}$ and $\chi_{(k, 1^{n-k-1})}$ in place of $\chi_{(k-l, 1^{n-k})}$ and $\chi_{(k, 1^{n-k-l})}$ (which appear in line 648).
- **Section 4.1, Guo et al. corollary (ii) (line 798)**: prints $\varphi(QL(G-e), x)$ for $\varphi(Q(G-e), x)$.
- **Section 4.1, `\label{the4.6}`(ii) (line 927)**: prints $H(A_\alpha)_{V(C)}(G)$ for $(A_\alpha)_{V(C)}(G)$.

## Source & Attribution

- **Title**: *Hook immanantal equalities for linear combination matrices of (di)graphs and their applications*
- **Author(s)**: Xiangshuai Dong, Tingzeng Wu, HongJian Lai
- **Copyright**: Copyright © 2025 Xiangshuai Dong, Tingzeng Wu, HongJian Lai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.17743 (`arXiv:2508.17743v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: All compiled mathematical items in Sections 1–5 and Tables 1–2 of `arXiv:2508.17743v1` are formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`SimpleGraph`, `Digraph`, `Matrix.immanant`, `Matrix.spechtImmanant`, `TauCeti.spechtChar`, `Nat.Partition.hookPartition`, `YoungDiagram.IsRimHook`, `SimpleGraph.SimpleCycle`, `SimpleGraph.signlessLapMatrix`).
- **Discrepancies & repairs**: Five compiled statement/proof discrepancies identified during formalization (the $0 \times 0$ Hamiltonian-cycle boundary value under literal zero-extension, directed $2$-cycles in the directed vertex-expansion proof, the printed $\Phi_2(L(G), x)$ edge-deletion formula, and the $+2\alpha$ sign in the $A_\alpha(G)$ edge-deletion formulas) are documented with compiling counterexamples over $\mathbb{R}$ and sharp verified repairs in `## Formalization Notes`.

## Module Map

| Module | Role | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2508_17743.lean`](Papers/arxiv_2508_17743/) | Umbrella export | Public re-export of all 14 modules |
| [`HookCharacter.lean`](Papers/arxiv_2508_17743/HookCharacter.lean) | Specht & hook characters | `permSpechtChar`, `permSpechtChar_eq_sum_rimHook`, `hookChar`, `hookChar_eq_add_of_partition_parts` |
| [`HookImmanant.lean`](Papers/arxiv_2508_17743/HookImmanant.lean) | Immanants, polynomials, additivity | `immanant_updateCol_add`, `immanant_updateRow_add`, `hookImmanant`, `hookImmanantLiteral`, `hookImmanantPoly`, `permanentPoly` |
| [`PrincipalSubmatrix.lean`](Papers/arxiv_2508_17743/PrincipalSubmatrix.lean) | Minors, diagonal updates, $k \in \{1, 2, n\}$ collapses | `principalSubmatrix`, `Matrix.single`, `hookImmanant_two_eq_principalSubmatrix`, `hookImmanantPoly_two_eq_charpoly` |
| [`GraphMatrices.lean`](Papers/arxiv_2508_17743/GraphMatrices.lean) | Graph/digraph matrices, deletions, bipartite conjugacy | `linearCombMatrix`, `aAlphaMatrix`, `digraphLinearCombMatrix`, `Digraph.deleteArc`, `induce_adjMatrix_eq_principalSubmatrix` |
| [`PermExpansion.lean`](Papers/arxiv_2508_17743/PermExpansion.lean) | Cycle-factor recursion & vertex permutation expansion | `hookChar_eq_add_subtypePerm_sameCycle`, `cycleOfEquiv`, `hookImmanantPoly_principalSubmatrix_expand_vertex_split_two` |
| [`UndirectedCycles.lean`](Papers/arxiv_2508_17743/UndirectedCycles.lean) | Undirected cycles, edge deletion, 2-to-1 fiber | `simpleCycleVerts`, `deleteEdgeSimpleCycleEquiv`, `sum_permCyclesThrough_eq_two_mul_sum_simpleCycles` |
| [`DirectedCycles.lean`](Papers/arxiv_2508_17743/DirectedCycles.lean) | Directed cycles, arc deletion, 1-to-1 fiber | `DirectedCycle`, `directedCycleEquivPerm`, `sum_digraphPermCyclesThrough_eq_sum_directedCycles`, `sum_allDirectedCycles_through_eq_deleteArc_add` |
| [`UndirectedRecursion.lean`](Papers/arxiv_2508_17743/UndirectedRecursion.lean) | Undirected polynomial recursions (`\label{cla3.1}`, trees) | `hookImmanantPoly_principalSubmatrix_linearCombMatrix_eq`, `hookImmanantPoly_linearCombMatrix_{expand_vertex,deleteEdge}`, tree specializations |
| [`UndirectedImmanant.lean`](Papers/arxiv_2508_17743/UndirectedImmanant.lean) | Undirected immanant recursions & counterexamples | `hookImmanant_linearCombMatrix_{expand_vertex,deleteEdge}`, tree specializations, `not_thm1_1_literal_empty_cycleGraph_three`, `not_thm1_2_literal_empty_cycleGraph_three` |
| [`DirectedRecursion.lean`](Papers/arxiv_2508_17743/DirectedRecursion.lean) | Directed recursions, collapses, counterexample | `hookImmanantPoly_digraphLinearCombMatrix_{expand_vertex,deleteArc}`, `hookImmanant_digraphLinearCombMatrix_{expand_vertex,deleteArc}`, `not_thm1_3_restrict_length_ge_three` |
| [`LaplacianApplications.lean`](Papers/arxiv_2508_17743/LaplacianApplications.lean) | Section 4.1 $L(G)$, $Q(G)$, bipartite equivalences | `hookImmanantPoly_{lapMatrix,signlessLapMatrix}_{expand_vertex,deleteEdge}`, `not_wu_hookImmanantPoly_two_lapMatrix_deleteEdge_printed`, `hookImmanantPoly_lapMatrix_eq_signlessLapMatrix_of_bipartite` |
| [`AdjacencyApplications.lean`](Papers/arxiv_2508_17743/AdjacencyApplications.lean) | Section 4.1 $A(G)$, $A_\alpha(G)$, Table 1 polynomials | `hookImmanantPoly_{adjMatrix,aAlphaMatrix}_{expand_vertex,deleteEdge}`, `not_the4_6_printed_pathGraph_three`, Table 1 $k \in \{1, 2, n\}$ identities |
| [`ImmanantApplications.lean`](Papers/arxiv_2508_17743/ImmanantApplications.lean) | Section 4.2 undirected immanants & Table 2 | `hookImmanant_{lapMatrix,signlessLapMatrix,adjMatrix,aAlphaMatrix}_{expand_vertex,deleteEdge}`, `not_the4_7_printed_pathGraph_three`, `det_*`, `permanent_*`, `hookImmanant_two_*` |
| [`DirectedApplications.lean`](Papers/arxiv_2508_17743/DirectedApplications.lean) | Directed Table 1 & Table 2 specializations | General-$k$, $k=1$, $k=2$, $k=\lvert V\rvert$ vertex/arc recursions for `digraphLapMatrix`, `digraphSignlessLapMatrix`, `D.adjMatrix`, `digraphAAlphaMatrix` |

## Correspondence with `arXiv:2508.17743v1`

- **Definitions & preliminaries (Section 1)**: `hookImmanant`, `hookImmanantLiteral`, `hookImmanantPoly`, `permanentPoly`, `linearCombMatrix`, `aAlphaMatrix`, `digraphLinearCombMatrix`, `Digraph.deleteArc`, `simpleCycleVerts`, `DirectedCycle`.
- **Murnaghan–Nakayama rule (`\label{lem2.1}`, `\label{equ2.1.1}`–`\label{equ2.1.3}`) & row additivity**: `permSpechtChar_eq_sum_rimHook`, `hookChar_eq_add_of_partition_parts`, `immanant_updateCol_add`, `immanant_updateRow_add`, `spechtImmanant_updateRow_add`.
- **Undirected polynomial & immanant recursions (`\label{cla3.1}`, tree corollary)**: `hookImmanantPoly_principalSubmatrix_linearCombMatrix_eq`, `hookImmanantPoly_principalSubmatrix_subgraph_linearCombMatrix`, `hookImmanantPoly_linearCombMatrix_{expand_vertex,deleteEdge,tree_expand_vertex,tree_deleteEdge}`, `hookImmanant_principalSubmatrix_linearCombMatrix_eq`, `hookImmanant_linearCombMatrix_{expand_vertex,deleteEdge,tree_expand_vertex,tree_deleteEdge}`.
- **Directed polynomial & immanant recursions**: `hookImmanantPoly_digraphLinearCombMatrix_{expand_vertex,deleteArc}`, `hookImmanant_digraphLinearCombMatrix_{expand_vertex,deleteArc}`.
- **Section 4.1 (`\label{coro4.1}`, Wu et al., Liu–Wu, Guo et al., Cvetković et al., Borowiecki–Jóźwiak)**: formalized in `LaplacianApplications.lean` and `AdjacencyApplications.lean` (with amended formulas for Wu et al. $\Phi_2(L(G), x)$ edge deletion and `\label{the4.6}`(ii)).
- **Section 4.2 & Tables 1–2 (`\label{coro4.2.1}`, Wu et al. $\mathrm{per}\,L(G)$, signless Laplacian)**: formalized across `ImmanantApplications.lean` (repaired `\label{the4.7}`(ii)), `LaplacianApplications.lean`, `AdjacencyApplications.lean`, and `DirectedApplications.lean`.

## Non-Vacuity Witnesses

Intended-domain non-vacuity and joint hypothesis satisfiability are established by concrete finite witnesses over $\mathbb{R}$ and arbitrary commutative rings:
- `exists_cycleGraph_three_deleteEdge_nonvacuous` (`cycleGraph 3`, connected graph with nonempty edge-cycle filter satisfying `\label{thm1.1}` and `\label{thm1.2}`),
- `exists_pathGraph_three_tree_witness` (`pathGraph 3`, tree witness satisfying both tree edge-deletion corollaries),
- `cycleGraph_four_bipartite_witness` (`cycleGraph 4`, connected bipartite graph with a 4-cycle satisfying `\label{coro4.5}` and `\label{cor4.13}`),
- `exists_directedCycle_directedCycle_fin2` & `hookImmanantPoly_digraphLinearCombMatrix_deleteArc_witness_fin2` (`directedCycle 2`, loopless digraph with a directed 2-cycle satisfying `\label{thm1.3}`(ii)),
- `exists_permCyclesThrough_nontrivial`, `exists_directedCycle_directedCycle_three`, and `not_exists_directedCycle_bot`.
