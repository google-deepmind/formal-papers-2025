# Formalization of `arXiv:2505.10789`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Bandwidth vs BFS Width in Matrix Reordering, Graph Reconstruction, and Graph Drawing** by David Eppstein, Michael T. Goodrich, and Songyu Liu (`arXiv:2505.10789`).

Every compiled definition, claim, lemma, theorem, corollary, and algorithm in `main.tex` is formalized in `namespace Papers.arxiv_2505_10789` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, `native_decide`, or custom axioms.

## Source & Attribution

- **Title**: *Bandwidth vs BFS Width in Matrix Reordering, Graph Reconstruction, and Graph Drawing*
- **Author(s)**: David Eppstein, Michael T. Goodrich, Songyu Liu
- **Copyright**: \Copyright{David Eppstein, Michael T. Goodrich, and Songyu (Alfred) Liu}
- **Source**: https://arxiv.org/abs/2505.10789 (`arXiv:2505.10789`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv_2505_10789.lean` — Top-level umbrella module re-exporting all seven submodules.
- `Papers/arxiv_2505_10789/Defs.lean` — Core definitions of graph layerings (`IsLayering`, `layeringWidth`), BFS layers (`bfsLayer`), root-dependent / maximum / minimum BFS width (`bfsWidthFrom`, `bfsWidth`, `minBfsWidth`), linear layout bandwidth (`layoutBandwidth`), graph bandwidth (`HasBandwidthLe`, `bandwidth`), local density (`closedBallExcl`, `localDensity`), caterpillar trees (`IsCaterpillarTree`), and forward/reverse BFS-layering layouts (`IsBfsLayeringLayout`, `IsReverseBfsLayeringLayout`).
- `Papers/arxiv_2505_10789/Preliminaries.lean` — Section 2 degree and local-density lower bounds on bandwidth (Claims 1–2), caterpillar tree BFS-width bound, linear upper bound of bandwidth by BFS width (`thm:forward`, `cor:forward`), and the treewidth-1 star separation.
- `Papers/arxiv_2505_10789/SqrtSeparation.lean` — Section 2 $\Theta(\sqrt{n})$ bandwidth vs $\Theta(n)$ BFS-width separation on explicit rooted trees (`sqrtSepGraph`).
- `Papers/arxiv_2505_10789/LowerBound.lean` — Section 3 inductive tree family (`LevelVert`, `levelTree`, `levelLayout`, `levelBwBound`) and polylogarithmic BFS-width lower bound (`theorem:lower`).
- `Papers/arxiv_2505_10789/LowerBoundMin.lean` — Section 3 doubled tree lower bound for minimum BFS width (`doubleLevelTree`, `theorem:lower-bfsw-min`) and $\Omega(\log n)$ BFS-width ratio for binary trees (`theorem:ratio`).
- `Papers/arxiv_2505_10789/UpperBound.lean` — Section 4 base case (`bfsWidth_le_two_of_bandwidth_le_one`), truncated BFS spanning tree (`exists_truncated_bfs_tree`), spine-removal bandwidth drop lemma, active-subtree counting lemma (`lemma:number`), and polylogarithmic upper bound on BFS width (`theorem:upper`).
- `Papers/arxiv_2505_10789/Applications.lean` — Section 5 applications to Cuthill–McKee and reverse Cuthill–McKee matrix reordering (`thm:cm-bfsw`, `thm:cut1`, `thm:cut2`), deterministic distance-query graph reconstruction (Algorithm 1, `thm:reconstruct`, and bounded-bandwidth corollary), and BFS-layering arc diagrams, plus concrete non-degenerate joint non-vacuity witnesses (`witness_pathGraph_four_applications`).

## Upstream Library Reuse

- `Mathlib.Combinatorics.SimpleGraph.{Basic,Finite,Metric,Acyclic,Paths,Connectivity.Connected,Hasse}` — finite simple graphs, `edist`, `dist`, `IsTree`, `pathGraph`, `Walk.IsPath`, `Walk.bypass`.
- `Mathlib.LinearAlgebra.Matrix.{Permutation,Symmetric}` — permutation matrices `Equiv.Perm.permMatrix` and symmetric matrices `Matrix.IsSymm`.
- `CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic` — `SimpleGraph.parentTree`, `parentTree_isTree`, `IsTree.pathTo`, `IsTree.parent`, `IsTree.adj_parent`, `IsTree.length_pathTo_parent`.
- `CslibFrontier.Foundations.Combinatorics.SimpleGraph.Metric` — `Adj.edist_le_edist_add_one`, `exists_adj_edist_eq_of_edist_eq_add_one`.
- `CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.{Basic,Bounds}` — `SimpleGraph.treewidth` and `treewidth_le_one_iff` for the Section 2 treewidth-1 separation.

## Paper-to-Lean Declaration Map

| Paper Item | Source Location | Lean Declaration (`Papers.arxiv_2505_10789.*`) | Notes |
| --- | --- | --- | --- |
| Graph bandwidth $\mathbf{bw}(G)$ | `main.tex:142-146` | `layoutBandwidth`, `HasBandwidthLe`, `bandwidth` | Exact minimum over bijections $V \simeq \mathrm{Fin}\,n$ |
| Layering & BFS width $\mathbf{bfsw}(G,v)$, $\mathbf{bfsw}(G)$, $\mathbf{bfsw}_{\min}(G)$ | `main.tex:255-268` | `IsLayering`, `layeringWidth`, `bfsLayer`, `bfsWidthFrom`, `bfsWidth`, `minBfsWidth` | Exact layer cardinalities and $\max$/$\min$ over roots |
| Claim 1 (Degree lower bound) | `main.tex:284-287` | `degree_le_two_mul_bandwidth`, `ceil_maxDegree_div_two_le_bandwidth`, `maxDegree_le_two_mul_bandwidth` | Proves $\lceil \Delta(G)/2 \rceil \le \mathbf{bw}(G)$ |
| Claim 2 (Local density lower bound) | `main.tex:288-290` | `closedBallExcl`, `localDensity`, `localDensity_le_bandwidth` | Proves $\max_{v, d \ge 1} \lceil |N(v,d)|/(2d) \rceil \le \mathbf{bw}(G)$ |
| Caterpillar BFS-width bound | `main.tex:294-312` | `IsCaterpillarTree`, `bfsWidth_le_of_isCaterpillarTree` | $\mathbf{bfsw}(T) \le 2(\Delta(T) - 1)$ for caterpillars with $\Delta(T) \ge 2$ |
| Theorem `thm:forward` (Bandwidth vs. $\mathbf{bfsw}_{\min}$) | `main.tex:321-340` | `layoutBandwidth_le_two_mul_bfsWidthFrom_sub_one`, `bandwidth_le_two_mul_minBfsWidth_sub_one` | $\mathbf{bw}(G) \le 2\mathbf{bfsw}_{\min}(G) - 1$ for connected $G$ |
| Corollary `cor:forward` (Bandwidth vs. $\mathbf{bfsw}$) | `main.tex:344-347` | `bandwidth_le_two_mul_bfsWidth_sub_one` | $\mathbf{bw}(G) \le 2\mathbf{bfsw}(G) - 1$ (including disconnected $G$) |
| Treewidth-1 separation | `main.tex:387-398` | `exists_graph_treewidth_one_bfsWidth_linear` | Star graphs ($n \ge 3$) with $\mathbf{tw}(G) = 1$, $\mathbf{bfsw}(G) = n - 1$, $\mathbf{bfsw}_{\min}(G) = n - 2$ |
| $\Theta(\sqrt{n})$ vs. $\Theta(n)$ tree separation | `main.tex:358-369` | `sqrtSepGraph`, `isTree_sqrtSepGraph`, `exists_graph_bandwidth_sqrt_bfsWidth_linear` | Explicit $n$-vertex trees ($n \ge 9$) with $\mathbf{bw} = \Theta(\sqrt{n})$, $\mathbf{bfsw} = \Theta(n)$, and $\mathbf{bfsw}_{\min} = \Theta(n)$ |
| Inductive tree family $T_{\ell, j}$ | `main.tex:425-543` | `LevelVert`, `levelTree`, `levelLayout`, `levelBwBound`, `levelTree_isTree`, `levelTree_bandwidth_le`, `choose_le_ncard_bfsLayer_levelTree` | $(\ell+1) \cdot 2^j$ vertices, constant bandwidth $\le \mathrm{levelBwBound}\,\ell$, widest layer $\ge \binom{j}{\ell}$ |
| Theorem `theorem:lower` | `main.tex:548-655` | `exists_tree_bounded_bandwidth_polylog_bfsWidth` | Arbitrarily large trees with $\mathbf{bw}(T) \le B_k$ and $\mathbf{bfsw}(T) \ge c_k \log^k n$ |
| Theorem `theorem:lower-bfsw-min` | `main.tex:660-673` | `doubleLevelTree`, `doubleLevelTree_isTree`, `doubleLevelTree_bandwidth_le`, `choose_le_minBfsWidth_doubleLevelTree`, `exists_tree_bounded_bandwidth_polylog_minBfsWidth` | Arbitrarily large trees with $\mathbf{bw}(T) \le B_k$ and $\mathbf{bfsw}_{\min}(T) \ge c_k \log^k n$ |
| Theorem `theorem:ratio` | `main.tex:675-693` | `levelTree_one_maxDegree_le_three`, `bfsWidthFrom_levelTree_one_right_le_two`, `exists_binary_tree_bfsWidth_ratio_log` | Binary trees (max degree $\le 3$) with $\mathbf{bfsw}(T)/\mathbf{bfsw}_{\min}(T) = \Omega(\log n)$ |
| Lemma `lemma:number` | `main.tex:774-793` | `ncard_activePortals_le` | At most $2(5k+1)(\lfloor \log_2 n \rfloor + 1)$ off-spine subtrees reach the widest layer |
| Spine-removal bandwidth lemma | `main.tex:799-807` | `bandwidth_induce_le_sub_one_of_disjoint_spine` | Removing left and right spines drops bandwidth of every off-spine induced subgraph by at least $1$ |
| Theorem `theorem:upper` | `main.tex:811-815` | `bfsWidth_le_two_of_bandwidth_le_one`, `exists_truncated_bfs_tree`, `bfsWidth_le_polylog_nat`, `bfsWidth_le_polylog_real` | For $k \ge 1$ and $\mathbf{bw}(G) \le k$, $\mathbf{bfsw}(G) = O(\log^{k-1} n)$ |
| Theorem `thm:cm-bfsw` | `main.tex:831-841` | `matrixBandwidth`, `nonzeroGraph`, `matrixBandwidth_permMatrix_conj`, `cuthillMcKee_bandwidth_bounds` | $\mathbf{bfsw}(G,v) \le \mathbf{bw}(PAP^T) \le 2\mathbf{bfsw}(G,v) - 1$ for every CM / RCM ordering ($n \ge 2$, connected $G$) |
| Theorem `thm:cut1` | `main.tex:845-848` | `cuthillMcKee_bandwidth_polylog` | Bounded optimal bandwidth implies $O(\log^{k-1} n)$ CM / RCM bandwidth |
| Theorem `thm:cut2` | `main.tex:857-860` | `exists_matrix_bounded_bandwidth_cuthillMcKee_polylog` | Arbitrarily large symmetric matrices of bounded bandwidth with $\Omega(\log^k n)$ CM / RCM bandwidth from every root |
| Algorithm 1 & Theorem `thm:reconstruct` | `main.tex:871-898` | `graphDistOracle`, `reconstructPhase1Queries`, `reconstructCandidatePairs`, `reconstructQueries`, `reconstructGraphFromOracle`, `reconstructGraphFromOracle_congr`, `reconstructGraphFromOracle_eq_self`, `reconstructQueries_card_le` | Oracle-local deterministic reconstruction with $\le (n-1) + (n-1)(3B-1)/2 \le 2nB$ distance queries |
| Reconstruction Corollary | `main.tex:900-906` | `reconstructQueries_card_le_of_bandwidth_le` | Deterministic $O(n \log^{b-1} n)$ distance-query reconstruction for $\mathbf{bw}(G) \le b$ |
| Graph Drawing Theorem (Arc Diagrams) | `main.tex:927-929` | `arcDiagramHeight`, `HasArcDiagramOfHeightLe`, `arcDiagramHeight_bfsLayering_polylog` | Bounded arc-diagram height $h \in \mathbb{R}$ implies $O(\log^{\lfloor 2h \rfloor - 1} n)$ height for any BFS-layering arc diagram |

## Standing Conventions and Edge-Case Notes

- **Connectedness**: As in `main.tex:260-265`, BFS layering results (`thm:forward`, `thm:cm-bfsw`, `thm:cut1`, `thm:reconstruct`, and the arc-diagram theorem) take `G.Connected` explicitly so that BFS layers partition the vertex set. `cor:forward` (`bandwidth_le_two_mul_bfsWidth_sub_one`) and `theorem:upper` (`bfsWidth_le_polylog_nat`, `bfsWidth_le_polylog_real`) hold without assuming connectedness.
- **Small-$n$ boundaries**: Explicit small-size hypotheses are retained where mathematically required: `3 ≤ n` for the star treewidth-1 separation (`n = 2` gives $K_2$, which has $\mathbf{bfsw}_{\min} = 1$), `2 ≤ n` for the lower bound of `thm:cm-bfsw` (a $1 \times 1$ matrix has bandwidth $0$ while $\mathbf{bfsw}(K_1, v) = 1$), and `2 ≤ n` for real-logarithm asymptotic bounds (since $\log 1 = 0$; `bfsWidth_le_polylog_nat` gives the exact non-asymptotic `Nat.log 2 n + 1` bound for all `n`).
- **Level indexing in Section 3**: `LevelVert ℓ j` uses 0-based index `ℓ` (corresponding to the paper's level `ℓ + 1`), so `levelTree k j` has constant bandwidth `≤ levelBwBound k` and widest layer size `≥ Nat.choose j k = Ω(log^k n)`, directly proving the stated `Ω(log^k n)` exponent for every `k : ℕ`.
