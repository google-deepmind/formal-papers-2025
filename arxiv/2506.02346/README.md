# A Practical Linear Time Algorithm for Optimal Tree Decomposition of Halin Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A Practical Linear Time Algorithm for Optimal Tree Decomposition of Halin Graphs* by J. A. Alejandro-Soto, Joel Antonio Trejo-Sanchez, and Carlos Segura (`arXiv:2506.02346`).

All definitions, algorithms, correctness proofs, linear complexity bounds, and witnesses are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Practical Linear Time Algorithm for Optimal Tree Decomposition of Halin Graphs*
- **Author(s)**: J. A. Alejandro-Soto, Joel Antonio Trejo-Sanchez, Carlos Segura
- **Copyright**: Copyright © 2025 J. A. Alejandro-Soto, Joel Antonio Trejo-Sanchez, Carlos Segura (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.02346 (`arXiv:2506.02346v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

A Halin graph $H = (V, E)$ is formed from a finite tree $S_k$ with $|V| \ge 4$ and no vertices of degree $2$, embedded in the plane, by adding a cycle $C$ joining the leaves of $S_k$ in the cyclic order around the unique outer face. This formalization represents a Halin graph by `Papers.arxiv_2506_02346.HalinGraph V`, carrying the skeleton tree `skeleton : SimpleGraph V` together with its genus-zero `PlanarRotation` embedding (from which `leafCycle` and `graph := skeleton ⊔ leafCycle` are canonically derived, matching Section 6, `main.tex:499`, *"for a Halin graph $H$ with skeleton $S_k$ and leaf cycle $C$"* — Step 1 of `H-Td` cites Eppstein's linear-time recognition algorithm to obtain $S_k$ and $C$ from a bare graph).

The formalization covers all theoretical results in Sections 3–6 and Appendices A–B of `arXiv:2506.02346` (Sections 7 and 8 present empirical runtime benchmarks and concluding remarks without formal theorems). Tree decompositions and treewidth reuse `SimpleGraph.TreeDecomposition`, `SimpleGraph.RootedTreeDecomposition`, `SimpleGraph.treewidth`, and `SimpleGraph.minDegree_le_treewidth` from `CslibFrontier`; DFS traversal in Proposition 1 reuses `Cslib.Algorithms.Lean.DFS.visit`; rooted-tree notions and genus-zero rotation systems reuse `PaperLib.Combinatorics.SimpleGraph.RootedTree` and `PaperLib.Combinatorics.StructuralDecomposition.PlanarRotation`. Two minor statement discrepancies in `arXiv:2506.02346` are documented with compiling counterexample theorems in [Formalization Notes](#formalization-notes).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2506_02346.lean` | Root module re-exporting all submodules |
| `Papers/arxiv_2506_02346/Defs.lean` | Section 3 preliminaries, Remarks 1–3, `HalinGraph`, `IsHalinGraph`, `leafCycle`, `three_le_treewidth` |
| `Papers/arxiv_2506_02346/AdjacencyOrder.lean` | Section 4 adjacency order, Definitions 1–4, contiguous subtree-leaf intervals, Proposition 1 |
| `Papers/arxiv_2506_02346/LinearPreprocess.lean` | Appendix A bottom-up climbing algorithms (`climbAssignX`, `climbBuildChildren`) with `≤ 2\|V\|` step bounds |
| `Papers/arxiv_2506_02346/AlmostHalin.lean` | Section 5 Definitions 5–8 (`AHType`, `IsWellDefinedAH`, `ahSubgraph`, `ahReps`, `StrictlySmallerAH`) and recursion lemmas |
| `Papers/arxiv_2506_02346/BagTree.lean` | Inductive `BagTree` carrier and verified conversion to `SimpleGraph.RootedTreeDecomposition` |
| `Papers/arxiv_2506_02346/Algorithm.lean` | `Ah-Td`, call digraph `ahCallEdge`, Corollary 1, `T(t, w, a, b)`, Propositions 2–4, Appendix B, `H-Td`, `treewidth_eq_three` |
| `Papers/arxiv_2506_02346/Witnesses.lean` | Concrete `K_4` and triangular prism witnesses, joint non-vacuity, and Formalization Note counterexamples |

## Main Results

Every declaration lives in `namespace Papers.arxiv_2506_02346`.

| Source item (`main.tex`) | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| Remark 1 (`rem:parentleaves`, L240–243) | `exists_vertex_all_children_leaves`, `exists_parent_with_children_all_leaves` | Every finite rooted tree has a vertex (and for `\|V\| ≥ 2`, an internal vertex) whose children are all leaves |
| Remark 2 (`rem:subtree_leaves_connected`, L252–255) | `HalinGraph.subtreeLeaves_connected_in_leafCycle` | Leaves of any rooted subtree form a connected path in `leafCycle` |
| Remark 3 (`remark:vertexdegree3`, L257–260) | `HalinGraph.exists_internal_degree_ge_three`, `HalinGraph.three_le_card_leafFinset` | Every Halin skeleton has an internal vertex of degree `≥ 3` and at least `3` leaves |
| Halin treewidth lower bound (Section 3) | `HalinGraph.three_le_degree`, `HalinGraph.three_le_treewidth` | Every vertex of a Halin graph has degree `≥ 3`, hence `3 ≤ H.graph.treewidth` |
| Proposition 1 (`TEO:ORDEN`, L284–302) | `AdjacencyOrder`, `AdjacencyOrder.ofRoot`, `proposition_adjacency_order` | Rearranged adjacency lists whose `Cslib` DFS from `r` visits leaves in leaf-cycle order |
| Definition 1 (`defi:adjnotation`, L315–318) | `AdjacencyOrder.childAt`, `AdjacencyOrder.lastChild` | $i$-th child $c_{v, i}$ and last child $c_{v, \infty}$ in adjacency order |
| Definition 2 (`defi:leafnotation`, L320–323) | `AdjacencyOrder.subtreeLeafAt`, `AdjacencyOrder.firstLeaf`, `AdjacencyOrder.lastLeaf` | $i$-th, first ($l_{v, 1}$), and last ($l_{v, \infty}$) leaf visited in $v$'s subtree |
| Definition 3 (`defi:leaveslabel`, L325–328) | `AdjacencyOrder.leafX`, `AdjacencyOrder.xMin`, `AdjacencyOrder.xMax` | Leaf $x$-values $x_v$, subtree intervals, and contiguity (`mem_subtreeLeaves_iff_xMin_le_le_xMax`) |
| Definition 4 (`defi:leafNxtPrv`, L332–335) | `AdjacencyOrder.nextLeaf`, `AdjacencyOrder.prevLeaf` | Cyclic successor $v^+$ and predecessor $v^-$ on the leaf cycle |
| Appendix A (`appendix:LinearTeo1`, L634–650) | `AdjacencyOrder.climbAssignX_correct_and_linear`, `AdjacencyOrder.climbBuildChildren_correct_and_linear` | Bottom-up climbing passes computing `xMin` and `sortedChildren` in `≤ 2 \|V\|` steps each |
| Definitions 5–6 (L350–360) | `AHType`, `AdjacencyOrder.omegaVertex`, `AdjacencyOrder.IsWellDefinedAH`, `AdjacencyOrder.ahSubgraph`, `AdjacencyOrder.ahGraph` | Almost Halin subgraphs $AH_1(v, i, j)$ and $AH_2(v, i, j)$ and well-definedness |
| Definition 7 (L369–371) | `AdjacencyOrder.ahReps` | Representative vertex set $\{v, l_{c_{v, i}, 1}, \omega_t(v, j)\}$ |
| Definition 8 (L373–375) | `AdjacencyOrder.StrictlySmallerAH` | Proper-subset order on Almost Halin vertex sets (see [Formalization Notes](#formalization-notes)) |
| Algorithm `Ah-Td` (L393–424) | `AdjacencyOrder.AHCall`, `AdjacencyOrder.ahTd`, `AdjacencyOrder.ahCallEdge` | Recursive tree-decomposition algorithm and induced call digraph $\mathbb{G}$ |
| Proposition 2 (`AH-Linear`, L426–432) | `AdjacencyOrder.ahCallsAtRoot_spec`, `AdjacencyOrder.proposition_ah_linear` | Exact call counts `2(j - i + 1) - 1` at `v` and `2 δ_c(u) - 1` at other internal `u`; `≤ 2 \|V(AH_t)\|` calls and `≤ 4 \|V(AH_t)\|` bag-tree nodes |
| Corollary 1 (`Coro:NoCiclos`, L434–437) | `AdjacencyOrder.ahCallEdge_acyclic`, `AdjacencyOrder.wellFounded_ahCallEdge` | The call digraph $\mathbb{G}$ is acyclic and well-founded |
| Notation $T(t, w, a, b)$ (L441–443) | `AdjacencyOrder.LocalGadget`, `AdjacencyOrder.ahLocalGadget` | Local gadget of nodes $R, S, A, B$ created in a call to `Ah-Td` |
| Proposition 3 (`AH-TreeDecomposition`, L445–487) | `AdjacencyOrder.ahTdRootedDecomp`, `AdjacencyOrder.ahTdDecomp`, `AdjacencyOrder.proposition_ah_treeDecomposition` | `Ah-Td` outputs a valid tree decomposition of $AH_t(v, i, j)$ of width `≤ 3` (sharp repair; see [Formalization Notes](#formalization-notes)) |
| Appendix B (`appendix:BaseCase`, L651–660) | `AdjacencyOrder.appendixB_baseCase` | Base case ($i = j$ and $h(c_{v, i}) = 0$) returns a single bag equal to `ahReps`, of width `2` (`AH_1`) or `1` (`AH_2`) |
| Algorithm `H-Td` & Proposition 4 (L502–514) | `HalinGraph.hTd`, `HalinGraph.hTdDecomp`, `HalinGraph.proposition_hTd_optimal_linear`, `HalinGraph.treewidth_eq_three`, `IsHalinGraph.treewidth_eq_three` | `H-Td(H)` computes an optimal tree decomposition of exact width `3` in linear time (`≤ 2 \|V\|` preprocessing steps, `≤ 2 \|V\|` `Ah-Td` calls, `≤ 4 \|V\|` bag-tree nodes), establishing `treewidth = 3` for every Halin graph |
| Non-degenerate witnesses | `k4Halin`, `k4_isHalin_and_treewidth`, `prismHalin`, `prismHalin_joint_witness` | Concrete Halin graphs (`K_4` and triangular prism `K_3 □ K_2`) jointly inhabiting all structures and exercising all three branches of `Ah-Td` |

## Formalization Notes

Two minor statement discrepancies in `arXiv:2506.02346` were identified during formalization; both are witnessed by compiling counterexample theorems under standard Lean axioms, and all downstream results hold unconditionally:

1. **Exact width vs. width at most three in Proposition 3 (`AH-TreeDecomposition`, `main.tex:445-448`, `arXiv:2506.02346`).**
   Proposition 3 states that `Ah-Td(t, v, i, j)` computes a tree decomposition of $AH_t(v, i, j)$ *"of width three"*, while its proof (`main.tex:486`) bounds each bag size by at most four (`width ≤ 3`). In the base case ($i = j$ and $h(c_{v, i}) = 0$; Appendix B, `main.tex:659`), `Ah-Td` returns a single node whose bag is the set of representatives of $AH_t(v, i, i)$, which has cardinality `3` (width `2`) for $AH_1$ and cardinality `2` (width `1`) for $AH_2$. The counterexample theorem `Papers.arxiv_2506_02346.exists_wellDefined_ahTd_width_ne_three` exhibits well-defined $AH_1$ and $AH_2$ calls on `k4Halin` (`K_4`) whose `Ah-Td` decompositions have widths `2` and `1`, respectively. Accordingly, `Papers.arxiv_2506_02346.AdjacencyOrder.proposition_ah_treeDecomposition` proves the sharp bound `width ≤ 3`. For full Halin graphs (`H-Td`, Proposition 4), combining `width ≤ 3` with the lower bound `3 ≤ H.graph.treewidth` (`HalinGraph.three_le_treewidth`) yields the exact equality `width = 3` in `Papers.arxiv_2506_02346.HalinGraph.proposition_hTd_optimal_linear`.

2. **Strict vertex-set inclusion in Definition 8 and the recursive termination argument (`main.tex:373-375, 378, 431, 469`, `arXiv:2506.02346`).**
   Definition 8 defines a well-defined $AH_s(w, k, l)$ to be *strictly smaller* than $AH_t(v, i, j)$ when its vertex set is a proper subset of the latter's, and the paper states (`main.tex:378, 431, 469`) that every recursive call of `Ah-Td` operates on strictly smaller Almost Halin subgraphs. When `t = 2`, `j = i + 1`, and the child $c_{v, i + 1}$ is a leaf, the extra boundary vertex $\omega_1(v, i) = l_{c_{v, i}, \infty}^+$ of the left recursive call $AH_1(v, i, i)$ is $c_{v, i + 1}$ itself, so $V(AH_1(v, i, i)) = V(AH_2(v, i, i + 1))$ (`Papers.arxiv_2506_02346.AdjacencyOrder.ahVerts_left_eq_of_leaf_next`). The counterexample theorem `Papers.arxiv_2506_02346.exists_recursive_call_not_strictlySmaller` exhibits this edge on `k4Halin` where `ahCallEdge c₁ c₂` holds yet `¬ StrictlySmallerAH ...`. Termination, acyclicity (Corollary 1), linear call counts (Proposition 2), and correctness (Propositions 3 and 4) hold unconditionally using the skeleton-block cardinality measure `ahMeasure` (`|V_0(v, i, j)|`), which strictly decreases along every edge of `ahCallEdge` (`AdjacencyOrder.ahMeasure_lt_of_ahCallEdge`).
