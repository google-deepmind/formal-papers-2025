# Vertex-Based Localization of Erdős–Gallai Theorems for Paths and Cycles (`arxiv-2504.01501`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `0`-`sorry` Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms of:

> Rajat Adak and L. Sunil Chandran,
> *Vertex-Based Localization of Erdős–Gallai Theorems for Paths and Cycles*,
> `arXiv:2504.01501` (2025).

## Formalization Notes

1. **One-vertex boundary case in the equality characterization of Theorem 1.3 and Section 2.1 (`eq:clas`)** (`main.tex`, lines 93–97 and lines 214–219):
   - **Compiled statement**: Theorem 1.3 states that for a simple graph $G$ with $n$ vertices and circumference at most $k$, $|E(G)| \le k(n - 1)/2$, with equality if and only if $G$ is connected and all its blocks are complete graphs of order $k$. Section 2.1 (line 219) deduces this from Theorem 2.2 by noting that equality in the second step holds iff $c(v) = k$ for all $v \in V(G) \setminus \{u\}$, and inferring $c(u) = k$.
   - **Boundary discrepancy**: When $n = 1$ (the one-vertex graph $G = K_1$), $G$ is nonempty, connected, and has circumference at most $k$ for every $k \ge 2$ (having no cycles, so $c(u) = 2 \le k$). Equality $|E(K_1)| = 0 = k(1 - 1)/2$ holds for every $k \ge 2$ (and $V(G) \setminus \{u\} = \emptyset$ makes $c(v) = k$ on $V(G) \setminus \{u\}$ vacuous), yet the unique block of $K_1$ has order $1 \neq k$.
   - **Counterexample**: Formalized in `Papers/arxiv_2504_01501/CycleRecovery.lean` as `Papers.arxiv_2504_01501.not_erdos_gallai_cycle_extremal_iff_of_card_eq_one`.
   - **Formalization**: The inequality holds for all finite nonempty graphs (`n ≥ 1`, `k ≥ 2`) in `Papers.arxiv_2504_01501.erdos_gallai_cycle_bound_of_localized`, and the full equality characterization holds for `n ≥ 2` (`k ≥ 2`) in `Papers.arxiv_2504_01501.erdos_gallai_cycle_of_localized`.

## Source & Attribution

- **Title**: *Vertex-Based Localization of Erdős-Gallai Theorems for Paths and Cycles*
- **Author(s)**: Rajat Adak, L. Sunil Chandran
- **Copyright**: Copyright © 2025 Rajat Adak, L. Sunil Chandran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.01501 (`arXiv:2504.01501v2`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Upstream Carriers

Built directly on `Mathlib` (`SimpleGraph`, `SimpleGraph.Walk`, `SimpleGraph.Walk.IsPath`, `SimpleGraph.Walk.IsCycle`, `SimpleGraph.IsClique`, `SimpleGraph.Connected`, `SimpleGraph.ConnectedComponent`), `TauCeti` (`SimpleGraph.IsBlock`, `SimpleGraph.BlockVertex`, `SimpleGraph.CutVertex`, `SimpleGraph.BlockCutVertex`, `SimpleGraph.blockCutGraph`, `SimpleGraph.blockCutGraph_isAcyclic`, `SimpleGraph.blockCutGraph_isTree_iff`), and `PaperLib` (`SimpleGraph.IsPathGraphFree`, `SimpleGraph.IsLongCycleFree`, `SimpleGraph.Walk.IsCycle.exists_isPath_from_mem_support`).

## Module Architecture

| Module | Scope |
|:--- |:--- |
| `Papers/arxiv_2504_01501.lean` | Public re-export umbrella for the formalization. |
| `Papers/arxiv_2504_01501/Defs.lean` | Vertex-localized path weight `p(v)` (`vertexPathWeight`), vertex-localized cycle weight `c(v)` (`vertexCycleWeight`), circumference `graphCircumference` and `circumferenceVertex`, block graphs (`IsBlockGraph`), parent-dominated block graphs (`IsParentDominatedBlockGraph`), and concrete non-vacuity witnesses. |
| `Papers/arxiv_2504_01501/PathLocalization.lean` | Complete proof of Theorem 2.1 by strong induction on `|V(G)|`, extremal clique-component characterization, and recovery of the classical Erdős–Gallai path theorem. |
| `Papers/arxiv_2504_01501/Transforms.lean` | Simple transforms (`IsSimpleTransform`), transform equivalence (`TransformRel`), terminal vertex sets `L(G, P, v₀)`, `L⁰(G, P, v₀)`, `L*(G, P, v₀)`, twin map `tw(v)`, modified path families `𝒯_v`, exterior neighbors `S_v`, and Lemma `same_c(v)_twins`. |
| `Papers/arxiv_2504_01501/Pivots.lean` | Pivot vertex `w(P_v) = Pred_v(c(v) - 1)`, prefix/suffix decompositions `Front`/`Back`/`Front*`/`Back*`, Lemma `No_early_nbr`, prefix invariance (`till i`), Corollary `L in back`, and Lemma `|L| = |L_v|`. |
| `Papers/arxiv_2504_01501/CycleBound.lean` | Incident edge decompositions `E*(L*)`, exterior neighbor bound `|S_v| ≤ c(v) - |L|`, degree bound `d(v) ≤ |L|`, and single-step edge bound `2 |E*(L*)| ≤ ∑_{v ∈ L*} c(v)`. |
| `Papers/arxiv_2504_01501/CycleTightness.lean` | Iterated terminal-set peeling inequality for Theorem 2.2, tightness conditions (`c(v) = |L| + |S_v|`, `d(v) = |L|`, `c_i(v) = c(v)`), connectivity of extremal graphs (`connected`), and `|L| ≥ 2` when `δ(G) ≥ 2`. |
| `Papers/arxiv_2504_01501/CycleExtremal.lean` | Immediate-successor characterization `N^+_{P_v}(v) = L* ∩ Back(P_v)`, hole-free paths (`nohole`), invariance of `c(v)`, `w`, and `S` across `L*`, Clique Structure (`cl:clique`, `|S| = 1`), and Alternating Structure (`cl:alt`, `S = N(x)`, `|S| > 1`). |
| `Papers/arxiv_2504_01501/CycleNoAltHelpers.lean` | Cyclic walk lists (`IsCyclicWalkList`), `2`-branch exclusion on `S \ {w}` (`cl:branch`), early-prefix adjacency exclusion (`cl:nbr`), and longest cycle `C` in `G \ L*` intersecting `S \ {w}`. |
| `Papers/arxiv_2504_01501/CycleNoAltCase1.lean` | Exclusion of Case 1 (`|S| > 1` with two consecutive vertices of `C` outside `S`), covering Subcase 1.1 (`p₁ ∉ V(P_v)`) and Subcase 1.2 (`p₁ = Pred_w(1)`). |
| `Papers/arxiv_2504_01501/CycleNoAltReroute.lean` | Alternating cycle partition and path-rerouting contradiction lemmas for Case 2 (`|S| > 1`). |
| `Papers/arxiv_2504_01501/CycleNoAlt.lean` | Exclusion of Case 2 (Subcases 2.1 and 2.2) and final impossibility of `|S| > 1` in extremal graphs for Theorem 2.2. |
| `Papers/arxiv_2504_01501/BlockGraphWeights.lean` | Block containment of cycles, exact cycle weight formula `c(v) = max_{B ∋ v} |V(B)|` in block graphs, root re-rooting on maximum blocks, and sufficiency ("If part") of Theorem 2.2 for parent-dominated block graphs. |
| `Papers/arxiv_2504_01501/LeafBlockAttach.lean` | Block-cut tree preservation when attaching a leaf clique `insert w L` at a cut vertex `w` to a parent-dominated block graph. |
| `Papers/arxiv_2504_01501/CycleLocalization.lean` | Necessity ("Only if part") of Theorem 2.2 via strong induction on `|V(G)|`, and complete Theorem 2.2. |
| `Papers/arxiv_2504_01501/CycleRecovery.lean` | Section 2.1 recovery of the classical Erdős–Gallai cycle theorem (`\label{th:clas}` and Equation `eq:clas`), plus the `n = 1` boundary counterexample documented in `## Formalization Notes`. |

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Definition 1.8 (line 139): block graph | `Defs.lean` | `IsBlockGraph`, `isBlockGraph_def`, `isBlockGraph_iff` |
| Remark 1.9 & Definition 1.10 (lines 149–158): block tree and parent-dominated block graph | `Defs.lean` | `IsParentDominatedBlockGraph`, `isParentDominatedBlockGraph_def`, `IsParentDominatedBlockGraph.isBlockGraph`, `isParentDominatedBlockGraph_top`, `nonvacuity_top_fin_three` |
| Section 2, line 183: vertex path weight `p(v)` | `Defs.lean` | `pathLengthsAt`, `vertexPathWeight`, `vertexPathWeight_def`, `le_vertexPathWeight`, `exists_isPath_length_eq_vertexPathWeight`, `vertexPathWeight_le_iff`, `vertexPathWeight_lt_card`, `vertexPathWeight_mono_of_le`, `vertexPathWeight_induce_le`, `Iso.vertexPathWeight_eq`, `vertexPathWeight_bot`, `vertexPathWeight_top` |
| Theorem 2.1 (`\label{th:main:path}`, lines 186–192) & Section 2.3 (lines 769–825): `|E(G)| ≤ ∑_{v ∈ V(G)} p(v)/2` with equality iff every component of `G` is a clique | `PathLocalization.lean` | `AllComponentsCliques`, `two_mul_card_edgeFinset_eq_sum_of_allComponentsCliques`, `two_mul_card_edgeFinset_le_sum_vertexPathWeight`, `card_edgeFinset_le_sum_vertexPathWeight_div_two`, `two_mul_card_edgeFinset_eq_sum_iff_forall_component_isClique`, `localized_erdos_gallai_path` |
| Section 2, line 195: vertex cycle weight `c(v)` and circumference `c(u)` | `Defs.lean` | `cycleLengthsAt`, `vertexCycleWeight`, `vertexCycleWeight_def`, `two_le_vertexCycleWeight`, `le_vertexCycleWeight`, `exists_isCycle_of_two_lt_vertexCycleWeight`, `vertexCycleWeight_eq_two_iff`, `vertexCycleWeight_le_iff`, `exists_isPath_from_length_eq_vertexCycleWeight_sub_one`, `vertexCycleWeight_mono_of_le`, `vertexCycleWeight_induce_le`, `Iso.vertexCycleWeight_eq`, `IsAcyclic.vertexCycleWeight_eq_two`, `graphCircumference`, `graphCircumference_def`, `circumferenceVertex`, `vertexCycleWeight_le_graphCircumference`, `vertexCycleWeight_circumferenceVertex` |
| Theorem 2.2 (`\label{th:main}`, lines 199–203): `|E(G)| ≤ ∑_{v ∈ V(G)} c(v)/2 - c(u)/2` with equality iff `G` is a parent-dominated block graph | `CycleLocalization.lean` | `two_mul_card_edgeFinset_eq_sum_iff_isParentDominatedBlockGraph`, `localized_erdos_gallai_cycle` |
| Section 2.1, Equation (3) (`recover`, lines 207–211) & Theorem 1.2 (`\label{thm:path}`, lines 85–91): recovery of classical Erdős–Gallai path theorem | `PathLocalization.lean` | `erdos_gallai_path_of_localized` |
| Section 2.1, Equation (4) (`eq:clas`, lines 214–219) & Theorem 1.3 (`\label{th:clas}`, lines 93–97): recovery of classical Erdős–Gallai cycle theorem (with `n = 1` boundary note in `## Formalization Notes`) | `CycleRecovery.lean` | `erdos_gallai_cycle_bound_of_localized`, `erdos_gallai_cycle_of_localized`, `not_erdos_gallai_cycle_extremal_iff_of_card_eq_one` |
| Section 2.2.1, unnumbered Notation (line 230), Definitions 2.3 & 2.5, Remarks 2.4 (`st_inv`) & 2.6 (lines 248–264): simple transforms and transform set `𝒯(G, P, v₀)` | `Transforms.lean` | `IsGraphPath`, `IsLongestStartPath`, `simpleTransformList`, `IsSimpleTransform`, `IsSimpleTransform.symm`, `TransformRel`, `TransformRel.symm` |
| Section 2.2.1, unnumbered Notation items (1)–(6) (lines 265–284): `L(G, P, v₀)`, `L⁰(G, P, v₀)`, `L*(G, P, v₀)`, `tw(v)`, `𝒯_v`, `S_v` | `Transforms.lean` | `terminalSet`, `twinTerminalSet`, `extTerminalSet`, `twinVertex`, `isTerminalPath`, `extNeighbors` |
| Section 2.2.2, Lemma 2.7 (`same_c(v)_twins`, lines 293–302): `c(v) = c(tw(v))` for `v ∈ L⁰(G, P, v₀)` | `Transforms.lean` | `vertexCycleWeight_twinVertex` |
| Section 2.2.1, unnumbered Notation items (7)–(9) (lines 285–288): pivot `w(P_v)` and `Front`/`Back`/`Front*`/`Back*` | `Pivots.lean` | `pivotIndex`, `pivotVertex`, `frontList`, `backList`, `frontStarList`, `backStarList`, `no_neighbor_before_pivot`, `mem_backStarList_of_adj` |
| Section 2.2.2, Lemma 2.8 (`No_early_nbr`) & Remark 2.9 (`till i`, lines 303–317): no early neighbor and prefix invariance | `Pivots.lean` | `minExtTerminalWeight`, `transformRel_take_invariant`, `terminalPath_take_invariant`, `no_early_neighbor` |
| Section 2.2.2, Corollary 2.10 (`L in back`) & Lemma 2.12 (`|L| = |L_v|`, lines 318–348): `L* ∩ V(Front*(P_v)) = ∅` and `|L* ∩ V(Back(P_v))| = |L(G, P, v₀)|` | `Pivots.lean` | `disjoint_extTerminalSet_frontStar`, `mem_backList_of_mem_extTerminalSet`, `card_extTerminalSet_inter_backList` |
| Section 2.2.3, Equations (7)–(10) (`eq:1`–`eq:4`, lines 354–373): single-step incident edge bound `|E*(L*)| ≤ ∑_{v ∈ L*} c(v)/2` | `CycleBound.lean` | `incidentEdges`, `two_mul_card_incidentEdges_eq_sum`, `card_extNeighbors_le`, `degree_le_card_terminalSet`, `two_mul_card_incidentEdges_extTerminalSet_le` |
| Section 2.2.3, Equations (11)–(13) (`eq:(8)`, `eq:(9)`, `main inequation`) & Remark 2.13 (`u notin L`, lines 374–411): peeling algorithm and inequality of Theorem 2.2 | `CycleTightness.lean` | `two_mul_card_edgeFinset_le_sum_vertexCycleWeight_sub`, `card_edgeFinset_le_sum_vertexCycleWeight_sub_div_two` |
| Section 2.2.4, Equations (16)–(18) (`c = l + s`, `eq:9`, `c_i(v) = c(v)`), Lemma 2.14 (`connected`), Remark 2.15 (`|L| > 1`, lines 437–470): tightness conditions, connectivity, and `|L| ≥ 2` | `CycleTightness.lean` | `eq_conditions_of_cycleBound_eq`, `connected_of_cycleBound_eq`, `two_le_card_terminalSet_of_minDegree_ge_two` |
| Section 2.2.4, Remark 2.16 (`d(v) = |L|`), Definition 2.17, Lemma 2.18 (`nohole`), Remark 2.19 (`wv nbr`), Lemma 2.20 (`same c(v)`), Remark 2.21, Lemma 2.22 (`S_v1 = S_v2`, lines 473–518) | `CycleExtremal.lean` | `no_hole_on_backStar`, `adj_pivotVertex_of_no_hole`, `vertexCycleWeight_const_on_extTerminalSet`, `pivot_and_backStar_const_on_extTerminalSet`, `extNeighbors_const_on_extTerminalSet`, `pivotVertex_mem_extNeighbors` |
| Section 2.2.4, Lemma 2.23 (`cl:clique`, lines 523–537): Clique Structure when `|S| = 1` | `CycleExtremal.lean` | `clique_structure_of_card_extNeighbors_eq_one` |
| Section 2.2.4, Lemma 2.24 (`cl:alt`), Claims 2.25–2.26 & Lemma 2.27 (`S=N(x)`, lines 538–591): Alternating Structure when `|S| > 1` | `CycleExtremal.lean` | `alternating_structure_of_one_lt_card_extNeighbors`, `alternating_structure_of_mem_terminalSet`, `neighborFinset_eq_extNeighbors_of_one_lt_card` |
| Section 2.2.4, Lemmas 2.28 (`cl:branch`) & 2.29 (`cl:nbr`, lines 596–628): no `2`-branch and no early prefix neighbor on `S \ {w}` | `CycleNoAltHelpers.lean` | `no_two_branch_on_extNeighbors_erase_pivot`, `no_adj_front_before_pred_pivot_of_extNeighbors_erase_pivot`, `exists_max_cyclicWalkList_in_complement` |
| Section 2.2.4, Case 1 (Subcases 1.1 & 1.2, lines 630–697): exclusion of two consecutive non-`S` vertices on `C` | `CycleNoAltCase1.lean` | `not_one_lt_card_extNeighbors_case_one` |
| Section 2.2.4, Case 2 (Subcases 2.1 & 2.2, lines 698–750): exclusion of alternating cycles `C` and impossibility of `|S| > 1` | `CycleNoAltReroute.lean`, `CycleNoAlt.lean` | `alternating_cycle_partition_and_strict`, `contradiction_of_rerouted_alternating_path`, `not_one_lt_card_extNeighbors_case_two`, `not_one_lt_card_extNeighbors_of_cycleBound_eq` |
| Section 2.2.4, "If part", Equations (14)–(15) (`eq`, `eq:8`, lines 415–433): parent-dominated block graphs attain equality in Theorem 2.2 | `BlockGraphWeights.lean` | `vertexCycleWeight_eq_block_ncard_of_max`, `isParentDominatedBlockGraph_reRoot_of_max_block`, `two_mul_card_edgeFinset_eq_sum_of_isParentDominatedBlockGraph` |
| Section 2.2.4, Lemma 2.30 (lines 752–767): inductive necessity ("Only if part") of Theorem 2.2 | `LeafBlockAttach.lean`, `CycleLocalization.lean` | `isParentDominatedBlockGraph_of_attach_clique`, `isParentDominatedBlockGraph_of_cycleBound_eq` |
