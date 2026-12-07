# A Fast Algorithm for Finding Minimum Weight Cycles in Mining Cyclic Graph Topologies

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Heman Shakeri, Torben Amtoft, Behnaz Moradi-Jamei, Nathan Albin, and
Pietro Poggi-Corradini, *"A Fast Algorithm for Finding Minimum Weight Cycles in Mining Cyclic Graph
Topologies"*, `arXiv:2512.01049v1`.

All sound definitions, lemmas, theorems, remarks, complexity identities, canonical examples, and
Loop Modulus formulations in Sections 1–4 of `arXiv:2512.01049v1` are formalized inside
`namespace Papers.arxiv_2512_01049` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). The synthetic empirical plots in Section 3 (Figures 2–3), the Cholera dataset
empirical case study in Section 4.5 (Table 1 & Figure 4), and Section 5 (Conclusions) contain no
mathematical propositions or theorems. During formalization, Algorithm 1's vertex-discarding rule
(referred to in the paper's prose as Lines 30–36, corresponding to Lines 24–27 in the compiled
algorithm; Lemma 3, Lemma 2 Invariant (16), and Theorem 3) was found to be false as stated;
standard-Lean-axioms counterexamples are proved in `NoCutoffDisproof.lean` and
`VertexDiscardingDisproof.lean` (see `## Formalization Notes` below),
while core Algorithm 1 without the vertex-discarding step is proved sound in
`OuterLoopAndCorrectness.lean`.

## Source & Attribution

- **Title**: *A Fast Algorithm for Finding Minimum Weight Cycles in Mining Cyclic Graph Topologies*
- **Author(s)**: Heman Shakeri, Torben Amtoft, Behnaz Moradi-Jamei, Nathan Albin, Pietro Poggi-Corradini
- **Copyright**: Copyright © 2025 Heman Shakeri, Torben Amtoft, Behnaz Moradi-Jamei, Nathan Albin, Pietro Poggi-Corradini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.01049 (`arXiv:2512.01049v1`); arXiv cs.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

During formalization of `arXiv:2512.01049v1`, Lemma 3 (`main.tex:363-392`), Lemma 2 Invariant (16)
(`main.tex:333`), and Theorem 3 (`main.tex:396-410`) for Algorithm 1 with its vertex-discarding step
(referred to in the paper's prose as Lines 30–36, corresponding to Lines 24–27 in the compiled
algorithm) were found not to hold as stated under the paper's standing hypotheses:

1. **Obstruction even without the $\gamma / 2$ cutoff (`Q = Set.univ`)**: Algorithm 1 detects
   cycles exclusively via non-tree edges $(y, z)$ ($z \in Q, z \neq \mathrm{pred}(y)$) in the
   shortest-path tree rooted at $x$ (Lines 18–22 in the prose / Lines 16–21 in the compiled
   algorithm), i.e., fundamental cycles formed by tree branches from
   $p = \mathrm{LCA}_{\mathrm{pred}^*}(y, z)$ to $y$ and $z$ closed by $(y, z)$. A Minimum Weight
   Cycle $c^*$ not passing through $x$ need not be a fundamental cycle of that shortest-path tree
   even when Dijkstra explores the entire graph ($Q_{\mathrm{final}} = V$). Thus $c^*$ can go
   undetected despite $c^* \subseteq Q_{\mathrm{final}}$, giving $d^+_{\min} > d^+(x, c^*) \ge
   d^+(x)$ while $d^+_{\min} < 3\gamma / 2$, so the vertex-discarding step (prose Lines 30–36 /
   compiled Lines 24–27) can discard a vertex of $c^*$. This is formalized on the 8-vertex
   connected graph `noCutoffGraph` (`NoCutoffVert`, unique MWC `noCutoffMWCCycle` of length $36$,
   root `x`, $\gamma = 40$, $d^+_{\min} = 58 < 60$, $\ell_{\mathrm{best}} = 42 > 40$,
   $d_{\mathrm{to\_cycle}} = 16 = \delta(a)$) in
   `Papers.arxiv_2512_01049.disproof_lem_vertex_discarding_no_cutoff`
   (`Papers/arxiv_2512_01049/NoCutoffDisproof.lean`).
2. **Obstruction in the $\gamma / 2$ cutoff bound (`main.tex:375-377`) and end-to-end execution**:
   Having a vertex $v \in \mathrm{vertices}(c') \setminus Q_{\mathrm{final}}$ with $d(x, v) \ge
   \gamma / 2$ bounds $\max_{y \in \mathrm{vertices}(c')} d(x, y) \ge \gamma / 2$ rather than the
   minimum distance $d(x, c') = \min_{y \in \mathrm{vertices}(c')} d(x, y)$, and for $c'$ not passing
   through $x$, $\ell(c')$ may also be below $\gamma$. In full end-to-end execution of Algorithm 1
   with its vertex-discarding step (prose Lines 30–36 / compiled Lines 24–27) on the 18-vertex
   finite connected graph `mwcCounterexampleGraph` (`CounterexampleVert`, standing-hypothesis
   non-vacuity witness `Papers.arxiv_2512_01049.nonvacuity_algo1_counterexample`, unique MWC
   `mwcCounterexampleCycle` of length $18$), processing `init 0` yields $\gamma = 19$ while
   preserving `OuterLoopInvariant`, and processing `root 0` next triggers the vertex-discarding
   step ($\ell_{\mathrm{best}} = 20 > 19$, $d_{\mathrm{to\_cycle}} = 4$,
   $d^+_{\min} = 24 < 28.5 = 3\gamma / 2$) and discards `mwc 0`, negating Lemma 3 and Lemma 2
   Invariant (16) (`Papers.arxiv_2512_01049.disproof_lem_vertex_discarding` in
   `Papers/arxiv_2512_01049/VertexDiscardingDisproof.lean`). Completing the
   remaining outer-loop iterations yields $V_{\mathrm{active}} \subseteq X$ with
   $\gamma = 19 \neq 18 = \mathrm{mwcLength}(G, w)$
   (`Papers.arxiv_2512_01049.disproof_thm_overall_correctness` in
   `Papers/arxiv_2512_01049/VertexDiscardingDisproof.lean`).
3. **Sound core algorithm without vertex discarding**: Lemma 2 Invariants (14)–(15) hold
   unconditionally for exact Algorithm 1 (`lem_outer_gamma_invariants`), Remark 1 holds
   (`rem_practical_discarding`), vertex exclusion holds whenever $d^+(x, c) = d^+(x)$
   (`thm_exclude_vertices_of_delta_le`), and core Algorithm 1 without the vertex-discarding step
   (prose Lines 30–36 / compiled Lines 24–27) satisfies all three outer-loop invariants (14)–(16)
   (`lem_outer_no_discard`) and terminates with $\gamma = \ell(c^*) = \mathrm{mwcLength}(G, w)$
   (`thm_overall_correctness_no_discard`, non-vacuity witness
   `nonvacuity_thm_overall_correctness_no_discard`) in `OuterLoopAndCorrectness.lean`.
4. **Algorithm 2 early-exit guard (compiled Algorithm 2 Lines 17 and 19, `main.tex:626, 629`; Section 3.2 `main.tex:470`)**:
   Literal Lines 17 and 19 of compiled Algorithm 2 (`main.tex:626, 629`) execute `break` whenever
   `L_viol` or `L'_new` is empty, even when searching a strictly pruned view
   $G_{\mathrm{search}} = G_{\mathrm{view}} \neq G$. On `twoTriangleBridgeGraph`, after discovering
   triangle $\{0, 1, 2\}$ ($V_{\mathrm{view}} = \{0, 1, 2\}$ satisfies $|V_{\mathrm{keep}}| \ge
   0.3 |V|$ with $k_{\mathrm{prune}} = 1 < P_{\mathrm{int}} = 2$), no cycle in
   $G[V_{\mathrm{view}}]$ is violated while triangle $\{3, 4, 5\}$ in $G$ still has $l_\rho = 0 < 1$
   (`Papers.arxiv_2512_01049.algo2_literal_break_counterexample` in `LoopModulusPruning.lean`).
   Restricting termination to full-graph searches ($G_{\mathrm{search}} = G$, matching Section 3.2
   `main.tex:470`) preserves periodic full-graph resets (`algo2_periodic_full_graph_search`,
   `nonvacuity_algo2_periodic_full_graph_search`) and global optimality
   (`algo2_convergence_of_full_graph_no_violation`, `Algo2Run_convergence`,
   `algo2_nonvacuity_witness`, `nonvacuity_algo2_run_convergence`).

**Dependent downstream claims omitted:** positive correctness claims of Lemma 3 (`main.tex:363-392`),
Lemma 2 Invariant (16) (`main.tex:333`), and Theorem 3 (`main.tex:396-410`) when Algorithm 1's
vertex-discarding step (prose Lines 30–36 / compiled Lines 24–27) is active (no `(hFalse : ...) → ...`
conditional wrappers are included; all remaining theorems in Sections 1–4 are proved).

## Canonical Carriers & Mathematical Overview

All graph-theoretic definitions and theorems are stated on canonical `SimpleGraph` and
`PaperLib` carriers:
- Undirected simple graphs `G : SimpleGraph V`, simple cycles `SimpleGraph.SimpleCycle G` (from
  `PaperLib.Combinatorics.GraphCurvature.SimpleCycle`), positive symmetric edge weights
  `G.IsPosEdgeWeight w`, walk weights `SimpleGraph.Walk.weight w`, shortest-path distances
  `G.weightedDist w u v` (from `PaperLib.Combinatorics.WeightedGraph.Metric`), simple paths
  `SimpleGraph.Walk.IsPath`, simple cycles `SimpleGraph.Walk.IsCycle`, spanning trees
  `SimpleGraph.IsTree` (with `SimpleGraph.IsTree.uniquePath` from
  `PaperLib.Combinatorics.SimpleGraph.RootedTree`), and BFS hop balls
  `SimpleGraph.bfsBallFinset` (from `PaperLib.Combinatorics.SpectralGraph.TricklingDown`).

## Section-to-Module Mapping

| Paper Section | Lean 4 Module | Content |
| :--- | :--- | :--- |
| Section 1 (Problem Statement and Framework) | `Papers/arxiv_2512_01049/CompositeDistance.lean` | Equation (1), simple cycles `SimpleGraph.SimpleCycle`, MWC `IsMWC` & `mwcLength`, Definition 1 (Equations (2)–(3)), Theorem 1 (Equation (4)), Theorem 2 |
| Section 2.1 & Section 2.2 (Lemma 1) | `Papers/arxiv_2512_01049/DijkstraCycleAlgorithm.lean` | LCA cycle detection `LcaCycleData`, Equations (5)–(6), Definition 2 (`IsQPath`), Invariants (7)–(13), Lemma 1 (`lem_inner`, `lem_inner_of_nonneg`), inner termination measure |
| Section 2.2 (Sound Outer-Loop Analysis & Remark 1) | `Papers/arxiv_2512_01049/OuterLoopAndCorrectness.lean` | $\gamma/2$ cutoff soundness, Remark 1 (`rem_practical_discarding`, `rem_practical_discarding_unexplored`), Lemma 2 Invariants (14)–(15) (`lem_outer_gamma_invariants`), core no-discard Lemma 2 & Theorem 3 (`lem_outer_no_discard`, `thm_overall_correctness_no_discard`, `_of_nonneg`), outer termination measure |
| Section 2.2 (Computable Dijkstra Engine) | `Papers/arxiv_2512_01049/DijkstraExecution.lean` | Cut-edge parity, potential distance bounds, computable `NatState` Dijkstra engine & soundness |
| Section 2.2 (Lemma 3 No-Cutoff Refutation) | `Papers/arxiv_2512_01049/NoCutoffDisproof.lean` | 8-vertex counterexample refuting Lemma 3 even without any $\gamma / 2$ cutoff (`disproof_lem_vertex_discarding_no_cutoff`) |
| Section 2.2 (Algorithm 1 Refutations) | `Papers/arxiv_2512_01049/VertexDiscardingDisproof.lean` | 18-vertex counterexample refuting Lemma 3, Lemma 2 Invariant (16) (`disproof_lem_vertex_discarding`), and Theorem 3 (`disproof_thm_overall_correctness`) |
| Section 3 (Complexity Analysis and Performance Enhancement) | `Papers/arxiv_2512_01049/ComplexityAnalysis.lean` | Section 3.1 Equation (17) (`activeDegreeSum`), Section 3.3 Rooted Girth equivalence, Section 3.4 Example 1 (grid graph), Section 3.5 Example 2 (spanning tree light cycle) |
| Sections 4.1–4.3 (Loop Modulus Application) | `Papers/arxiv_2512_01049/LoopModulusApplication.lean` | Equations (18)–(19) (`loopModulus2`, `exists_optimal_isModulusFeasible`, `IsViolatedCycle`), MWC bottleneck equivalence, nonnegative Algorithm 1 constraint finding, convergence bounds, induced-cycle lifting |
| Sections 4.3–4.4 (Algorithm 2: Graph Pruning Heuristic) | `Papers/arxiv_2512_01049/LoopModulusPruning.lean` | Graph-coupled Algorithm 2 BFS pruning (`bfsFromNodes`, `isPruningTooAggressive`, `Algo2State`, `IsAlgo2Step`, `Algo2Run`), periodic full-graph reset & convergence (`algo2_periodic_full_graph_search`, `algo2_convergence_of_full_graph_no_violation`, `Algo2Run_convergence`), non-vacuity & compiled Lines 17/19 witness (`algo2_literal_break_counterexample`) |

## Mathematical Fidelity Table

| Paper Item | Source Location (`arXiv:2512.01049v1`) | Lean Declaration | Module | Carrier / Type | Hypotheses Match | Conclusion Strength |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Simple cycle & length $\ell(\gamma)$ (Eq. 1) | Sec. 1, lines 80–84 (Eq. 1) | `SimpleGraph.SimpleCycle`, `cycleVertices`, `cycleLength` | `CompositeDistance` | `SimpleGraph V`, `Walk.IsCycle`, `Walk.weight` | Exact | Exact |
| Shortest-path distance via simple paths | Sec. 1, line 85 | `weightedDist_eq_sInf_isPath`, `distTop` | `CompositeDistance` | `SimpleGraph.weightedDist`, `Walk.IsPath`, `WithTop ℝ` | Exact | Exact |
| Minimum Weight Cycle (MWC) & existence | Sec. 1, lines 85–86 | `IsMWC`, `mwcLength`, `exists_isMWC` | `CompositeDistance` | `SimpleGraph.SimpleCycle G` | Exact (`[Finite V]`, non-acyclic) | Exact |
| Distance from vertex to cycle $d(x, c)$ | Sec. 1, line 113 | `distToCycle`, `distToCycleTop`, `exists_mem_cycleVertices_weightedDist_eq_distToCycle`, `distToCycle_eq_zero_iff` | `CompositeDistance` | `SimpleGraph.weightedDist` over `cycleVertices c` | Exact | Exact |
| Definition 1 (Composite Distance, Eqs. 2–3) | Sec. 1.1, lines 112–121 (Def. 1, Eqs. 2–3) | `compositeDistToCycle`, `compositeDistToCycleTop`, `compositeDist`, `compositeDistTop`, `exists_compositeDistToCycle_eq_compositeDist` | `CompositeDistance` | `distToCycle G w x c + cycleLength w c` | Exact | Exact |
| Theorem 1 & Eq. 4 | Sec. 1.1, lines 125–138 (Thm. 1, Eq. 4) | `thm_minmin_equiv`, `thm_minmin_equiv_real`, `mwcLength_eq_sInf_compositeDistTop`, `mwcLength_eq_sInf_compositeDist`, `compositeDist_eq_mwcLength_iff` | `CompositeDistance` | `SimpleGraph.SimpleCycle G`, `compositeDist` | Exact | Exact (both directions + infimum identity) |
| Theorem 2 (Vertex Discarding Criterion) | Sec. 1.1, lines 142–157 (Thm. 2) | `thm_exclude_vertices`, `thm_exclude_vertices_of_connected`, `distToCycleTop_lt_of_compositeDistTop_eq` | `CompositeDistance` | `SimpleGraph.SimpleCycle G`, `weightedDist` | Exact | Exact ($z \notin \mathrm{vertices}(c^*)$) |
| Algorithm 1 LCA Cycle Detection & Eqs. 5–6 | Sec. 2.1, lines 187–245 (Eqs. 5–6) | `LcaCycleData`, `LcaCycleData.detectedCycle`, `LcaCycleData.detectedCycle_length_eq`, `LcaCycleData.distToCycle_detectedCycle_eq`, `LcaCycleData.compositeDistToCycle_detectedCycle_eq` | `DijkstraCycleAlgorithm` | `SimpleGraph.Walk`, `SimpleGraph.SimpleCycle G` | Exact | Exact |
| Definition 2 ($Q$-path) & first-exit prefix | Sec. 2.2, lines 268–270, 308, 350 | `IsQPath`, `isQPath_empty_iff`, `IsQPath.concat_of_not_mem`, `IsQPath.exists_penultimate_in_Q`, `exists_isQPath_prefix_of_not_mem` | `DijkstraCycleAlgorithm` | `G.Walk u v`, `Set V` | Exact | Exact |
| Lemma 1 (Inner Loop Invariants, Eqs. 7–13) | Sec. 2.2, lines 283–320 (Lem. 1, Eqs. 7–13) | `InnerState`, `InnerLoopInvariant`, `lem_inner_base`, `IsInnerLoopStep`, `IsAlgo1InnerStep`, `IsInnerLoopStep.delta_y_eq_weightedDist`, `lem_inner_step`, `lem_inner`, `lem_inner_of_nonneg`, `IsInnerLoopStep.ncard_Q_lt` | `DijkstraCycleAlgorithm` | `InnerState G`, `WithTop ℝ` | Exact (`0 ≤ w` symmetric / `IsPosEdgeWeight w`) | Exact (all 7 invariants 7–13 + termination bound) |
| $\gamma / 2$ Early Termination Cutoff Soundness | Sec. 2.2, lines 343–353 | `weightedDist_ge_of_inner_termination`, `SimpleCycle.two_mul_weightedDist_le_length`, `gamma_le_cycle_of_inner_termination_real`, `gamma_le_cycle_of_inner_termination` | `OuterLoopAndCorrectness` | `InnerState G`, `SimpleGraph.SimpleCycle G` | Exact | Exact ($\gamma \le \ell(C)$ for $x \in C$) |
| Remark 1 (Practical Vertex Discarding) | Sec. 2.2, lines 412–415 (Rem. 1) | `dToCycle_lt_half_gamma_of_discard_cond`, `rem_practical_discarding`, `rem_practical_discarding_unexplored` | `OuterLoopAndCorrectness` | `InnerState G`, `distTop` | Exact | Exact ($d_{\mathrm{to\_cycle}} < \gamma/2$, $z \in Q_{\mathrm{final}}$, unexplored $z \notin Q \implies d_{\mathrm{to\_cycle}} < d(x, z)$) |
| Lemma 3 (Correctness of Vertex Discarding) | Sec. 2.2, lines 363–392 (Lem. 3) | `disproof_lem_vertex_discarding_no_cutoff`, `disproof_lem_vertex_discarding`, `thm_exclude_vertices_of_delta_le` | `NoCutoffDisproof`, `VertexDiscardingDisproof`, `OuterLoopAndCorrectness` | `InnerState`, `OuterState`, `NoCutoffVert`, `CounterexampleVert` | Refuted as stated (see `Formalization Notes`) | Counterexamples (no-cutoff 8-vertex & full 18-vertex) + exact $d^+(x,c)=d^+(x)$ rule |
| Lemma 2 (Outer Loop Invariants, Eqs. 14–16) | Sec. 2.2, lines 324–359 (Lem. 2, Eqs. 14–16) | `lem_outer_gamma_invariants`, `disproof_lem_vertex_discarding`, `lem_outer_no_discard`, `lem_outer_no_discard_of_nonneg` | `OuterLoopAndCorrectness`, `VertexDiscardingDisproof` | `OuterState V`, `SimpleGraph.SimpleCycle G` | Invariants (14)–(15) exact; Invariant (16) refuted under vertex discarding (prose Lines 30–36 / compiled Lines 24–27) | Exact for (14)–(15) & core no-discard; counterexample for (16) |
| Theorem 3 (Overall Correctness) | Sec. 2.2, lines 396–410 (Thm. 3) | `disproof_thm_overall_correctness`, `outerLoop_remaining_ssubset`, `outerLoop_remaining_ncard_lt`, `thm_overall_correctness_no_discard`, `nonvacuity_thm_overall_correctness_no_discard` | `VertexDiscardingDisproof`, `OuterLoopAndCorrectness` | `OuterState V`, `SimpleGraph.SimpleCycle G` | Refuted under vertex discarding (prose Lines 30–36 / compiled Lines 24–27); exact without vertex discarding | Counterexample ($\gamma = 19 \neq 18$) + sound core no-discard theorem |
| Active degree sum $F$ (Eq. 17) | Sec. 3.1, lines 453–458 (Eq. 17) | `activeDegreeSum`, `activeDegreeSum_eq_two_mul_sum_card_edges`, `activeEdgeCard_mono_of_subset`, `activeDegreeSum_le_two_mul_length_mul_card_edges`, `activeDegreeSum_le_two_mul_card_verts_mul_card_edges` | `ComplexityAnalysis` | `G.induce (V_i : Set V)` | Exact | Exact ($F = \sum_i 2|E_i| \le |V| \cdot 2|E|$) |
| Section 3.3 Rooted Girth Algorithm equivalence | Sec. 1 line 90 & Sec. 3.3 lines 501–507 | `rootedGirthCycle`, `rootedGirthLengths`, `rootedGirth_eq_mwcLength`, `rootedGirthDistTop_eq_mwcLength`, `nonvacuity_rootedGirth_k3` | `ComplexityAnalysis` | `G.deleteEdges {s(u, v)}` | Exact | Exact |
| Section 3.4 Example 1 (Grid Graph) | Sec. 3.4, lines 508–514 (Example 1) | `gridGraph`, `gridExpWeight`, `six_le_gridGraph_simpleCycle_length`, `cornerSquareCycle`, `cornerSquareCycle_length_and_isMWC`, `cornerSquareCycle_unique_of_isMWC` | `ComplexityAnalysis` | `SimpleGraph (Fin d × Fin d)` | Exact ($d \ge 2$) | Exact ($\ell = 6$ is unique MWC) |
| Section 3.5 Example 2 (Spanning Tree Light Cycle) | Sec. 3.5, lines 518–524 (Example 2) | `spanningTreeLightCycle`, `SimpleCycle.exists_edge_not_mem_acyclic`, `spanningTreeLightCycle_isMWC`, `spanningTreeLightCycle_unique_of_isMWC` | `ComplexityAnalysis` | `T.IsTree`, `T ≤ G` | Exact | Exact ($\ell = \mathrm{dist}_T(u, v) + 1$ is unique MWC) |
| Loop Modulus Primal & Violation (Eqs. 18–19) | Sec. 4.1–4.2, lines 534–565 (Eqs. 18–19) | `modulusEnergy`, `rhoLength`, `IsModulusFeasible`, `loopModulus2`, `exists_optimal_isModulusFeasible`, `loopModulus2_mono`, `IsViolatedCycle`, `exists_violatedCycle_iff_mwcLength_lt`, `exists_violatedCycle_of_algo1_no_discard`, `loopModulus2_eq_of_no_violation`, `loopModulus2_le_div_sq_of_no_eps_violation` | `LoopModulusApplication` | `SimpleGraph V`, `Set (SimpleGraph.SimpleCycle G)` | Exact ($\rho \ge 0$) | Exact (attained minimum + convergence) |
| Algorithm 2 BFS Pruning & Periodic Reset | Sec. 4.3–4.4, lines 576–654 (Alg. 2) | `bfsFromNodes`, `isPruningTooAggressive`, `restrictToUniv`, `Algo2State`, `algo2SelectSearch`, `algo2UpdateAfterQP`, `IsAlgo2Step`, `algo2_periodic_full_graph_search`, `algo2_convergence_of_full_graph_no_violation`, `Algo2Run_convergence`, `algo2_nonvacuity_witness`, `nonvacuity_algo2_periodic_full_graph_search`, `nonvacuity_algo2_run_convergence`, `algo2_literal_break_counterexample` | `LoopModulusPruning` | `SimpleGraph.bfsBallFinset`, `G.induce`, `Algo2State G` | Exact (repaired compiled Lines 17/19 full-graph break guard per Sec. 3.2 `main.tex:470`) | Exact (finite-window periodic reset + `Algo2Run` convergence + compiled Lines 17/19 witness) |
