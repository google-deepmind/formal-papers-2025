# Optimized Qubit Routing for Commuting Gates via Integer Programming

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, complexity results, polyhedral characterizations, and integer programming formulations in Moritz Stargalla and Friedrich Wagner, *"Optimized Qubit Routing for Commuting Gates via Integer Programming"* (`arXiv:2507.12199v1`).

## Formalization Notes

All mathematical results in Moritz Stargalla and Friedrich Wagner, *"Optimized Qubit Routing for Commuting Gates via Integer Programming"* (`arXiv:2507.12199v1`) hold after accounting for three boundary edge cases verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). None of these boundary cases affect the downstream integer programming models (`YEQ`, `YIEQ`, `ZEQ`, `ZIEQ`, `ZOPT`, or `IsFeasibleSchedule`) or the $Z$-linearization corollary (Corollary 4.2, `convexhull_Zlinearization`) on non-edgeless simple hardware graphs.

---

### 1. Tree Step Lower Bound (Corollary 3.11, `cor:lower_step_bound_trees`, `content.tex:537–554`) at $n = 2$

- **Source statement**: For every tree $H = (V, E)$ on $n$ nodes, $\mathrm{MT}(H, K_n) \ge (n - 1) / 2$.
- **Boundary observation**: In the proof (`content.tex:545–552`), the denominator $|E| - 1 = n - 2$ vanishes when $n = 2$. At $n = 2$, the path graph $P_2 \cong K_2$ is a tree satisfying $\mathrm{MT}(P_2, K_2) = 0 < 1 / 2 = (2 - 1) / 2$.
- **Counterexample theorem**: `Papers.arxiv_2507_12199.pathGraph_two_tree_step_bound_counterexample` (`Papers/arxiv_2507_12199/LowerBounds.lean`).
- **Amended theorems & non-vacuity**: `Papers.arxiv_2507_12199.half_card_sub_one_le_minSteps_tree` proves $\mathrm{MT}(H, K_n) \ge (n - 1) / 2$ for every $n$-node tree $H$ with $n \ne 2$ (covering both $n = 1$ where $0 \ge 0$ and all $n \ge 3$), and `Papers.arxiv_2507_12199.linear_isBigO_minSteps_tree_family` establishes the resulting asymptotic lower bound $n = O(\mathrm{MT}(H_n, K_n))$ unconditionally across all $n$-vertex tree families.

---

### 2. Two-Outcome Equation Remark & Connection Polytope $C_{XY}(G)$ (Lemma B.7 / Theorem B.8, `ifthen:gamma2case`, `thm:CXY=`, `content.tex:1495–1500, 1514, 1520–1534`): Rectangular Fiber Guard

- **Source statement**: Line 1514 states that $\mathrm{BIP}(M)$ admits a valid equation linearly independent of the simplex equations $\sum_i x_i = 1, \sum_j y_j = 1, z_1 + z_2 = 1$ if and only if $M^{-1}(1) = I \times J$ for subsets $I \subseteq [\alpha], J \subseteq [\beta]$, and Theorem B.8 (`thm:CXY=`, line 1527) imposes the biclique equality $x(I) + y(J) = 1 + z$ on $C_{XY}(G)$ whenever $(I, J) \in B(G)$ satisfies $E = I \times J$.
- **Boundary observation**: When $M^{-1}(1) = I \times J$ with $\emptyset \subsetneq I \subsetneq [\alpha]$ and $\emptyset \subsetneq J \subsetneq [\beta]$, choosing $i \notin I$ and $j \notin J$ yields $M(i, j) = 2$, so the generator $(e_i, e_j, (0, 1)) \in \mathrm{BIP}(M)$ (respectively $(e_i, e_j, 0) \in C_{XY}(G)$) gives $x(I) + y(J) = 0 \ne 1 = 1 + z_1$. An implicit equality arises if and only if the rectangular fiber spans at least one full factor ($I = [\alpha]$ or $J = [\beta]$).
- **Counterexample theorems**:
  - `Papers.arxiv_2507_12199.counterexampleMapGamma2_not_eq_at_one_one` and `Papers.arxiv_2507_12199.counterexampleMapGamma2_every_affineEq_trivial` (`Papers/arxiv_2507_12199/ImplicationGammaTwo.lean`) on $[\alpha] = [\beta] = \mathrm{Fin}\ 2$ with $M^{-1}(0) = \{0\} \times \{0\}$.
  - `Papers.arxiv_2507_12199.counterexample_connectionPolytopeEq` (`Papers/arxiv_2507_12199/ConnectionPolytope.lean`) on $X = Y = \mathrm{Fin}\ 2$ with $E = \{(0, 0)\}$.
- **Amended theorems & non-vacuity**:
  - `Papers.arxiv_2507_12199.oneBlock_eq_on_bipartiteImplicationPolytope_iff` and `Papers.arxiv_2507_12199.exists_nontrivial_affineEq_bipartiteImplicationPolytope_fin_two_iff` (`ImplicationGammaTwo.lean`) prove the exact characterization $M^{-1}(l) = I \times J \land (I = \mathrm{univ} \lor J = \mathrm{univ})$.
  - `Papers.arxiv_2507_12199.connectionPolytopeEq_eq_linear` (`ConnectionPolytope.lean`) proves the complete guarded linear description of $C_{XY}(G)$ for every finite bipartite graph $G$, and `Papers.arxiv_2507_12199.subPolytopeZEq_eq_linear_of_ne_bot` (with non-vacuity witness `subPolytopeZ_pathGraph_three_nonempty`) shows that for every non-edgeless simple hardware graph $H \ne \bot$, looplessness and symmetry force $\bar{E} \ne I \times J$ for all $I, J$, so Corollary 4.2 (`convexhull_Zlinearization`) holds verbatim.

---

### 3. Inequality Connection Polytope $C_{XY}^\le(G)$ (Theorem B.9, `thm:CXY<=`, `content.tex:1541–1546`): Complete Bipartite Case

- **Source statement**: Theorem B.9 (`thm:CXY<=`) defines $C_{XY}^\le(G)$ as the set of $(x, y, z) \in [0, 1]^{|X|+|Y|+1}$ satisfying $x(X) = 1$, $y(Y) = 1$, the biclique equality constraints ($x(I) + y(J) = 1 + z$ for $(I, J) \in B(G)$ with $E = I \times J$), and the antibiclique inequality constraints ($x(I) + y(J) \le 2 - z$ for $(I, J) \in AB(G)$ with $E \ne (X \setminus I) \times (Y \setminus J)$), retaining the biclique equality $x(I) + y(J) = 1 + z$ whenever $(I, J) \in B(G)$ satisfies $E = I \times J$.
- **Boundary observation**: Unlike $C_{XY}(G)$, the inequality relaxation $z \le \sum_{(i,j) \in E} x_i y_j$ always contains $(e_i, e_j, 0)$ even when $(i, j) \in E$. When $G = K_{X,Y}$ is complete bipartite ($E = X \times Y$ with nonempty $X, Y$), $(X, Y) \in B(G)$ satisfies $E = X \times Y$, yet $(e_0, e_0, 0) \in C_{XY}^\le(G)$ evaluates to $x(X) + y(Y) = 2 \ne 1 = 1 + 0$. The equality holds on $C_{XY}^\le(G)$ precisely when $E = \emptyset$ (where $(I, J) = (\emptyset, Y)$ or $(X, \emptyset)$ simplifies to $z = 0$).
- **Counterexample theorem**: `Papers.arxiv_2507_12199.counterexample_connectionPolytopeLe` (`Papers/arxiv_2507_12199/ConnectionPolytope.lean`) on $K_{2,2}$ ($X = Y = \mathrm{Fin}\ 2$, $E = \mathrm{univ}$).
- **Amended theorems & non-vacuity**: `Papers.arxiv_2507_12199.connectionPolytopeLe_eq_linear` and `Papers.arxiv_2507_12199.connectionPolytopeLe_eq_linear_guarded` (`ConnectionPolytope.lean`) prove the exact linear description of $C_{XY}^\le(G)$ across all finite bipartite graphs, and `Papers.arxiv_2507_12199.subPolytopeZLe_eq_linear_of_ne_bot` (with witness `subPolytopeZ_pathGraph_three_nonempty`) proves that for every non-edgeless simple hardware graph $H \ne \bot$, looplessness rules out $\bar{E} = I \times J$ for nonempty $I \times J$, so the Corollary 4.2 (`convexhull_Zlinearization`) description of $P_{pqt}^\le$ holds verbatim.

## Source & Attribution

- **Title**: *Optimized Qubit Routing for Commuting Gates via Integer Programming*
- **Author(s)**: Moritz Stargalla, Friedrich Wagner
- **Copyright**: Copyright © 2025 Moritz Stargalla, Friedrich Wagner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.12199 (`arXiv:2507.12199v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

Compiling a quantum circuit of pairwise commuting two-qubit gates onto a sparse hardware connectivity graph $H = (V, E)$ decomposes into two stages: routing tokens via swap matchings so every interacting qubit pair becomes adjacent at least once, and scheduling the two-qubit gates into swap or auxiliary circuit layers. Stage 1 defines the **Token Meeting Problem (TMP)**: given $H = (V, E)$ and an algorithm graph $A = (Q, C)$ on $|Q| = |V|$ vertices, find an initial bijection $f_1 : Q \to V$ and a sequence of matchings $M_1, \dots, M_k$ in $H$ such that every $\{p, q\} \in C$ satisfies $\{f_t(p), f_t(q)\} \in E$ for some $t \in \{1, \dots, k + 1\}$.

The formalization covers all sections and appendices of `arXiv:2507.12199v1`:

1. **Problem Structure and Trade-offs (Section 2)**: Monotonicity $\mathrm{MS}(H, A, t + 1) \le \mathrm{MS}(H, A, t)$ of step-bounded minimum swaps, the strict separation $\mathrm{MS}(P_6, K_{1,5}, 3) = 3 < 4 = \mathrm{MS}(P_6, K_{1,5}, 2)$, the step-increase search termination criterion $\mathrm{MS}(H, A, t) = t \iff \mathrm{MS}(H, A) = t$, isomorphism invariance, and spanning-subgraph monotonicity.
2. **Combinatorial Bounds and Complexity (Section 3 & Appendix A)**: The sequential DFS tree-swap algorithm achieving at most $(n - 2)^2$ swaps and steps (giving $O(n^2)$ bounds on all connected instances and exact value $n - 2$ on star graphs), swap-gain $\Delta'(H)$ and step-gain $D(H)$ lower bounds implying $\mathrm{MT}(H, K_n) \ge (n - 1) / 2$ for $n$-node trees with $n \ne 2$, explicit $O(n^{3/2})$-step pipelined routing on quadratic subdivided stars $\mathrm{QSST}_n$, and $\mathrm{NP}$-completeness of both the Parallel (`PTMP`) and Sequential (`STMP`) Token Meeting Problems on general and connected graphs.
3. **Polyhedral Theory and Compact Integer Programs (Section 4 & Appendix B)**: The bilinear network flow model over the time-expanded hardware digraph and its four linearizations (`YEQ`, `YIEQ`, `ZEQ`, `ZIEQ`). Using Ghouila–Houri equitable row bicoloring, the partition-incidence matrix for strengthened RLT inequalities is proved totally unimodular, yielding the exact linear description of $P^\le_{pq}$. In the $Z$-space, Farkas's lemma and integer block realizations yield the $n$-block facet description of bipartite implication polytopes $\mathrm{BIP}(M)$, the maximal $1$-block reduction for two outcomes, the biclique/antibiclique descriptions of $C_{XY}(G), C_{XY}^\le(G), P_{pqt}, P_{pqt}^\le$, and hardware/algorithm symmetry-breaking constraints.
4. **Cost-of-Optimality Search and Gate Scheduling (Sections 5.2–5.3)**: The two-phase exact procedure pairing `ZIEQ` at $\mathrm{MT}(H, A)$ with the single-swap-per-step model `ZOPT` at $\mathrm{MS}(H, A, \mathrm{MT}(H, A)) - 1$ steps, together with Vizing-backed $(\Delta(H_t) + 1)$ layer sufficiency and the exact Stage-2 gate-scheduling integer program producing depth-optimal routed circuits.

## Module Architecture

All paper-specific declarations reside in `namespace Papers.arxiv_2507_12199` and are re-exported by `Papers/arxiv_2507_12199.lean`.

| Module | Scope |
|:--- |:--- |
| `Papers/arxiv_2507_12199/Defs.lean` | `IsMatchingSet`, `matchingPerm`, `stepBijection`, `Solution`, `FullSolution`, `minSwaps`, `minSteps`, `minSwapsAt`, `stepIncreaseSearch`, isomorphism invariance, subgraph monotonicity, zero-cost characterization |
| `Papers/arxiv_2507_12199/ExampleStrict.lean` | Explicit enumeration proof of $\mathrm{MS}(P_6, K_{1,5}, 3) = 3 < 4 = \mathrm{MS}(P_6, K_{1,5}, 2)$ (`ex:strict_ieq`) |
| `Papers/arxiv_2507_12199/UpperBounds.lean` | `dfsSwapSolution`, `(n - 2) ^ 2` and $O(n^2)$ swap and step upper bounds on connected hardware graphs, exact $n - 2$ swap and step counts on star graphs (Section 3.1) |
| `Papers/arxiv_2507_12199/LowerBounds.lean` | `deltaPrime`, `stepGainBound`, swap/step lower bounds, tree step bound $(n - 1) / 2$ for $n \ne 2$, $n = 2$ counterexample on $P_2$, $\Omega(n)$ tree lower bound, `treeStepsThetaConjecture` (Section 3.2) |
| `Papers/arxiv_2507_12199/SubdividedStar.lean` | Quadratic subdivided stars $\mathrm{QSST}_n$ ($n = m^2 + 1$), $(2k - 3)$-step path sequence, $O(n^{3/2})$-step pipelined routing (Section 3.2) |
| `Papers/arxiv_2507_12199/ComplexityBase.lean` | Polynomial-time bit encodings and Turing-computable decoders for graphs and `PTMP` / `STMP` instances |
| `Papers/arxiv_2507_12199/ComplexityNP.lean` | Deterministic polynomial-time connectivity test and $\mathrm{NP}$ membership of `PTMP`, `STMP`, and their connected restrictions |
| `Papers/arxiv_2507_12199/Complexity.lean` | Isolated-node padding, universal-apex gadget, and polynomial-time Karp reduction from `Subgraph Isomorphism` proving $\mathrm{NP}$-completeness (Section 3.3 & Appendix A) |
| `Papers/arxiv_2507_12199/PartitionPolytope.lean` | Partition-bipartite polytope $Q_{\mathcal{P}_{XY}}(G)$, total unimodularity via equitable row bicoloring, and exact RLT convex-hull description of $P^\le_{pq}$ (Section 4.4 & Appendix B.1) |
| `Papers/arxiv_2507_12199/ImplicationPolytope.lean` | Bipartite implication polytope $\mathrm{BIP}(M)$, integer combinatorial realization, and Farkas proof of the $n$-block facet description (Appendix B.2) |
| `Papers/arxiv_2507_12199/ImplicationGammaTwo.lean` | Two-outcome $\mathrm{BIP}(M)$ reduction to maximal $1$-blocks, sharp affine-hull characterization, $1$-block coverings, lifted neighborhood-dominance blocks (Appendix B.2) |
| `Papers/arxiv_2507_12199/ConnectionPolytope.lean` | Connection polytopes $C_{XY}(G)$ and $C_{XY}^\le(G)$, boundary counterexamples and sharp guarded linear descriptions, hardware $Z$-polytopes $P_{pqt}, P_{pqt}^\le$ (Section 4.4 & Appendix B.2) |
| `Papers/arxiv_2507_12199/RoutingModels.lean` | Time-expanded graph, `IsFeasibleFlowBackbone`, `IsFeasibleNetworkFlow`, `IsFeasibleYEQ`, `IsFeasibleYIEQ`, soundness/completeness, optimal value `minSwapsAt H A (T - 1)`, $Y$-polytope slice bridge (Sections 4.1–4.2) |
| `Papers/arxiv_2507_12199/RoutingModelsZ.lean` | Aggregated models `IsFeasibleZEQ` and `IsFeasibleZIEQ`, bilinear characterization, optimal value `minSwapsAt H A (T - 1)`, $Z$-polytope slice bridges (Sections 4.3–4.4) |
| `Papers/arxiv_2507_12199/RoutingSymmetry.lean` | Graph symmetry, IP variable-permutation invariance, maximal non-similar vertex sets, hardware and algorithm symmetry-breaking constraints (Eqs. (6)–(7), Section 4.5) |
| `Papers/arxiv_2507_12199/CostOfOptimality.lean` | Two-phase swap-optimal search and single-swap-per-step model `IsFeasibleZOPT` (`model:ZBOPT`, Eqs. (8a)–(8f), Section 5 & Section 5.2) |
| `Papers/arxiv_2507_12199/SchedulingModel.lean` | Executable subgraphs $H_t$, Vizing $(\Delta(H_t)+1)$ layer bound, Stage-2 gate-scheduling IP `IsFeasibleSchedule` (`model:4model`), `scheduleToFullSolution`, `minScheduledDepth_eq` (Section 5.3) |

Two reusable domain leaves in `PaperLib/` support the complexity and polyhedral proofs:
- `PaperLib/Computability/Complexity/SubgraphIsomorphism.lean`: $\mathrm{NP}$-completeness of subgraph isomorphism (`Computability.subgraphIsoLanguage`) via polynomial-time reduction from 3-SAT / Independent Set.
- `PaperLib/Optimization/IntegerProgramming/EquitableBicoloring.lean`: Ghouila–Houri equitable bicoloring characterization of totally unimodular integer matrices.

## Source-to-Lean Correspondence

| Paper Reference (`arXiv:2507.12199v1`) | Lean Declarations (`Papers.arxiv_2507_12199.*`) |
|:--- |:--- |
| TMP & FTMP Definitions (`content.tex:242–260`) | `Solution`, `FullSolution`, `Solution.numSteps`, `Solution.numSwaps`, `minSwaps`, `minSteps`, `minSwapsAt` |
| Monotonicity Lemma (Lemma 2.5, `lem:step_increase_decreases_swaps`, `content.tex:266`) | `minSwapsAt_succ_le`, `minSwapsAt_anti` |
| Strict Trade-Off Example (Example 2.6, `ex:strict_ieq`, `content.tex:273`) | `starFin6`, `minSwapsAt_pathGraph6_starFin6_three`, `minSwapsAt_pathGraph6_starFin6_two`, `minSwapsAt_pathGraph6_starFin6_three_lt_two` |
| Step-Increase Search (Algorithm 1, Lemma 2.7, `alg:step_increase`, `prop:termination_increasing_steps`, `content.tex:301, 317`) | `stepIncreaseSearch`, `minSwapsAt_eq_coe_iff`, `stepIncreaseSearch_coe_eq_minSwaps`, `strictAntiOn_minSwapsAt_sub` |
| Swap-Step Bounds, Isomorphism & Subgraph Hierarchy (Lemmas 3.1–3.3, `lem:mt_ml_bounds`, `cor:isomorphism_trafo`, `lem:subgraph_hierarchy`, `content.tex:346, 358, 365`) | `minSteps_le_minSwaps`, `minSwaps_le_half_card_mul_minSteps`, `Solution.mapIso`, `minSwaps_congr`, `minSteps_congr`, `minSwapsAt_congr`, `Solution.mono` |
| DFS Tree-Swap Algorithm & $O(n^2)$ Bound (Algorithm 2, Lemma 3.4, Theorem 3.5, `alg:swap_algorithm`, `thm:alg_swap_count`, `result:quad_upper_bound`, `content.tex:389, 412, 438`) | `dfsSwapSolution`, `dfsSwapSolution_numSwaps_le`, `minSwaps_tree_complete_le`, `exists_solution_quad_upper_bound`, `minSwaps_le_sq_of_connected`, `minSteps_le_sq_of_connected`, `minSteps_starGraph_complete` |
| Lower Bounds (Definition 3.6, Lemma 3.7, Proposition 3.8, Theorem 3.9, Lemma 3.10, `def:bound_swaps`, `lem:lower_swap_bound`, `lem:lower_bounds_by_max_degree`, `result:existence_of_quad_swap_instances`, `lem:lower_step_bound`, `content.tex:450–512`) | `deltaPrime`, `div_deltaPrime_le_minSwaps`, `maxDegree_lower_bound_minSwaps`, `maxDegree_lower_bound_minSteps`, `exists_connected_family_quad_swaps_linear_steps`, `stepGainBound`, `div_stepGainBound_le_minSteps` |
| Tree Step Lower Bound (Corollary 3.11, `cor:lower_step_bound_trees`, `content.tex:537`) | `half_card_sub_one_le_minSteps_tree` ($n \ne 2$), `pathGraph_two_tree_step_bound_counterexample` ($n = 2$), `linear_isBigO_minSteps_tree_family` |
| Tree Step Conjecture (Conjecture 3.12, `conjecture:tree_steps`, `content.tex:563`) | `treeStepsThetaConjecture`, `treeStepsThetaConjecture_iff_isBigO`, `treeStepsThetaConjecture_apply_family` |
| Subdivided Star $O(n^{3/2})$ Bound (Theorem 3.13, `content.tex:572–602`) | `quadSubdividedStar`, `isTree_quadSubdividedStar`, `qsstSolution`, `minSteps_quadSubdividedStar_le`, `minSteps_quadSubdividedStar_isBigO` |
| $\mathrm{NP}$-Completeness (Theorem 3.16, Lemma A.2, `thm:NPcompleteness`, `lem:subgraph_isomorphism`, `content.tex:621, 1266`) | `minSwaps_eq_zero_iff_isContained`, `ptmpLanguage_isNPComplete`, `stmpLanguage_isNPComplete`, `connectedPTMPLanguage_isNPComplete`, `connectedSTMPLanguage_isNPComplete` |
| Network Flow & $Y$-Models (`model:1model`, `YEQ`, `YIEQ`, `content.tex:640–730`) | `IsFeasibleFlowBackbone`, `IsFeasibleNetworkFlow`, `IsFeasibleYEQ`, `IsFeasibleYIEQ`, `iInf_networkFlowSwapCount_eq_minSwapsAt`, `iInf_isFeasibleYIEQ_eq_minSwapsAt` |
| $Z$-Models (`ZEQ`, `ZIEQ`, `content.tex:731–768`) | `IsFeasibleZEQ`, `IsFeasibleZIEQ`, `iInf_isFeasibleZEQ_eq_minSwapsAt`, `iInf_isFeasibleZIEQ_eq_minSwapsAt`, `connectionSliceZ_mem_subPolytopeZEq_of_ZEQ`, `connectionSliceZ_mem_subPolytopeZLe_of_ZIEQ` |
| Sub-Polytope Descriptions (Corollaries 4.1–4.2, `convexhull_Ylinearization`, `convexhull_Zlinearization`, `content.tex:780, 795`) | `subPolytopeYLe_eq_linear`, `subPolytopeZEq_eq_linear_of_ne_bot`, `subPolytopeZLe_eq_linear_of_ne_bot`, `subPolytopeZEq_eq_linear`, `subPolytopeZLe_eq_linear` |
| Symmetry Breaking (`sec:symmetries`, Eqs. (6)–(7), `content.tex:822–845`) | `IsSymmetricGraph`, `AreSimilarNodes`, `IsMaximalNonSimilarSet`, `HardwareSymmetryConstraints`, `AlgorithmSymmetryConstraints`, `iInf_isFeasibleZIEQ_hardwareSymmetry_eq_minSwapsAt`, `iInf_isFeasibleZIEQ_algorithmSymmetry_eq_minSwapsAt` |
| Two-Phase Search & Model `ZOPT` (`model:ZBOPT`, Eqs. (8a)–(8f), `content.tex:873–882, 961–983`) | `minSwapsAt_first_feasible_iff`, `firstFeasibleStepSearch`, `two_phase_minSwapsAt_dichotomy`, `IsFeasibleZOPT`, `exists_isFeasibleZOPT_iff_minSwaps_le`, `two_phase_zopt_optimality` |
| Gate Scheduling (`model:4model`, Eqs. (9a)–(9h), `content.tex:1011–1066`) | `executableSubgraph`, `vizingLayerBound`, `IsFeasibleSchedule`, `IsFeasibleScheduleLiteral`, `exists_isFeasibleSchedule`, `scheduleToFullSolution`, `IsScheduledExtension`, `minScheduledDepth_eq` |
| Appendix B.1 Partition Polytope (Theorem B.2, Lemma B.3, `thm:convexhull_PXY_ieq_expanded`, `proof:partition_tu`, `content.tex:1320–1415`) | `partitionBipartitePolytope`, `partitionIncidenceMatrix_isTotallyUnimodular`, `partitionBipartitePolytope_eq_linear` |
| Appendix B.2 Implication & Connection Polytopes (Lemmas B.6–B.7, Theorems B.8–B.9, `ifthen:facets`, `ifthen:gamma2case`, `thm:CXY=`, `thm:CXY<=`, `content.tex:1426–1597`) | `bipartiteImplicationPolytope`, `mem_bipartiteImplicationPolytope_iff_nBlock`, `isFacet_bipartiteImplicationPolytope`, `bipartiteImplicationPolytope_fin_two_eq_maximal_oneBlocks`, `connectionPolytopeEq_eq_linear`, `connectionPolytopeLe_eq_linear_guarded` |

## Scope, Open Conjecture, and Computational Experiments

- **Formalized prerequisites**: Cited background theorems — including the $n$-block linear description of $\mathrm{BIP}(M)$ (Lemma B.6, `ifthen:facets`, `content.tex:1466`, citing Kuen et al., 2025), Vizing's theorem (`content.tex:1025`), Ghouila–Houri total unimodularity (`content.tex:1391`), and subgraph isomorphism $\mathrm{NP}$-completeness (`content.tex:1261`) — are proved directly in Lean under standard Lean axioms.
- **Open conjecture**: Conjecture 3.12 (`conjecture:tree_steps`, `content.tex:563`), asking whether $\mathrm{MT}(H_n, K_n) \in \Theta(n)$ holds for every family of $n$-vertex trees, is formalized as the `Prop` definition `Papers.arxiv_2507_12199.treeStepsThetaConjecture` in `LowerBounds.lean`, together with its equivalence to the $O(n)$ upper-bound half (`treeStepsThetaConjecture_iff_isBigO`) and explicit conditional instantiation (`treeStepsThetaConjecture_apply_family`).
- **Boundary refinements**: Three boundary edge cases in `arXiv:2507.12199v1` (the $n = 2$ tree case of Corollary 3.11 / `cor:lower_step_bound_trees`, proper rectangular fibers $M^{-1}(1) = I \times J$ with $I \ne [\alpha], J \ne [\beta]$ in the equation remark following Lemma B.7 / `ifthen:gamma2case` and in Theorem B.8 / `thm:CXY=`, and retaining the biclique equality on complete bipartite graphs in Theorem B.9 / `thm:CXY<=`) admit small finite counterexamples and exact guarded repairs; see `## Formalization Notes` for details. None of these boundary cases affect Corollary 4.2 (`convexhull_Zlinearization`) on non-edgeless simple hardware graphs ($H \ne \bot$) or any integer programming model in Sections 4–5.
- **Empirical benchmarks**: Sections 5.1–5.3 also report Gurobi 12.0.2 solver runtimes and heuristic comparison plots on two concrete benchmark graphs ($H_1$ and $H_2$). Those empirical timing measurements make no additional mathematical claims beyond the formalized IP formulations, symmetry-breaking reductions, `ZOPT` optimality guarantees, and gate-scheduling theorems.
