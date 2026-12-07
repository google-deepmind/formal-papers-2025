# Formalization of `arXiv:2511.15855`: *Paths in graphs: bounded geometry and property A*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of V. Manuilov, *Paths in graphs: bounded geometry and property A* (`arXiv:2511.15855`).

## Formalization Notes

Source file: `Paths_in_Graphs-3.tex` (`arXiv:2511.15855`).

### 1. Theorem 11 (`\label{Thmain}`, `Paths_in_Graphs-3.tex:727-757`): Missing Vertex-Degree Bound for `(3) ⇒ (1)`

- **Source statement**: Theorem 11 (Section 6, `Paths_in_Graphs-3.tex:727-739`) states that for any rooted graph $\Gamma$ with controlled cycles (note that `% with uniformly bounded degree.` is commented out on line 728, whereas uniform boundedness of vertex degrees is explicitly assumed in Theorem 12 on line 769), the following are equivalent: (1) $P(\Gamma)$ has bounded geometry, (2) $P(\Gamma)$ has property A, and (3) $P(\Gamma)$ satisfies the Higson–Roe condition.
- **Note**: Without a vertex-degree bound (or an additional structural restriction such as being a cactus graph), the implication `(3) ⇒ (1)` (and likewise `(2) ⇒ (1)`) is false. In the proof of `(3) ⇒ (1)` (lines 750–754), unbounded geometry yields simple paths intersecting arbitrarily many cycles $C_1, \ldots, C_m$ of length $\le n$, but without controlling vertex degrees all such cycles can share the same pair of vertices on $\gamma_m$, preventing simultaneous independent switching into a Hamming cube $(\mathbb{Z}/2\mathbb{Z})^m$.
- **Verified counterexamples** (`Papers/arxiv_2511_15855/PropertyA.lean`, standard Lean axioms only):
  - **Multigraph counterexample**: `Papers.arxiv_2511_15855.not_thmain_without_degree_bound_multigraph` constructs `bananaGraph` (two vertices joined by infinitely many parallel edges). Every cycle has length $2$, so `bananaGraph` is a connected loopless graph with controlled cycles; every component $P_v(\Gamma)$ has diameter $\le 2$, so $P(\Gamma)$ has weight-free property A, property A, and the Higson–Roe condition, while $B_3(\gamma)$ is infinite so bounded geometry fails.
  - **Simple-graph counterexample**: `Papers.arxiv_2511_15855.not_thmain_without_degree_bound_simple` constructs `completeBipartiteTwoNat` ($K_{2, \infty}$). It is a connected **simple** graph with controlled cycles (every cycle has length $4$, and distinct simple paths with the same endpoints always diverge on a $4$-cycle), every simple path has length $\le 3$ so every component $P_v(\Gamma)$ has diameter $\le 6$ (hence $P(\Gamma)$ has weight-free property A, property A, and the Higson–Roe condition), yet $B_5(\gamma)$ is infinite so $P(\Gamma)$ does not have bounded geometry.
- **Adjusted formulations & unconditional results** (`Papers/arxiv_2511_15855/BoundedGeometry.lean`, `Papers/arxiv_2511_15855/PropertyA.lean`):
  - **Theorem 10 holds literally without any vertex-degree bound**: `hasBoundedGeometry_pathSpace_iff`.
  - **Unconditional implications `(1) ⇒ (2) ⇒ (3)`**: `hasPropertyA_pathSpace_of_hasBoundedGeometry`, `satisfiesHigsonRoe_pathSpace_of_hasPropertyA`.
  - **Repair under uniformly bounded vertex degrees** (matching the commented-out hypothesis on line 728 and Theorem 12 on line 769): `thmain_tfae_of_boundedDegree`, `hasBoundedGeometry_iff_hasPropertyA_of_boundedDegree`, `hasBoundedGeometry_iff_satisfiesHigsonRoe_of_boundedDegree` (jointly non-vacuous on both bounded-geometry and unbounded-geometry graphs via `nonvacuity_controlledCycles_boundedDegree_examples` in `ExamplesNowak.lean`).
  - **Repair for cactus graphs without any vertex-degree bound**: `thmain_tfae_of_cactus`, `hasBoundedGeometry_iff_hasPropertyA_of_cactus`, `hasBoundedGeometry_iff_satisfiesHigsonRoe_of_cactus`.

### 2. Example 1 (`Paths_in_Graphs-3.tex:359`): Perimeter Cycle Length Arithmetic

- **Source statement**: Line 359 states that in the bi-infinite ladder graph, $\gamma = (e_1, e_2, e_5)$ and $\varepsilon = (e_3, e_6, e_7)$ diverge on a cycle of length $8$.
- **Note**: The symmetric difference $\gamma \Delta \varepsilon = \{e_1, e_2, e_5, e_7, e_6, e_3\}$ is a cycle of length $6$, not $8$.
- **Resolution**: Since $6 > 4$, $\gamma \sim_4 \delta$ and $\delta \sim_4 \varepsilon$ while $\gamma \nsim_4 \varepsilon$ still holds, so transitivity of $\sim_4$ fails and the conclusion of Example 1 (the bi-infinite ladder is not a graph with controlled cycles) is valid as stated. Proved in `Papers/arxiv_2511_15855/ExamplesGraphs.lean` (`not_ladderPathGamma_equiv_eps`, `not_hasControlledCycles_ladderGraph`).

### 3. Minor Indexing Typos Reconciled with Compiled Figures

- **Example 2 (`Paths_in_Graphs-3.tex:368`)**: The text writes $j = 0, 1, 2, \ldots, l$ ($l + 1$ indices) for the parallel branches between non-adjacent cut vertices, while the adjacent-vertex clause uses "$l$ edges", the TikZ diagram for $l = 3$ displays $3$ branches, and the final sentence states that $\Gamma_{\mathbf{k}, l}$ is a cactus graph only when $l = 2$. Formalized with $l$ branches (`Fin l`) in `ExamplesGraphs.lean` (`gammaKL`, `gammaKL_isCactusGraph_iff`), matching the figure and the cactus characterization.
- **Example 5 (`Paths_in_Graphs-3.tex:636`) and Section 7 Remark 3 (`Paths_in_Graphs-3.tex:786`)**: The prose writes $\mathbf{k} = (1, 2, 3, \ldots)$ and $\mathbf{k} = (1, 3, 5, \ldots)$, whereas Example 2 specifies $k_0 = 0$ and the TikZ diagrams label the root $v_0$ at $x = 0$ with cut vertices at $0, 1, 2, \ldots$ (Example 5) and $0, 2, 4, 6, \ldots$ (Remark 3). Formalized with $k_i = i$ (`ExamplesNowak.lean`) and $k_i = 2i$ (`HausdorffMetric.lean`), matching the figures and distance bounds.

## Source & Attribution

- **Title**: *Paths in graphs: bounded geometry and property A*
- **Author(s)**: V. Manuilov
- **Copyright**: Copyright © 2025 V. Manuilov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.15855 (`arXiv:2511.15855v1`); arXiv math.MG
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Context

Every compiled definition, lemma, theorem, corollary, and example in `Paths_in_Graphs-3.tex` (`arXiv:2511.15855`) is formalized inside `namespace Papers.arxiv_2511_15855`, together with all three concluding remarks of Section 7 (with the full Theorem 10, Theorem 11, and Theorem 12 analogues for the oriented loop space $L(\Gamma)$ of Remark 2 proved for all loopless cactus graphs, and the metric/isometry/$\ell_2$-embedding/orientation-sensitivity theory proved for all loopless graphs).

One substantive repairable source discrepancy is documented in [Formalization Notes](#formalization-notes):
- **Theorem 11 (`\label{Thmain}`, Section 6, `Paths_in_Graphs-3.tex:727-757`)**: As compiled, the hypothesis of uniformly bounded vertex degrees is commented out on line 728 (while retained in Theorem 12 on line 769). Without a vertex-degree bound, the implications `(1) ⇒ (2) ⇒ (3)` hold unconditionally (`hasPropertyA_pathSpace_of_hasBoundedGeometry`, `satisfiesHigsonRoe_pathSpace_of_hasPropertyA`), and Theorem 10 holds literally without a degree bound (`hasBoundedGeometry_pathSpace_iff`), whereas `(3) ⇒ (1)` (and `(2) ⇒ (1)`) fail on both an infinite-multiplicity banana multigraph (`not_thmain_without_degree_bound_multigraph`) and the simple graph $K_{2,\infty}$ (`not_thmain_without_degree_bound_simple`). We prove adjusted formulations of the full equivalence `(1) ⇔ (2) ⇔ (3)` under uniformly bounded vertex degree (`thmain_tfae_of_boundedDegree`) and, with no degree bound at all, for cactus graphs (`thmain_tfae_of_cactus`).

Minor arithmetic and indexing typos in Example 1 (cycle length $6$ rather than $8$), Example 2 ($l$ branches rather than $l+1$), Example 5, and Section 7 Remark 3 are also recorded in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents |
|---|---|
| `Papers/arxiv_2511_15855.lean` | Top-level umbrella exporting all 19 leaf modules |
| `Papers/arxiv_2511_15855/Defs.lean` | Core coarse geometry (§1) and multigraph/controlled-cycle (§2–§3) definitions |
| `Papers/arxiv_2511_15855/CoarseGeometry.lean` | Lemma 1 (coarse disjoint union well-definedness), Property A $\Rightarrow$ Higson–Roe, bilipschitz pullback, bounded geometry bridges |
| `Papers/arxiv_2511_15855/HammingObstacles.lean` | Nowak's Higson–Roe obstruction and Ostrovskii's bounded-geometry non-Property-A subspace theorem for Hamming cubes |
| `Papers/arxiv_2511_15855/GraphPaths.lean` | Lemma 2 (path edge-set injectivity), cycle decomposition of $\gamma \Delta \delta$, Theorem 4 (cactus $\Rightarrow$ controlled cycles), Lemma 5 ($\Theta$-subgraphs), Remark 8 (cactus $P_v(\Gamma)$ finiteness) |
| `Papers/arxiv_2511_15855/CycleCombinatorics.lean` | Combinatorial lemmas (unimodality, Erdős–Szekeres, greedy independent sets, bounded-depth parent trees, block pigeonhole, Hamming symmetric-difference bilipschitz bounds) |
| `Papers/arxiv_2511_15855/CycleSplicing.lean` | Path indexing, subpaths, cycle entry/exit vertices, cycle splicing, and $(s, t)$-fiber bounds |
| `Papers/arxiv_2511_15855/CycleExtractionBase.lean` | One-hop and BFS distance bounds on $\gamma$-vertices in controlled-cycle graphs |
| `Papers/arxiv_2511_15855/CycleExtraction.lean` | Vertex-disjoint and interval-disjoint cycle extraction and $(2, n)$-bilipschitz Hamming cube embeddings |
| `Papers/arxiv_2511_15855/PathMetric.lean` | Symmetric-difference metrics on $S(\Gamma)$, $P_v(\Gamma)$, $P(\Gamma)$, Lemma 6 (isometry into $(\mathbb{Z}/2\mathbb{Z})^E$), uniform discreteness, Corollary 7 (coarse embedding into $\ell_2$), Remark 9 (tree metric on $S(\Gamma)$) |
| `Papers/arxiv_2511_15855/BoundedGeometry.lean` | Theorem 10 without degree bound, plus bounded-degree and cactus Hamming-cube extraction |
| `Papers/arxiv_2511_15855/PropertyA.lean` | Theorem 11: unconditional `(1) ⇒ (2) ⇒ (3)`, uniform-diameter Property A, counterexamples (`bananaGraph`, `K_{2,\infty}`), and adjusted formulations (`thmain_tfae_of_boundedDegree`, `thmain_tfae_of_cactus`) |
| `Papers/arxiv_2511_15855/ExamplesGraphs.lean` | Example 1 (bi-infinite ladder fails controlled cycles) and Example 2 ($\Gamma_{\mathbf{k}, l}$ cactus characterization and controlled cycles) |
| `Papers/arxiv_2511_15855/ExamplesThetaChain.lean` | Example 3 ($\Theta$-chain with controlled cycles) and Example 7 / §6 characterization of bounded geometry, Property A, and Higson–Roe via cycle lengths $\to \infty$ |
| `Papers/arxiv_2511_15855/ExamplesFanGraph.lean` | Example 4 (fan graph with controlled cycles), Remark 8 (infinite $P_v(\Gamma)$), and cycle finiteness |
| `Papers/arxiv_2511_15855/ExamplesNowak.lean` | Example 5 (scaled isometry of $P(\Gamma_{\mathrm{id}, 2})$ with Nowak's space), Example 6 ($\Gamma_{\mathbf{k}_1, l}$ vs $\Gamma_{\mathbf{k}_2, l}$), Example 7 / §6 for Example 4, and joint-hypothesis non-vacuity witness |
| `Papers/arxiv_2511_15855/HausdorffMetric.lean` | Section 7 Remark 3: genuine metric-graph realization of $\Gamma_{2\cdot, 2}$ and `Metric.hausdorffDist` bounds ($\le 1$ on $P_{v_{2n}}$, $\le 3/2$ on $P_{v_{2n+1,\pm}}$), failing bounded geometry while satisfying Property A |
| `Papers/arxiv_2511_15855/LoopSpaceBase.lean` | Section 7 Remark 2 foundations: oriented loop space $L(\Gamma)$, isometry into $(\mathbb{Z}/2\mathbb{Z})^{\vec E}$, $\ell_2$ coarse embedding, orientation sensitivity, cut-flow conservation, and cactus closed-trail cycle structure |
| `Papers/arxiv_2511_15855/LoopSpace.lean` | Section 7 Remark 2 main results: Theorems 10, 11 (`List.TFAE`), and 12 for $L(\Gamma)$ on all loopless cactus graphs |
| `Papers/arxiv_2511_15855/ConcludingRemarks.lean` | Section 7 Theorem 12 for $P(\Gamma)$ (bounded-degree controlled-cycle and cactus graphs) plus concrete $P(\Gamma)$ and $L(\Gamma)$ instantiations on $\Gamma_{\mathrm{id}, 2}$ and $\Gamma_{i^2, 2}$ |

## Paper-to-Lean Correspondence

| Paper Item | Lean Declaration (`Papers.arxiv_2511_15855.*`) |
|---|---|
| §1 Lemma 1 | `coarseDisjointUnion_coarselyEquivalent` |
| §1 Property A $\Rightarrow$ Higson–Roe | `HasPropertyA.satisfiesHigsonRoe` |
| §2 Lemma 2 | `walk_eq_of_isPath_of_edgeFinset_eq`, `RootedSimplePath.ext_edgeFinset`, `EndpointSimplePath.ext_edgeFinset` |
| §3 Definition 3 | `PathEquivAtLevel`, `HasControlledCycles` |
| §3 Theorem 4 | `IsCactusGraph.hasControlledCycles` |
| §3 Example 1 | `ladderGraph`, `not_hasControlledCycles_ladderGraph` |
| §3 Example 2 | `gammaKL`, `gammaKL_isCactusGraph_iff`, `gammaKL_hasControlledCycles` |
| §3 Example 3 | `example3Graph`, `example3Graph_hasControlledCycles` |
| §3 Example 4 | `example4Graph`, `example4Graph_hasControlledCycles` |
| §3 Lemma 5 | `HasControlledCycles.theta_two_max_cycles_eq`, `HasControlledCycles.theta_two_shortest_eq` |
| §4 Lemma 6 | `pathIndicator_dist_eq`, `pathIndicator_isometry` |
| §4 Uniform discreteness | `isUniformlyDiscrete_rootedSimplePath`, `isUniformlyDiscrete_pathSpace` |
| §4 Example 5 | `example5Equiv`, `example5Equiv_dist`, `example5_pathSpace_scaled_isometry` |
| §4 Corollary 7 | `rootedSimplePath_coarselyEmbeddable_hilbert`, `pathSpace_coarselyEmbeddable_hilbert` |
| §4 Remark 8 | `example4Graph_endpointSimplePath_infinite`, `IsCactusGraph.endpointSimplePath_finite` |
| §4 Remark 9 | `rootedSimplePathTree_isTree`, `rootedSimplePathTree_dist_unbounded_of_symmDiffDist_two` |
| §5 Theorem 10 | `hasBoundedGeometry_pathSpace_iff` |
| §5 Example 6 & §6 | `example6_gammaKL_id_not_hasBoundedGeometry`, `example6_gammaKL_id_not_hasPropertyA`, `example6_gammaKL_sq_hasBoundedGeometry`, `example6_gammaKL_sq_hasPropertyA` |
| §5 Example 7 & §6 | `example3Graph_hasBoundedGeometry_iff_tendsto`, `example3Graph_hasPropertyA_iff_tendsto`, `example4Graph_hasBoundedGeometry`, `example4Graph_hasPropertyA` |
| §6 Theorem 11 | `hasPropertyA_pathSpace_of_hasBoundedGeometry`, `satisfiesHigsonRoe_pathSpace_of_hasPropertyA`, `not_thmain_without_degree_bound_multigraph`, `not_thmain_without_degree_bound_simple`, `thmain_tfae_of_boundedDegree`, `thmain_tfae_of_cactus` |
| §7 Theorem 12 | `exists_boundedGeometry_not_hasPropertyA_of_not_hasBoundedGeometry_of_boundedDegree`, `exists_boundedGeometry_not_hasPropertyA_of_not_hasBoundedGeometry_of_cactus` |
| §7 Remark 2 ($L(\Gamma)$) | `OrientedLoopSpace`, `orientedLoopIndicator_isometry`, `orientedLoopSpace_coarselyEmbeddable_hilbert`, `orientedLoop_dist_reverse_cycle`, `orientedLoopSpace_hasBoundedGeometry_iff_of_cactus`, `orientedLoopSpace_thmain_tfae_of_cactus`, `orientedLoopSpace_exists_boundedGeometry_not_hasPropertyA_of_cactus` |
| §7 Remark 3 ($d^H$) | `doubleChainHausdorff_cut_le_one`, `doubleChainHausdorff_inner_le_three_halves`, `doubleChainHausdorff_not_hasBoundedGeometry`, `doubleChainHausdorff_hasPropertyA` |
