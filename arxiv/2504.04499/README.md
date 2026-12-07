# Binary Weight Allocation for Multi-Objective Path Optimization (`arXiv:2504.04499`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Wei-Chang Yeh, *Binary Weight Allocation for Multi-Objective Path
Optimization: Efficient Earliest and Latest Path Discovery in Network Systems*
(`arXiv:2504.04499v1`), built on `Mathlib` and `CslibFrontier` and verified entirely under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All sound definitions, the Binary-Addition-Tree (BAT) ordering and Algorithm BAT enumeration
(Section 4.1), first connected vector $X_{\mathrm{FC}}$ and Region 1 guaranteed disconnection
(Section 4.2), **Theorem 1**, **Theorem 2**, **Theorem 3**, the earliest-path half of
**Corollary 1** (Section 5.5), executable `CslibFrontier` Dijkstra correctness, STEP 2
predecessor path reconstruction, and Section 5.4 binary-heap $O((|V|+|E|)\log|V|)$ complexity
bounds, and the Section 6.1.1 earliest-path benchmark are formally proved under standard Lean
axioms. Three claims concerning the complementary latest-path weighting $W(a_i) = 2^{m-i}$ and
post-latest connectivity (**Theorem 4**, the latest-path half of **Corollary 1**, and the
three-region claim that every vector after the latest path is connected) are false under the
paper's standing assumptions and are formally disproved by explicit finite counterexamples under
standard Lean axioms; downstream claims relying on those refuted statements are omitted.

## Source & Attribution

- **Title**: *Binary Weight Allocation for Multi-Objective Path Optimization: Efficient Earliest and Latest Path Discovery in Network Systems*
- **Author(s)**: Wei-Chang Yeh
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2504.04499v1 (`arXiv:2504.04499v1`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Formalization Author**: Google DeepMind
- **Formalization Code License**: Apache-2.0 (https://www.apache.org/licenses/LICENSE-2.0)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Theorem 4 (`main.tex:367`, `arXiv:2504.04499v1`) and Corollary 1, latest-path part (`main.tex:370-378`, `arXiv:2504.04499v1`) — complementary weights `2^(m - i)` vs. reverse BAT order (`main.tex:266`)**:
   In BAT ordering `≪` (`main.tex:107`, `main.tex:116`, Table 1), binary vectors are compared from highest
   index `m` down to `1`, which is order-isomorphic to $\sum_{i=1}^m x_i 2^{i-1}$
   (`batLt_iff_earliestVecWeight_lt`). Assigning complementary weights $W(a_i) = 2^{m-i}$
   reverses the *index* order rather than the *bit* values:
   $\sum_{i=1}^m x_i 2^{m-i} = \sum_{j=1}^m x_{m+1-j} 2^{j-1}$. Consequently, minimizing
   $W(a_i) = 2^{m-i}$ is order-isomorphic to forward (left-to-right) lexicographical order
   `lexLt` (`lexLt_iff_latestVecWeight_lt`, `isMinWeightPath_latest_iff_isLexMinPath`),
   equivalently finding the BAT-earliest path on the arc-reversed network `N.reverseArcs`
   (`isMinWeightPath_latest_iff_reverseArcs_earliest`). On single-arc paths this agrees with
   reverse BAT order (`batLt_single_iff_latestVecWeight_gt`), but on multi-arc paths — even
   between two simple paths of the same arc count — it does not reverse `≪`.
   Under all standing assumptions of Section 2.4 (`main.tex:126-130`: finite connected simple
   undirected binary-state network with no self-loops or parallel arcs, bijectively indexed edges,
   and distinct source and sink), `Papers.arxiv_2504_04499.not_theorem4_latest_path_is_bat_latest`
   negates Theorem 4 on the connected 3-vertex triangle `Papers.arxiv_2504_04499.triangleNetwork`
   (where the unique minimum-weight path under $W(a_i) = 2^{m-i}$ is `0 → 2` of weight `2` and BAT
   value `2`, strictly earlier in BAT order than `0 → 1 → 2` of weight `5` and BAT value `5`),
   and `Papers.arxiv_2504_04499.benchmark_section6_1_latest_discrepancy` also witnesses this on
   the paper's own 6-vertex, 8-arc benchmark network. Similarly,
   `Papers.arxiv_2504_04499.not_corollary1_latest_equal_length`,
   `Papers.arxiv_2504_04499.not_corollary1_latest_equal_distance`, and
   `Papers.arxiv_2504_04499.not_latestVecWeight_antitone_batLt` negate the latest-path half
   of Corollary 1 on the connected 4-cycle `Papers.arxiv_2504_04499.cycle4Network`, whose two
   simple `0`-`3` paths both have exact length `2` and identical unit-weight traditional distance
   `2`, yet `0 → 2 → 3` has smaller BAT value `6 < 9` *and* smaller latest weight `6 < 9` than
   `0 → 1 → 3`.
   - Downstream results not formalized (depend on Theorem 4): the latest-path optimality claims in
     Section 5.2 (`main.tex:266`), Section 5.3 (`main.tex:310`), and Section 6.1.2
     (`main.tex:477-478`, claiming `1 → 3 → 5 → 6` is the BAT-latest simple path of the benchmark
     network).
   - Downstream results not formalized (depend on Corollary 1, latest-path part): the
     reversed-inequality conclusion for $W(a_i) = 2^{m-i}$ in Section 5.5.2 (`main.tex:378`).
2. **Section 6.1.2 benchmark network (`main.tex:390`, `main.tex:477`)**:
   On the paper's 6-node, 8-arc network (`Papers.arxiv_2504_04499.benchmarkNetwork`),
   `Papers.arxiv_2504_04499.benchmark_section6_1_latest_discrepancy` verifies that Dijkstra with
   $W(a_i) = 2^{m-i}$ indeed returns `1 → 3 → 5 → 6` (0-based `0 → 2 → 4 → 5`, latest weight `73`,
   BAT value `146`), while the unique *true* BAT-latest simple path is the 4-arc path
   `1 → 2 → 4 → 5 → 6` (0-based `0 → 1 → 3 → 4 → 5`, arcs `{a₁, a₃, a₆, a₈}`, BAT value `165`,
   proved in `benchmarkTrueLatestPath_isLatestPath`).
3. **Three-region characterization after the true BAT-latest path (`main.tex:34`, `main.tex:45`, `main.tex:56`, `main.tex:254`, `main.tex:499`, `arXiv:2504.04499v1`)**:
   For the *true* BAT-latest simple path $P_{\mathrm{lat}}$ (whose existence and uniqueness are
   proved in `exists_unique_isLatestPath`), no vector strictly following $X_{P_{\mathrm{lat}}}$
   in BAT order can be the indicator vector of a simple source-to-sink path
   (`not_isSimplePathVec_of_batLt_latestPath`, matching `main.tex:56`, `main.tex:254`). However, vectors
   strictly following $X_{P_{\mathrm{lat}}}$ can still be disconnected in $G(X)$, as proved in
   `Papers.arxiv_2504_04499.not_all_vecs_after_latest_path_connected` on
   `Papers.arxiv_2504_04499.cycle4Network` (with its *true* BAT-latest simple path `0 → 1 → 3`,
   BAT value `9`, followed by the disconnected state vector `(0, 1, 0, 1)` of BAT value `10`) and
   likewise on `Papers.arxiv_2504_04499.benchmarkNetwork` (via `(0, 0, 0, 0, 0, 1, 1, 1)` of BAT
   value `224 > 165`, in `Papers.arxiv_2504_04499.benchmark_section6_1_latest_discrepancy`),
   contradicting the stronger connectivity wording in `main.tex:34`, `main.tex:45`, `main.tex:499`.
   - Downstream results not formalized (depend on the three-region connectivity claim): the claim
     that every binary state vector strictly following the latest path is guaranteed to be
     connected (`main.tex:34`, `main.tex:45`, `main.tex:499`).
4. **Minor source notation notes (`main.tex:86`, `main.tex:342`, `main.tex:390`, `main.tex:452`)**:
   The Section 6.1 worked example uses the 6-vertex, 8-arc graph (`main.tex:390-391`) and switches
   between 1-based (`1..6`) and 0-based (`0..5`) vertex labels in Section 6.1.1; Iteration 6
   (`main.tex:452`) writes `distance is 37` after computing `dist[5] = 69` in Iterations 4–5
   (`1 + 4 + 64 = 69`, confirmed in `benchmark_section6_1_earliest`). In Theorem 2's proof
   (`main.tex:342`), the prose writes "either both paths exclude $a_j$" where the preceding line
   (`main.tex:337`) correctly states $x_j = p_j$ for all $j > i$.

## Module Overview

- `Papers/arxiv_2504_04499/Defs.lean`: `StateVec`, `batLt`, `lexLt`, `earliestArcWeight`,
  `latestArcWeight`, `vecWeight`, `BinaryStateNetwork`, `subgraph`, `IsConnectedVec`,
  `walkWeight`, `walkVec`, `IsFirstConnectedVec`, `IsForwardMinCut`, `IsMinWeightPath`,
  `IsEarliestPath`, `IsLatestPath`, `IsLexMinPath`, and `reverseArcs`.
- `Papers/arxiv_2504_04499/BatOrder.lean`: Eq. (3) geometric sum identity, BAT and forward
  lexicographical order-weight isomorphisms, injectivity of binary weights, full formalization
  and correctness of Algorithm BAT (`batStep`, `batEnum`), and Section 1 / Table 1 examples.
- `Papers/arxiv_2504_04499/PathOptimality.lean`: walk-weight minimization on simple paths,
  injectivity of path indicator vectors and binary weights, **Theorems 1–3**, first connected
  vector $X_{\mathrm{FC}}$ and Region 1 disconnection, forward minimum cuts, positive `lexLt`
  characterization of latest weights, true BAT-latest path existence and Region 3 no-simple-path
  property, and **Corollary 1 (earliest-path part)**.
- `Papers/arxiv_2504_04499/Dijkstra.lean`: `CslibFrontier` `ListInstance` bridge
  (`toDijkstraInstance`), exact distance equivalence with `SimpleGraph.Walk`, executable
  Dijkstra correctness (`dijkstra_earliest_correct`, `dijkstra_latest_correct`), STEP 2
  predecessor path reconstruction (`reconstructPath`), and Section 5.4 operation-count and
  binary-/Fibonacci-heap asymptotic complexity bounds (`exists_costHoare_binaryWeight_logLinear`,
  `exists_costHoare_binaryWeight_linearithmic`).
- `Papers/arxiv_2504_04499/Counterexamples.lean`: standing-hypothesis non-vacuity witnesses
  (`triangleNetwork`, `cycle4Network`, `benchmarkNetwork`), formal disproofs of Theorem 4,
  Corollary 1 (latest-path part), and post-latest connectivity, plus full verification of the
  Section 6.1.1 and Section 6.1.2 worked examples.
- `Papers/arxiv_2504_04499.lean`: package umbrella re-exporting all five modules.

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2504_04499.*`) | Status |
| :--- | :--- | :--- |
| Section 1–2.3 BAT order `≪` & example (`main.tex:29-32, 107, 116`) | `batLt`, `batLt_iff_earliestVecWeight_lt`, `section1_bat_example` | Proved |
| Section 4.1 Algorithm BAT & Table 1 (`main.tex:167-205`) | `batStep`, `batEnum`, `earliestVecWeight_batStep`, `batEnum_pairwise_batLt`, `mem_batEnum`, `table1_batEnum_five` | Proved |
| Section 4.2 First connected vector `X_FC` & Region 1 (`main.tex:214-221`) | `BinaryStateNetwork.IsFirstConnectedVec`, `BinaryStateNetwork.exists_unique_isFirstConnectedVec`, `BinaryStateNetwork.isFirstConnectedVec_walkVec_of_isEarliestPath`, `BinaryStateNetwork.not_isConnectedVec_of_batLt_earliestPath`, `BinaryStateNetwork.isForwardMinCut_arc_false` | Proved |
| Section 5.2 Unique path weights & earliest monotonicity (`main.tex:260-265`) | `earliestVecWeight_injective`, `latestVecWeight_injective`, `BinaryStateNetwork.earliestWeight_path_injective`, `BinaryStateNetwork.latestWeight_path_injective` | Proved |
| Section 5.3–5.4 Dijkstra execution, STEP 2 reconstruction & `O((|V|+|E|) log |V|)` complexity (`main.tex:275-321`) | `BinaryStateNetwork.toDijkstraInstance`, `BinaryStateNetwork.dijkstra_earliest_correct`, `BinaryStateNetwork.dijkstra_latest_correct`, `BinaryStateNetwork.reconstructPath`, `BinaryStateNetwork.dijkstra_binaryWeight_op_counts`, `BinaryStateNetwork.exists_costHoare_binaryWeight_logLinear` | Proved |
| Theorem 1 (`main.tex:333`) | `BinaryStateNetwork.theorem1_earliest_path_exists`, `BinaryStateNetwork.reconstructPath_isEarliestPath` | Proved |
| Theorem 2 & Eq. (3) (`main.tex:336-358`) | `sum_range_two_pow`, `BinaryStateNetwork.isMinWeightPath_earliest_iff_isEarliestPath`, `BinaryStateNetwork.theorem2_earliest_path_is_bat_earliest` | Proved |
| Theorem 3 (`main.tex:364`) | `BinaryStateNetwork.theorem3_latest_path_exists`, `BinaryStateNetwork.reconstructPath_isLexMinPath` | Proved |
| Theorem 4 (`main.tex:367`) | `not_theorem4_latest_path_is_bat_latest` (and true characterization `BinaryStateNetwork.isMinWeightPath_latest_iff_isLexMinPath`) | Refuted |
| Corollary 1, earliest-path part (`main.tex:370-377`) | `BinaryStateNetwork.corollary1_earliest_iff`, `BinaryStateNetwork.corollary1_earliest_min_on_set` | Proved |
| Corollary 1, latest-path part (`main.tex:370-378`) | `not_corollary1_latest_equal_length`, `not_corollary1_latest_equal_distance`, `not_latestVecWeight_antitone_batLt` | Refuted |
| Three-region post-latest no-simple-paths vs. connectivity (`main.tex:34, 45, 56, 254, 499`) | `BinaryStateNetwork.not_isSimplePathVec_of_batLt_latestPath` (true), `not_all_vecs_after_latest_path_connected` (refuted) | Partial / Refuted |
| Section 6.1.1 & 6.1.2 Benchmark examples (`main.tex:390-487`) | `benchmark_section6_1_earliest`, `benchmarkTrueLatestPath_isLatestPath`, `benchmark_section6_1_latest_discrepancy` | Proved / Discrepancy logged |
