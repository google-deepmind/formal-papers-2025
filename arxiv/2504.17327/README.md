# Simpler Universally Optimal Dijkstra (`arXiv:2504.17327`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of *Simpler Universally Optimal Dijkstra* by Ivor van der Hoog, Eva Rotenberg, and Daniel Rutschmann, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) across 18 modules in `namespace Papers.arxiv_2504_17327`.

## Source & Attribution

- **Title**: *Simpler Universally Optimal Dijkstra*
- **Author(s)**: Ivor van der Hoog, Eva Rotenberg, Daniel Rutschmann
- **Copyright**: © 2025 Ivor van der Hoog, Eva Rotenberg, and Daniel Rutschmann
- **Source**: https://arxiv.org/abs/2504.17327 (`arXiv:2504.17327`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Mathematical Overview

Every compiled definition, invariant, algorithm, lemma, observation, corollary, and theorem of `arXiv:2504.17327` (Sections 1–5 and Appendix A) is formalized on Mathlib's `Digraph V` carrier with positive real edge weights `w : V → V → ℝ`:

1. **Timestamp-optimal heap (Section 3)**: Authentic Fibonacci trees and Fibonacci heaps (`FibTree.lean`, `FibonacciHeap.lean`), working-set vs. timestamp comparison and suffix-minimum bitstring maintenance (`SuffixBitstring.lean`), the Bucket Invariant and `findBucket` (`BucketDefs.lean`), and the full amortized complexity proof (`TimestampHeap.lean`: amortized $O(1)$ `push` and `decreaseKey`, amortized $O(1 + \log_2(b_i - a_i))$ `pop`).
2. **Universal time optimality of Dijkstra (Section 4)**: Dijkstra's algorithm with our timestamp-optimal heap (`Dijkstra.lean`), interval-to-linearization bounds (`Intervals.lean`, `IntervalBounds.lean`), binary and 3-way affine linear decision tree information-theoretic lower bounds (`DecisionTrees.lean`), and the Main Theorem establishing universal time optimality (`UniversalOptimality.lean`).
3. **Universal comparison optimality (Appendix A)**: Unweighted BFS levels, bottleneck vertices, and bottleneck-chain compression (`Graph.lean`, `BottleneckChains.lean`, `CompressedAccounting.lean`, `CompressedSteps.lean`, `CompressedAdvance.lean`, `CompressedDijkstra.lean`), proving `≤ 54 m_f + 408 ⌊log₂ ℓ⌋` comparisons (exact `0` when `m_f = 0, ℓ = 1`); adversary linear decision tree lower bounds (`LowerBounds.lean`, proving `≥ m_f / 3` for binary and `≥ m_f / 5` for 3-way trees); exact double-counting bounds for the subset-maximum query game (`MaxQueryAndCounterexamples.lean`); and the Final Theorem proving universal comparison optimality with zero additive constant (`UniversalOptimality.lean`, factor `≤ 678` binary and `≤ 1302` 3-way).
4. **Joint non-vacuity (`UniversalOptimality.lean`)**: `headline_joint_nonvacuity_witness` constructs a concrete 5-vertex digraph combining a nontrivial bottleneck chain, a non-bottleneck diamond, a terminal bottleneck vertex, a genuine forward edge (`m_f > 0`), and multiple linearizations (`ℓ ≥ 2`), instantiating all headline upper and lower bounds simultaneously.

## Summary of Formalized Claims

| Source Claim (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2504_17327.*`) | Module |
| :--- | :--- | :--- |
| Section 2 working-set bound `w_i ≤ b_i - a_i` (`main.tex:259-275`) | `workingSetSize_le_timestampDiff` | `SuffixBitstring.lean` |
| Bucket Invariant `\ref{inv:buckets}` (`main.tex:306-315`) | `BucketHeap.BucketInv`, `BucketHeap.empty_inv` | `BucketDefs.lean` |
| Lemma `\ref{lemm:get_bucket}` (`main.tex:334-345`) | `findBucket`, `findBucket_spec` | `BucketDefs.lean` |
| Timestamp-optimal heap Theorem (`main.tex:350-352`) | `timestamp_optimal_summary` | `TimestampHeap.lean` |
| Algorithm 1 `\ref{algo:dijkstra}` (`main.tex:205-228`) | `dijkstraRun`, `dijkstraRun_correct`, `dijkstraRun_isDistOrder` | `Dijkstra.lean` |
| Corollary `\ref{cor:runtime}` (`main.tex:393-396`) | `dijkstraRun_runtime_bound` | `Dijkstra.lean` |
| Lemma `\ref{lemm:points_define_linearizations}` (`main.tex:415-432`) | `points_define_linearizations` | `Intervals.lean` |
| Lemma `\ref{lemm:intervals_to_linearizations}` (`main.tex:434-446`) | `intervals_to_linearizations_repaired`, `literal_intervals_to_linearizations_false` | `Intervals.lean` |
| Main Theorem (Theorem 1.2 in [Haeupler24], `main.tex:451-461`) | `dijkstraRun_universal_time_upper`, `dijkstraRun_universally_optimal_time`, `dijkstraRun_universally_optimal_time_tri` | `UniversalOptimality.lean` |
| Bottleneck Observation (`main.tex:526-529`) | `bottleneck_spDist_eq_add`, `dijkstraRun_bottleneck_parent` | `Graph.lean`, `Dijkstra.lean` |
| Algorithm 2 `\ref{algo:dijkstra_compressed}` (`main.tex:548-570`) | `compressedDijkstra`, `compressedDijkstra_correct`, `compressedDijkstra_isDistOrder`, `literal_algo2_wrong_output`, `literal_algo2_backward_clique_quadratic` | `CompressedDijkstra.lean`, `MaxQueryAndCounterexamples.lean` |
| Lemma `\ref{lemm:long_path_lower_bound}` (`main.tex:581-599`) | `long_path_lower_bound` | `IntervalBounds.lean` |
| Lemma `\ref{lemm:intervals_to_linearizations_better}` (`main.tex:601-606`) | `intervals_to_linearizations_better` | `IntervalBounds.lean` |
| Theorem `\ref{theo:dijkstra_compressed_comparisons}` (`main.tex:608-634`) | `compressedDijkstra_comparisons` | `CompressedDijkstra.lean` |
| Theorem `\ref{theo:dijkstra_comparison_lower_bound}` (`main.tex:636-664`) | `binLinearDT_forward_edge_lower_bound`, `triLinearDT_forward_edge_lower_bound`, `literal_forward_edge_lower_bound_false` | `LowerBounds.lean`, `MaxQueryAndCounterexamples.lean` |
| Subset-maximum query game (`main.tex:657-664`) | `maxQuery_double_count`, `maxQuery_det_lower_bound`, `maxQuery_rand_lower_bound`, `literal_maxQuery_rand_half_false` | `MaxQueryAndCounterexamples.lean` |
| Information-theoretic lower bound (`main.tex:460`, `672`) | `binLinearDT_info_lower_bound`, `triLinearDT_info_lower_bound` | `DecisionTrees.lean` |
| Final Theorem (`main.tex:666-674`) | `compressedDijkstra_universally_optimal_comparisons`, `compressedDijkstra_universally_optimal_comparisons_tri` | `UniversalOptimality.lean` |
| Joint non-vacuity witness | `headline_joint_nonvacuity_witness` | `UniversalOptimality.lean` |

## Formalization Notes

During formalization of `arXiv:2504.17327` (`main.tex`), four localized discrepancies were identified in intermediate statements or pseudocode. Every one is repairable while preserving all main theorems of the paper. For each note below, we prove both a compiling counterexample to the literal formulation under standard Lean axioms and the corresponding sharp repaired theorem used downstream:

1. **Interval-to-linearization bound (`Lemma \ref{lemm:intervals_to_linearizations}`, `main.tex:434-438`, `arXiv:2504.17327`)**:
   The statement omits the ambient range hypothesis $[a_i, b_i] \subseteq [c, c + n]$ that its proof (`main.tex:442`) implicitly uses when sampling $r_i \in [0, n]$ uniformly. Without an ambient range bound of width $n$, even a single interval $[0, 2^k]$ (`n = 1`, `|Z| = 1`) satisfies $\sum_{i=1}^n \log_2(b_i - a_i) = k > K \cdot (1 + \log_2 |Z|)$ for any constant $K \in \mathbb{R}$.
   - **Counterexample**: `Papers.arxiv_2504_17327.literal_intervals_to_linearizations_false` (`Intervals.lean`) proves that for every $K \in \mathbb{R}$ there exist integer intervals on `Fin 1` with $a_i + 1 \le b_i$ violating the unguarded inequality.
   - **Repaired theorem**: `Papers.arxiv_2504_17327.intervals_to_linearizations_repaired` (`Intervals.lean`) proves that for any $n$ integer intervals $[a_i, b_i] \subseteq [c, c + n]$ with $a_i < b_i$, $\prod_{i=1}^n (b_i - a_i) \le |Z| \cdot e^n$, $\sum_{i=1}^n \log(b_i - a_i) \le n + \log |Z|$, and $\sum_{i=1}^n \log_2(b_i - a_i) \le n \log_2 e + \log_2 |Z|$. Downstream, `intervals_to_linearizations_better` (`IntervalBounds.lean`) establishes the stronger zero-additive-constant bound $\sum_{v \ne s} \lfloor \log_2(b_v - a_v) \rfloor \le 11 \lfloor \log_2 \ell(G, s) \rfloor$.

2. **Forward-edge orientation typo (`main.tex:500-501`) and comparison lower bound (`Theorem \ref{theo:dijkstra_comparison_lower_bound}`, `main.tex:636-641`, `arXiv:2504.17327`)**:
   In `main.tex:501`, a forward edge $(u, v) \in E$ with $d(u) < d(v)$ is defined with the reversed tree-edge condition $(v, u) \notin T$ instead of $(u, v) \notin T$. Under the literal condition $(v, u) \notin T$, every edge of a directed path $0 \to 1 \to \dots \to n$ is a forward edge ($m_f = n$), whereas the distance order is unique and a `0`-comparison decision tree solves SSSP.
   - **Counterexample**: `Papers.arxiv_2504_17327.literal_forward_edge_lower_bound_false` (`MaxQueryAndCounterexamples.lean`) proves that on `pathDigraph n`, `literalForwardEdgeCount = n` while a `0`-comparison `BinLinearDT` solves SSSP for all positive weightings.
   - **Repaired theorems**: Using the intended condition $(u, v) \notin T$ (`IsForwardEdge` / `forwardEdgeCount`), `Papers.arxiv_2504_17327.binLinearDT_forward_edge_lower_bound` and `Papers.arxiv_2504_17327.triLinearDT_forward_edge_lower_bound` (`LowerBounds.lean`) prove that every binary (resp. 3-way) affine linear decision tree solving SSSP on $(G, s)$ must perform at least `forwardEdgeCount G w s / 3` (resp. `/ 5`) comparisons on some valid positive weighting $\bar{w}$ with distinct distances.

3. **Bottleneck-compressed Dijkstra pseudocode (`Algorithm \ref{algo:dijkstra_compressed}`, `main.tex:548-570`, `arXiv:2504.17327`)**:
   Two issues appear in the literal pseudocode of Algorithm 2:
   (a) In the main loop (`main.tex:559-566`), when popping the head $u = u_1$ of a bottleneck path $u_1, \dots, u_k$ with non-empty heap, the pseudocode advances `u ← u_j` *before* relaxing outgoing edges, and preprocessing (`main.tex:552-554`) had moved all outgoing edges of $u_2, \dots, u_k$ onto $u_1$, leaving $u_j$ with no remaining outgoing edges to relax. Thus redirected edges from $u_2, \dots, u_j$ are skipped, causing wrong shortest-path distances and a wrong vertex order.
   (b) Preprocessing all outgoing edges of $u_2, \dots, u_k$ onto $u_1$ also redirects backward edges; on a $(K + 1)$-vertex backward-clique bottleneck path (`m_f = 0`, `ℓ = 1`), this creates $(K + 2)(K - 1)/2 = \Omega(K^2)$ redirected edges at $u_1$.
   - **Counterexamples**: `Papers.arxiv_2504_17327.literal_algo2_wrong_output` (`MaxQueryAndCounterexamples.lean`) exhibits a 6-vertex graph where literal Algorithm 2 outputs wrong distance `100` (true `4`) and wrong order `[0, 1, 3, 4, 5, 2]`; `Papers.arxiv_2504_17327.literal_algo2_backward_clique_quadratic` exhibits the $(K + 1)$-vertex backward-clique bottleneck path with `forwardEdgeCount = 0`, `numLinearizations = 1`, and `(K + 2)(K - 1)/2` redirected edges.
   - **Repaired algorithm and theorem**: `Papers.arxiv_2504_17327.compressedDijkstra` (`CompressedAdvance.lean`, `CompressedDijkstra.lean`) retains original adjacency lists, relaxes only outgoing edges from traversed chain vertices that satisfy `hopDist v > hopDist u_i` (skipping guaranteed-non-improving backward/same-level edges cleanly via BFS levels), and performs exponential search along the remaining chain suffix. `compressedDijkstra_correct`, `compressedDijkstra_isDistOrder`, and `compressedDijkstra_comparisons` prove exact correctness and at most `54 * forwardEdgeCount G w s + 408 * Nat.log 2 (numLinearizations G s)` comparisons (exact `0` on `backCliqueDigraph K`).

4. **Randomized lower bound for the subset-maximum query game (`main.tex:662-663`, `arXiv:2504.17327`)**:
   In the proof of Theorem `\ref{theo:dijkstra_comparison_lower_bound}`, the paper states that any randomized strategy succeeding with probability `1/2` in finding the index of `1` in a permutation of `[m]` via subset-maximum queries requires `(m - 1) / 2` queries. The sharp lower bound is `m / 2 - 1` (smaller by `1/2`), achieved with equality for every `m ≥ 1`.
   - **Counterexample**: `Papers.arxiv_2504_17327.literal_maxQuery_rand_half_false` (`MaxQueryAndCounterexamples.lean`) proves that at `m = 2`, a `0`-query randomized strategy succeeds with probability `1/2` on every permutation (`0 < 1/2`), and at `m = 4`, uniformly querying a random pair `{i, j}` (`1` query) and outputting the non-maximum succeeds with probability `1/2` on every permutation (`1 < 3/2`).
   - **Sharp repaired bounds**: `Papers.arxiv_2504_17327.maxQuery_double_count` proves `m * #{π | wins} ≤ m! + ∑ π, queries π`, yielding both the exact deterministic lower bound `maxQuery_det_lower_bound` (`≥ m - 1`) and the sharp randomized lower bound `maxQuery_rand_lower_bound` (`m * P[success] ≤ 1 + E[queries]`, hence `E[queries] ≥ m / 2 - 1` whenever `P[success] ≥ 1/2`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2504_17327.lean` | Root umbrella re-exporting all 18 submodules |
| `Papers/arxiv_2504_17327/Graph.lean` | Directed walks, `spDist`, `IsDistOrder`, `numLinearizations`, BFS levels, bottleneck vertices |
| `Papers/arxiv_2504_17327/FibTree.lean` | Fibonacci trees, exponential degree-size bound, rank-indexed linking |
| `Papers/arxiv_2504_17327/FibonacciHeap.lean` | Fibonacci heap operations and exact amortized potential accounting |
| `Papers/arxiv_2504_17327/SuffixBitstring.lean` | Working-set vs. timestamp comparison (`w_i ≤ b_i - a_i`) and suffix-minimum bitstring |
| `Papers/arxiv_2504_17327/BucketDefs.lean` | Bucket heap structure, Bucket Invariant (`inv:buckets`), `findBucket` (`lemm:get_bucket`) |
| `Papers/arxiv_2504_17327/TimestampHeap.lean` | Full timestamp-optimal heap (`push`, `decreaseKey`, `pop`) and `timestamp_optimal_summary` |
| `Papers/arxiv_2504_17327/Dijkstra.lean` | Algorithm 1 (`dijkstraRun`), correctness, Corollary `cor:runtime`, forward edges |
| `Papers/arxiv_2504_17327/Intervals.lean` | `points_define_linearizations`, Finding 1 counterexample + `intervals_to_linearizations_repaired` |
| `Papers/arxiv_2504_17327/IntervalBounds.lean` | `long_path_lower_bound` (`lemm:long_path_lower_bound`) and `intervals_to_linearizations_better` |
| `Papers/arxiv_2504_17327/BottleneckChains.lean` | Bottleneck chains, prefix-sum distances, and exponential search along bottleneck chains |
| `Papers/arxiv_2504_17327/CompressedAccounting.lean` | Disjoint exponential-search segment and popped-interval logarithmic accounting |
| `Papers/arxiv_2504_17327/CompressedSteps.lean` | Repaired Algorithm 2 state invariants and single-edge relaxation |
| `Papers/arxiv_2504_17327/CompressedAdvance.lean` | Bottleneck-chain jump, suffix exponential search, and single-step invariant preservation |
| `Papers/arxiv_2504_17327/CompressedDijkstra.lean` | `compressedDijkstra`, correctness, and Theorem `theo:dijkstra_compressed_comparisons` |
| `Papers/arxiv_2504_17327/DecisionTrees.lean` | Binary/3-way affine linear decision trees, info-theoretic lower bounds, shortcut weights |
| `Papers/arxiv_2504_17327/LowerBounds.lean` | Adversary linear decision tree walks and repaired Theorem `theo:dijkstra_comparison_lower_bound` |
| `Papers/arxiv_2504_17327/MaxQueryAndCounterexamples.lean` | Subset-maximum query game exact bounds and counterexamples for Findings 2, 3, and 4 |
| `Papers/arxiv_2504_17327/UniversalOptimality.lean` | Universal cost in `ℕ∞`, Main & Final universal optimality theorems, joint non-vacuity witness |
