# An FPT Constant-Factor Approximation Algorithm for Correlation Clustering (`arXiv:2503.00281`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Jianqi Zhou, Zhongyi Zhang, and Jiong Guo, *An FPT Constant-Factor Approximation Algorithm for Correlation Clustering* (`arXiv:2503.00281`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with explicit fixed-parameter tractable running-time bounds in `Cslib.Algorithms.Lean.TimeM`.

## Source & Attribution

- **Title**: *An FPT Constant-Factor Approximation Algorithm for Correlation Clustering*
- **Author(s)**: Jianqi Zhou, Zhongyi Zhang, Jiong Guo
- **Copyright**: Copyright © 2025 Jianqi Zhou, Zhongyi Zhang, Jiong Guo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.00281 (`arXiv:2503.00281v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

All declarations live in `namespace Papers.arxiv_2503_00281` and are exported by `Papers/arxiv_2503_00281.lean`.

| Paper Result | Source Location | Lean Declaration(s) |
| :--- | :--- | :--- |
| Parameter equivalence ($k$ = vertex deletion distance to complete graph = vertex cover number of $G^0$) | `main.tex:105-106`, `140-142` | `Papers.arxiv_2503_00281.isComplete_induceFinset_sdiff_iff_isVertexCover`, `Papers.arxiv_2503_00281.vertexCoverNum_eq_min_deletion_to_complete` |
| Lemma 1 (`lem:3-mistake`) | `main.tex:233-236` | `Papers.arxiv_2503_00281.card_negEdgesWithin_good_le_two_mul_opt`, `Papers.arxiv_2503_00281.card_negEdgesWithin_cluster_le_three_mul_opt` |
| Lemma 2 (`lem:optprime`) | `main.tex:239-241` | `Papers.arxiv_2503_00281.exists_deltaClean_clustering`, `Papers.arxiv_2503_00281.exists_deltaClean_clustering_sharp` |
| Lemma 3 (`lem:largecase`, repaired + literal counterexample) | `main.tex:312-317` | `Papers.arxiv_2503_00281.card_badCluster_gt_of_posNeighbors_gt`, `Papers.arxiv_2503_00281.lemma3_literal_counterexample` |
| Lemma 4 (`lem:existx`) | `main.tex:322-324` | `Papers.arxiv_2503_00281.cleanCluster_spec_of_large_badCluster` |
| Lemma 5 (`lem:3case`) | `main.tex:330-336` | `Papers.arxiv_2503_00281.cleanCluster_three_cases` |
| Algorithm `bad_cluster` Step 1 reduction | `main.tex:269-273` | `Papers.arxiv_2503_00281.reduceGraph_isReducedGraph`, `Papers.arxiv_2503_00281.mistakes_reduceGraph_shift`, `Papers.arxiv_2503_00281.optMistakesRespecting_reduceGraph_shift` |
| Algorithm `good_replace_bad` (repaired + literal counterexample) | `main.tex:383-403` | `Papers.arxiv_2503_00281.goodReplaceBadTime_approx`, `Papers.arxiv_2503_00281.goodReplaceBad_literal_counterexample` |
| Algorithm `more_negative_edges` | `main.tex:349-371` | `Papers.arxiv_2503_00281.moreNegativeEdgesTime_isRespecting`, `Papers.arxiv_2503_00281.moreNegativeEdgesTime_time_le`, `Papers.arxiv_2503_00281.moreNegativeEdgesTime_approx` |
| Algorithm `bad_cluster` (incl. `bounded_positive_neighbors` & `find_neighbors`) | `main.tex:263-290`, `415-454` | `Papers.arxiv_2503_00281.badClusterTime_isRespecting`, `Papers.arxiv_2503_00281.badClusterTime_time_le`, `Papers.arxiv_2503_00281.badClusterTime_approx` |
| FPT Vertex Cover, Partition Enumeration, and 2-Approx Multiway Cut | `main.tex:181-203` | `Papers.arxiv_2503_00281.minVertexCoverTime_isVertexCover`, `Papers.arxiv_2503_00281.minVertexCoverTime_card`, `Papers.arxiv_2503_00281.minVertexCoverTime_time_le`, `Papers.arxiv_2503_00281.exists_mem_allPartitions_matching`, `Papers.arxiv_2503_00281.isolatingCutMultiwayTime_posMistakes_le`, `Papers.arxiv_2503_00281.isolatingCutMultiwayTime_time_le` |
| Main Theorem (`Algorithm CC`: $(18/\delta^2 + 7.3)$-approx in $2^{O(k^3)}\cdot\mathrm{poly}(n)$ time) | `main.tex:458-460` | `Papers.arxiv_2503_00281.algorithmCC_approx_and_time`, `Papers.arxiv_2503_00281.algorithmCC_mistakes_le`, `Papers.arxiv_2503_00281.algorithmCC_time_le`, `Papers.arxiv_2503_00281.algorithmCC_nonvacuous_witness` |

## Formalization Notes

Every claim in `arXiv:2503.00281` is formalized and proved unconditionally under standard Lean axioms. During formalization we identified and resolved two localized technical discrepancies in the preprint statements/pseudocode (each accompanied by a compiled counterexample and a sharp repair preserving the main theorem), together with a few minor notation/algorithmic notes:

1. **Lemma 3 (`lem:largecase`, `main.tex:315-317`, `arXiv:2503.00281`) — missing `C_B' ≠ B` / `δ`-cleanliness hypothesis.**
   The prose at `main.tex:312` explicitly assumes "$C_B'$ is $\delta$-clean and $C_B' \supset B$", whereas the formal lemma statement at `main.tex:315-317` omits this condition. When $C_B' = B$ (which Lemma 2 allows as the non-clean bad-only cluster case), $|N^+(B)| > 2|B|^2 + \frac{2}{\delta}|B|$ can hold while $|C_B'| = |B| \le \frac{2}{\delta}|B|$.
   - **Witness:** `Papers.arxiv_2503_00281.lemma3_literal_counterexample` constructs an explicit reduced good-complete graph `lemma3CounterexampleGraph` on `Fin 134` with $|B| = 1$, $\delta = 1/65$, $|N^+(B)| = 133 > 2|B|^2 + 130|B| = 132$, and optimal $B$-respecting clustering $\mathrm{OPT}'$ having $C_B' = B$ ($|C_B'| = 1 \le 130$), refuting the literal statement without the $\delta$-cleanliness / $C_B' \supset B$ condition.
   - **Repair:** `Papers.arxiv_2503_00281.card_badCluster_gt_of_posNeighbors_gt` establishes the bound under `H.IsDeltaClean δ B C_B'` (which automatically holds whenever $C_B'$ contains a good vertex), and `badClusterTime` (`BadCluster.lean`) preserves the exact overall guarantee by taking the minimum against the fallback clustering $\mathcal{C}_2'$, which directly covers the $N^+(B) \cap C_B' = \emptyset$ (including $C_B' = B$) case.

2. **Algorithm `good_replace_bad`, Step 1(a) (`main.tex:395-396`, `arXiv:2503.00281`) — edge-flip count.**
   The pseudocode at `main.tex:395-396` flips $\lfloor l_6 / 2 \rfloor$ negative edges (when $l_3 > l_5$) and $\lfloor l_5 / 2 \rfloor$ positive edges (when $l_4 > l_6$) between $v$ and $B^+$. This flip count can overshoot the deficit $(l_3 - l_5)/2$ (resp. $(l_4 - l_6)/2$), distorting the mistake costs in the auxiliary graph $\hat{\mathbb{H}}$ so that an optimal clustering of $\hat{\mathbb{H}}$ can exceed the true optimum in $\mathbb{H}$ by an unbounded factor.
   - **Witness:** `Papers.arxiv_2503_00281.goodReplaceBad_literal_counterexample` exhibits a parametric family (`grbCounterexampleGraph m`) for every $m \ge 2$ with $|B| = 2m + 1$, $|B^+| = 2m + 1$, $l_3 = 2$, $l_5 = 1$, $l_6 = 2m$, where under the literal $\lfloor l_6 / 2 \rfloor = m$ flip rule `indiscreteClustering` is optimal in the literal auxiliary graph $\hat{\mathbb{H}}$ (incurring $m$ mistakes vs. $m + 1$ for separating `{v}`) yet incurs $2m$ mistakes in $\mathbb{H}$, while `H.optMistakesRespecting (B ∪ B^+) ≤ 3` (an unbounded ratio $2m/3$).
   - **Repair:** Flipping $\lfloor (l_3 - l_5) / 2 \rfloor$ negative edges when $l_3 > l_5$ (and $\lfloor (l_4 - l_6) / 2 \rfloor$ positive edges when $l_4 > l_6$) satisfies both directions of the key comparison lemma (`mistakes_hat_compare`) with tight factor 2 and yields the verified approximation theorem `Papers.arxiv_2503_00281.goodReplaceBadTime_approx`.

3. **Self-contained deterministic subroutines and minor pseudocode clarifications.**
   - **Subroutines proved unconditionally:** To avoid external approximation black boxes and keep the formalization entirely under standard Lean axioms, we implement and prove self-contained deterministic polynomial-time subroutines for complete-graph correlation clustering (`bbcClusterTime`, $17161 + 1 = 17162$-approximation in $O(n^5)$ time, replacing Cohen–Addad–Lee–Newman's $(1.994+\varepsilon)$-approximation), block-respecting complete-graph clustering (`constrainedCompleteClusterTime`, universal $2\alpha + 2$ reduction giving $34326$-approximation in $O(n^5)$ time, replacing Zuylen–Williamson), and isolating-cut 2-approximation multiway cut (`isolatingCutMultiwayTime` on `Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense`, replacing Sharma–Vondrák's $1.2965$-approximation). Combined with our sharpened Lemma 2 factor $4(1+\delta)/\delta^2 + 1 = 17161$ (at $\delta = 1/65$), the overall approximation ratio proved by `algorithmCC_mistakes_le` is $68655 < 76057.3 = 18/\delta^2 + 7.3$, so `algorithmCC_approx_and_time` directly recovers the paper's stated $(18/\delta^2 + 7.3)$-approximation factor.
   - **Minor pseudocode typos resolved:** `algorithmCC` handles the $k = 0$ ($V_b = \emptyset$) base case directly via `bbcClusterTime`; Step 2(d) of `Algorithm CC` operates on induced subgraphs of $G$ (retaining negative edges inside each part); Step 3(a) of `more_negative_edges` (`main.tex:364-365`) passes the enumerated subset $B^-$ (not an unbound $B^+$) to `good_replace_bad` (and `main.tex:346` has "former" and "latter" transposed).

## Upstream Reuse

- `Cslib.Algorithms.Lean.TimeM` (cost-instrumented monad for explicit running-time bounds)
- `CslibFrontier.Algorithms.Lean.MaxFlow.Basic` and `CslibFrontier.Algorithms.Lean.MaxFlow.EdmondsKarp` (`Network`, `edmondsKarpDense`, `edmondsKarpDense_correct`, `Network.card_symArcs_le_card_sq`)
- `Mathlib.Combinatorics.SimpleGraph.VertexCover` (`SimpleGraph.IsVertexCover`, `SimpleGraph.vertexCoverNum`, `SimpleGraph.vertexCoverNum_exists`, `SimpleGraph.vertexCoverNum_ne_top_of_finite`)
- `Mathlib.Order.Partition.Finpartition` (`Finpartition`, used to model clusterings)

## Module Layout

- `Papers/arxiv_2503_00281/Defs.lean`: signed graphs, clusterings, mistakes, $\delta$-goodness, $\delta$-cleanliness, and reduced/good-complete graphs.
- `Papers/arxiv_2503_00281/ClusteringOps.lean`: restriction, merging, and combination operations on clusterings with exact mistake identities.
- `Papers/arxiv_2503_00281/Lemma1And3.lean`: Lemma 1, repaired Lemma 3, and `lemma3_literal_counterexample`.
- `Papers/arxiv_2503_00281/Lemma2.lean`: sharpened and literal Lemma 2 (`lem:optprime`).
- `Papers/arxiv_2503_00281/CleanClusterAlg.lean`: Algorithm `clean_cluster`, Lemma 4 (`lem:existx`), Lemma 5 (`lem:3case`), and $B = \emptyset$ specializations.
- `Papers/arxiv_2503_00281/CompleteGraphCC.lean`: deterministic complete-graph correlation clustering (`bbcClusterTime`).
- `Papers/arxiv_2503_00281/RespectBlock.lean`: block-respecting rounding and constrained complete-graph clustering (`constrainedCompleteClusterTime`).
- `Papers/arxiv_2503_00281/ReduceGraph.lean`: Step 1 reduction of `bad_cluster` (`reduceGraph`).
- `Papers/arxiv_2503_00281/GoodReplaceBad.lean` & `GoodReplaceBadApprox.lean`: repaired `good_replace_bad`, `goodReplaceBadTime_approx`, and `goodReplaceBad_literal_counterexample`.
- `Papers/arxiv_2503_00281/MoreNegEdges.lean`: `more_negative_edges` and subset/best-clustering combinators.
- `Papers/arxiv_2503_00281/BadCluster.lean`: `find_neighbors`, `bounded_positive_neighbors`, and `bad_cluster`.
- `Papers/arxiv_2503_00281/MultiwayAndVC.lean`: exact FPT minimum vertex cover, set-partition enumeration, and Edmonds–Karp isolating-cut 2-approximation multiway cut.
- `Papers/arxiv_2503_00281/AlgorithmCC.lean`: top-level `Algorithm CC`, Main Theorem (`algorithmCC_approx_and_time`), and `algorithmCC_nonvacuous_witness`.
- `Papers/arxiv_2503_00281.lean`: public export umbrella.
