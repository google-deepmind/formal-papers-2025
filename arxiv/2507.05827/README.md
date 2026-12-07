# Judicious Partitions in Edge-Weighted Graphs with Bounded Maximum Weighted Degree

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Gregory Gutin, Mads Anker Nielsen, Anders Yeo, and Yacong Zhou, *"Judicious Partitions in Edge-Weighted Graphs with Bounded Maximum Weighted Degree"* (`arXiv:2507.05827v1`).

## Source & Attribution

- **Title**: Judicious Partitions in Edge-Weighted Graphs with Bounded Maximum Weighted Degree
- **Authors**: Gregory Gutin, Mads Anker Nielsen, Anders Yeo, Yacong Zhou
- **Source**: [https://arxiv.org/abs/2507.05827](https://arxiv.org/abs/2507.05827) (`arXiv:2507.05827v1`)
- **Copyright**: Copyright © 2025 Gregory Gutin, Mads Anker Nielsen, Anders Yeo, Yacong Zhou
- **Source License**: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer**: Provided without warranties (see Section 5 of CC BY 4.0).
- **Modifications**: These Lean 4 modules and accompanying `README.md` file are an AI-generated formalization adapted from the source preprint.
- **Non-endorsement**: Neither the authors nor licensors endorse this formalization.

## Formalization Notes

None.

## Overview and Scope

All main theorems, intermediate cut lemmas, tightness constructions, sharpness propositions, analytical bound comparisons, and discussion results of `arXiv:2507.05827v1` are formalized unconditionally inside `namespace Papers.arxiv_2507_05827` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on Mathlib's finite `SimpleGraph V` with nonnegative symmetric edge-weight functions `Papers.arxiv_2507_05827.IsEdgeWeight G w` (bridged to `WeightedGraph.IsGraphWeight` and `WeightedGraph.simpleGraphWeight`):

- **Bipartitions (`k = 2`)**: Simultaneous cut-weight lower bound $w(X, Y) \ge w(G)/2 + d_w(G)/4$ and maximum part induced-weight upper bound $\max\{w(G[X]), w(G[Y])\} \le w(G)/4 + \Delta_w(G)/8$ for order $n \ge 2$, simultaneous tightness on unweighted complete graphs of odd order, and both sharpness constructions for arbitrary $c > 0$.
- **Tripartitions (`k = 3`)**: Simultaneous cut-weight lower bound $w(X_1, X_2, X_3) \ge 2w(G)/3 + d_w(G)/3$ and maximum part induced-weight upper bound $\max_i w(G[X_i]) \le w(G)/9 + \Delta_w(G)/9$ for order $n \ge 3$, together with simultaneous tightness on $K_{3q+1}$ ($q \ge 1$).
- **General $k$-partitions (`k ≥ 2`)**: Upper bound $\max_i w(G[X_i]) \le w(G)/k^2 + \frac{k-1}{2k^2}\Delta_w(G)$ for order $n \ge k \ge 2$, tightness on $K_{qk+1}$ ($q \ge 1$), and exact analytical comparisons from Section 1.1 against the Bollobás–Scott bounds for unweighted graphs and odd-maximum-degree graphs.
- **General $k$-cut lower bound and open conjecture (`k ≥ 4`)**: The general weighted $k$-cut lower bound with slack factor `Papers.arxiv_2507_05827.kCutSlackFactor k n`, vanishing iff $k \in \{2, 3\}$, full tightness and uniqueness characterization (equality holds across all $k$-partitions iff $G$ is complete with constant positive edge weights and $n \bmod k \in \{\lfloor k/2 \rfloor, \lceil k/2 \rceil\}$), the open simultaneous $k$-partition conjecture (verified unconditionally at $k = 2, 3$), and impossibility of simultaneous tightness for $k \ge 4$.

## Section-to-Module Mapping

All declarations live in `namespace Papers.arxiv_2507_05827`:

| Source section (`wjud_v10.tex`) | Lean module | Main results |
| :--- | :--- | :--- |
| Sec. 1.1 Weighted graph definitions | `Papers.arxiv_2507_05827.WeightedGraph` | `IsEdgeWeight`, `vertexWeightTo`, `weightedDegree`, `maxWeightedDegree`, `avgWeightedDegree`, `inducedWeight`, `betweenWeight`, `totalWeight` |
| Sec. 1.1 $k$-partitions, max $k$-cuts & witnesses | `Papers.arxiv_2507_05827.Partitions` | `IsKPartition`, `kCutWeight`, `IsMaxKCut`, `exists_isMaxKCut`, `exists_minimal_inducedWeight_gt_of_nonneg`, `completeGraph_fin3_simpleGraphWeight_witness`, `nonuniform_weighted_fin3_witness` |
| Complete-graph weight API | `Papers.arxiv_2507_05827.CompleteGraph` | `constCompleteWeight`, `totalWeight_top_simpleGraphWeight`, `inducedWeight_top_simpleGraphWeight` |
| Sec. 2 `lem:balancedcut`, Sec. 3 `lem:max-3-cut`, Sec. 5 `thm:kkkk` | `Papers.arxiv_2507_05827.CutAverage` | `balancedCut_bipartition`, `max_three_cut`, `kCutSlackFactor`, `kCutLowerBound`, `kCutSlackFactor_eq_zero_iff`, `kCut_lower_bound` |
| Sec. 5 `thm:kkkk` tightness & uniqueness | `Papers.arxiv_2507_05827.CutUniqueness` | `kCutWeight_balanced_top_const`, `kCutLowerBound_top_const_tight_iff`, `kCutLowerBound_complete_tight_iff`, `kCut_tight_iff_complete_const` |
| Sec. 2 `thm:maxd`, odd-$K_n$ tightness, sharpness propositions | `Papers.arxiv_2507_05827.Bipartition` | `judicious_bipartition`, `bipartition_bounds_tight_odd_complete`, `exists_forall_bipartition_cutWeight_lt`, `exists_forall_bipartition_max_inducedWeight_gt` |
| Sec. 3 Claims `cl:r`–`cl:lb3cut` | `Papers.arxiv_2507_05827.TripartitionClaims`, `TripartitionCases` | `tri_claim1`–`tri_claim5b`, `tri_claim_lb3cut` |
| Sec. 3 `thm:max32` & $K_{3q+1}$ tightness | `Papers.arxiv_2507_05827.Tripartition` | `judicious_tripartition`, `tripartition_bounds_tight_complete` |
| Sec. 4 `thm:maxk` & $K_{qk+1}$ tightness | `Papers.arxiv_2507_05827.KPartition` | `judicious_kPartition`, `kPartition_bound_tight_complete` |
| Sec. 1.1 unweighted bound comparisons | `Papers.arxiv_2507_05827.Comparisons` | `kPartition_unweighted_le_bollobasScott_iff`, `kPartition_unweighted_le_bollobasScott_of_regular`, `bipartition_cut_lt_oddMaxDegree`, `bipartition_induced_le_oddMaxDegree_iff`, `bipartition_induced_le_evenMaxDegree_plus_one_iff` |
| Sec. 5 conjecture & $k \ge 4$ non-simultaneity | `Papers.arxiv_2507_05827.Conjecture` | `JudiciousKPartitionConjectureAt`, `JudiciousKPartitionConjecture`, `judiciousKPartitionConjectureAt_two`, `judiciousKPartitionConjectureAt_three`, `kCut_unweighted_tight_iff_complete`, `not_simultaneous_tight_of_four_le`, `kPartition_fin6_k4_witness` |
| Umbrella export | `Papers.arxiv_2507_05827` | Re-exports all modules of the formalization |
