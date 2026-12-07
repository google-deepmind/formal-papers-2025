# Total Vertex Irregularity Strength via $\{1, s\}$-Edge Labelings (`arXiv:2506.17922v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to `main.tex` of Aleams Barra, *A Unified Approach to Total Vertex Irregularity Strength* (`arXiv:2506.17922v2`).

All eight main theorems of `arXiv:2506.17922v2` — Theorem 2.1, Theorems 3.1–3.6, and Theorem 4.1 — are formalized unconditionally in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders.

1. **Small-$n$ boundary evaluations and base cases**
   - For Theorem 3.2 (paths $P_n$ with $n \ge 3$), in addition to the main theorem `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_pathGraph`, the formalization includes the boundary evaluations $\mathrm{tvs}(P_1) = 1$ (`totalVertexIrregularityStrength_pathGraph_one`) and $\mathrm{tvs}(P_2) = 2$ (`totalVertexIrregularityStrength_pathGraph_two`), together with `totalVertexIrregularityStrength_pathGraph_two_ne` showing that the $n \ge 3$ hypothesis in Theorem 3.2 is sharp.
   - For Theorem 3.1 (cycles $C_n$), Theorem 3.3 (prisms $D_n$), and Theorem 3.6 (friendship graphs $F_n$), the formalization also provides small-$n$ extensions (`totalVertexIrregularityStrength_cycleGraph_pos`, `totalVertexIrregularityStrength_prismGraph_pos`, `totalVertexIrregularityStrength_friendshipGraph_zero`, `totalVertexIrregularityStrength_friendshipGraph_one`, `totalVertexIrregularityStrength_friendshipGraph_of_one_le`).
   - For Theorem 3.4 (wheels $W_n$, $n \ge 3$), the formalization supplies explicit constructive labelings for $3 \le n \le 6$ (including $W_3 \cong K_4$, which `main.tex` cites from Bača et al.) alongside the general cycle-to-wheel construction for $n \ge 7$.
   - For Theorem 3.5 (helms $H_n$, $n \ge 3$), the formalization handles $H_3$ explicitly (`totalVertexIrregularityStrength_helmGraph_three`) and uses the four-bucket $\{1, s\}$-construction for $n \ge 4$.

2. **Supplementary results retained from an earlier preprint revision (`v1`)**
   - `Papers/arxiv_2506_17922/CompleteAndFriendship.lean` retains supplementary evaluations of $\mathrm{tvs}(K_n) = 2$ for $n \ge 3$ (plus $n = 2$ and polymorphic `⊤ : SimpleGraph V`) and $\mathrm{tvs}(K_{n,n}) = 3$ for $n \ge 3$ (plus $n = 1, 2$ and polymorphic `completeBipartiteGraph V W`), which appeared in an earlier revision (`v1`) of the preprint and do not appear in `arXiv:2506.17922v2` (`main.tex`).
   - Auxiliary lemmas (`paperCompleteLabeling`, `not_isTotalVertexIrregularLabeling_paperCompleteLabeling_even` in `CompleteAndFriendship.lean`, and `disjointUnion_cycleSix_six_counterexample`, `no_pos_prefix_cycle_sum_le_six_six` in `TwoRegular.lean`) are retained as self-contained sanity checks illustrating why the threshold $i_0 = \lceil n / 2 \rceil$ (for $K_n$) and allowing $k = 0$ with $C_{k+2}$ (as already stated in Theorem 4.1 of `arXiv:2506.17922v2`) are necessary.

## Source & Attribution

- **Title**: *A Unified Approach to Total Vertex Irregularity Strength*
- **Author(s)**: Aleams Barra
- **Copyright**: Copyright © 2025 Aleams Barra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.17922 (`arXiv:2506.17922v2`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of Aleams Barra's preprint *A Unified Approach to Total Vertex Irregularity Strength* (`arXiv:2506.17922v2`, `main.tex`).

All definitions, intermediate constructions, graph decompositions, and theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders. Every declaration in `Papers/arxiv_2506_17922/` is scoped inside `namespace Papers.arxiv_2506_17922`, and every standard graph family reuses its canonical `Mathlib` or `PaperLib` carrier (`SimpleGraph.cycleGraph`, `SimpleGraph.pathGraph`, `SimpleGraph.prismGraph`, `SimpleGraph.wheelGraph`, `SimpleGraph.friendshipGraph`, `⊤ : SimpleGraph V`, `completeBipartiteGraph`, and `SimpleGraph.disjointUnion`).

## Formalized Results

| Paper Reference | Mathematical Statement | Lean Theorem(s) |
|:--- |:--- |:--- |
| Section 1–2 (Defs) | Total labeling, vertex sum $\omega_E(v)$, weight $\mathrm{wt}(v)$, $k$-irregularity, $\mathrm{tvs}(G)$, $\{1, s\}$-edge labeling | `TotalLabeling`, `edgeVertexSum`, `vertexWeight`, `IsTotalKLabeling`, `IsTotalVertexIrregularLabeling`, `totalVertexIrregularityStrength`, `IsOneSEdgeLabeling` |
| Section 2 (Theorem 2.1) | $\mathrm{tvs}(G) \ge \lceil (\lvert V(G) \rvert + \delta(G)) / (\Delta(G) + 1) \rceil$ | `baca_lower_bound`, `baca_lower_bound_nat`, `baca_lower_bound_of_isRegularOfDegree` |
| Section 3.1 (Theorem 3.1) | $\mathrm{tvs}(C_n) = \lceil (n + 2) / 3 \rceil$ ($n \ge 3$, plus $n \ge 1$) | `totalVertexIrregularityStrength_cycleGraph`, `totalVertexIrregularityStrength_cycleGraph_nat`, `totalVertexIrregularityStrength_cycleGraph_pos` |
| Section 3.1 (Theorem 3.2) | $\mathrm{tvs}(P_n) = \lceil (n + 1) / 3 \rceil$ for $n \ge 3$ (plus boundary cases $\mathrm{tvs}(P_1) = 1$, $\mathrm{tvs}(P_2) = 2$) | `totalVertexIrregularityStrength_pathGraph`, `totalVertexIrregularityStrength_pathGraph_nat`, `totalVertexIrregularityStrength_pathGraph_one`, `totalVertexIrregularityStrength_pathGraph_two` |
| Section 3.2 (Theorem 3.3) | $\mathrm{tvs}(D_n) = \lceil n / 2 \rceil + 1$ ($n \ge 3$, plus $n \ge 1$, on `SimpleGraph.prismGraph`) | `totalVertexIrregularityStrength_prismGraph`, `totalVertexIrregularityStrength_prismGraph_nat`, `totalVertexIrregularityStrength_prismGraph_pos` |
| Section 3.2 (Theorem 3.4) | $\mathrm{tvs}(W_n) = \lceil (n + 3) / 4 \rceil$ ($n \ge 3$, on `SimpleGraph.wheelGraph`) | `totalVertexIrregularityStrength_wheelGraph`, `totalVertexIrregularityStrength_wheelGraph_nat` |
| Section 3.3 (Theorem 3.5) | $\mathrm{tvs}(H_n) = \lceil (n + 1) / 2 \rceil$ ($n \ge 3$) | `totalVertexIrregularityStrength_helmGraph`, `totalVertexIrregularityStrength_helmGraph_nat` |
| Section 3.3 (Theorem 3.6) | $\mathrm{tvs}(F_n) = \lceil (2n + 2) / 3 \rceil$ ($n \ge 2$, plus $n = 0, 1$, on `SimpleGraph.friendshipGraph`) | `totalVertexIrregularityStrength_friendshipGraph`, `totalVertexIrregularityStrength_friendshipGraph_nat`, `totalVertexIrregularityStrength_friendshipGraph_of_one_le` |
| Section 4 (Theorem 4.1) | $\mathrm{tvs}(G) = \lceil (\lvert V(G) \rvert + 2) / 3 \rceil$ for every finite simple $2$-regular graph $G$ | `exists_sorted_cycle_decomposition`, `totalVertexIrregularityStrength_of_isRegularOfDegree_two`, `totalVertexIrregularityStrength_of_isRegularOfDegree_two_nat` |
| Supplementary (not in `v2`) | $\mathrm{tvs}(K_n) = 2$ ($n \ge 3$, plus $n = 2$ and polymorphic `⊤ : SimpleGraph V`) | `totalVertexIrregularityStrength_completeGraph`, `totalVertexIrregularityStrength_completeGraph_two`, `totalVertexIrregularityStrength_top_of_three_le_card` |
| Supplementary (not in `v2`) | $\mathrm{tvs}(K_{n,n}) = 3$ ($n \ge 3$, plus $n = 1, 2$ and polymorphic `completeBipartiteGraph V W`) | `totalVertexIrregularityStrength_completeBipartiteGraph`, `totalVertexIrregularityStrength_completeBipartiteGraph_of_card_eq`, `totalVertexIrregularityStrength_completeBipartiteGraph_two` |

## Module Layout

- `Papers/arxiv_2506_17922.lean` — Top-level umbrella module re-exporting all submodules below.
- `Papers/arxiv_2506_17922/Defs.lean` — Core definitions of total labelings, vertex sums and weights, $\mathrm{tvs}(G)$, $\{1, s\}$-edge labelings, partitioned bucket-extension theorems (`exists_labeling_of_bucket_cover`, `exists_labeling_of_bucket_cover_erase_center`), general degree lower bounds (Theorem 2.1), wheel degree helpers, and the helm graph carrier $H_n$.
- `Papers/arxiv_2506_17922/CyclesAndPaths.lean` — Cyclic $\{1, s\}$-segment edge labeling and three-bucket API, exact $\mathrm{tvs}(C_n)$ (Theorem 3.1) and $\mathrm{tvs}(P_n)$ (Theorem 3.2) evaluations, and boundary cases at $n = 1, 2$.
- `Papers/arxiv_2506_17922/PrismsAndWheels.lean` — Exact $\mathrm{tvs}(D_n)$ (Theorem 3.3) on canonical `SimpleGraph.prismGraph` (`PaperLib.Combinatorics.PerfectMatchingHamiltonian.Prism`) and $\mathrm{tvs}(W_n)$ (Theorem 3.4) on canonical `SimpleGraph.wheelGraph` (including explicit labelings for $3 \le n \le 6$ and the cycle-to-wheel lift for $n \ge 7$).
- `Papers/arxiv_2506_17922/Helms.lean` — Exact $\mathrm{tvs}(H_n)$ (Theorem 3.5) for helm graphs via the explicit $H_3$ witness and unified four-bucket $\{1, s\}$-construction for $n \ge 4$.
- `Papers/arxiv_2506_17922/CompleteAndFriendship.lean` — Exact $\mathrm{tvs}(F_n)$ (Theorem 3.6), together with supplementary evaluations of $\mathrm{tvs}(K_n)$ and $\mathrm{tvs}(K_{n,n})$.
- `Papers/arxiv_2506_17922/TwoRegularCycles.lean` — Disjoint-union decomposition of finite $2$-regular graphs into sorted cycles and glued componentwise $\{1, s\}$-bucket assembly.
- `Papers/arxiv_2506_17922/TwoRegular.lean` — Constructive two-stage realization of the $(V_2, V_{s+1}, V_{2s})$ bucket cardinalities across sorted cycle lengths and the main $2$-regular theorem (Theorem 4.1).
