# Spanning path-cycle systems with given end-vertices in regular graphs (full version)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Spanning path-cycle systems with given end-vertices in regular graphs (full version)*
- **Author(s)**: Yoshimi Egawa, Mikio Kano, Kenta Ozeki
- **Copyright**: Copyright © 2025 Yoshimi Egawa, Mikio Kano, Kenta Ozeki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.11302 (`arXiv:2508.11302v1`, submitted 2025-08-15); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Carriers

Every finite simple graph in the paper is formalized on Mathlib's `SimpleGraph V` with `[Finite V]` (and `[G.LocallyFinite]` where degree regularity is used, plus explicit `Fin n` constructions for infinite sharpness families).

## Module Map

- [Papers/arxiv_2508_11302.lean](Papers/arxiv_2508_11302/) — Root module re-exporting all eight submodules.
- [Defs.lean](Papers/arxiv_2508_11302/Defs.lean) — $K_{1,m}$-freeness (`starBipartite`, `IsStarFree`), `HasPathSystem`, `HasSpanningPathCycleSystem`, `pathCycleDegree`, parity-factor and degree-subgraph bridges, and the distance-$\ge 3$ bound on $|N_G(v) \cap W|$.
- [FFactor.lean](Papers/arxiv_2508_11302/FFactor.lean) — $f$-factors (`SimpleGraph.IsGFFactor`, `SimpleGraph.HasGFFactor`), Tutte's deficiency `tutteDeficiency`, modulo-$2$ congruence `tutteDeficiency_modEq_two`, and Tutte's $f$-factor theorem (`hasFFactor_iff_forall_disjoint_tutteDeficiency_nonneg`) proved from `SimpleGraph.tutte` via the Tutte gadget graph.
- [PathSystems.lean](Papers/arxiv_2508_11302/PathSystems.lean) — Section 1 path-system theorems: Lu–Kano's component-cut characterization (`forall_hasPathSystem_iff_forall_componentsCard_le`), Kaiser's theorem (`hasPathSystem_of_isEdgeConnected_of_isRegularOfDegree`), and Furuya–Kano's claw-free path-system theorem (`hasPathSystem_of_connected_of_isClawFree`).
- [MainTheorem.lean](Papers/arxiv_2508_11302/MainTheorem.lean) — Section 2 discharging proof of the main $r \ge 4$ theorems (`hasSpanningPathCycleSystem_of_ncard_neighborSet_inter_le_one` and `hasSpanningPathCycleSystem_of_pairwise_edist_ge_three`), together with non-vacuity and strict-extension witnesses on $C_{12}^{(1,2)}$ and $K_4 \square K_2$.
- [CubicCase.lean](Papers/arxiv_2508_11302/CubicCase.lean) — Furuya–Kano's $3$-regular claw-free theorem (`hasSpanningPathCycleSystem_of_isClawFree_three_regular`, `hasSpanningPathCycleSystem_of_isStarFree_three_regular`) and the $12$-vertex truncated tetrahedron witness (`exists_witness_theorem_four`).
- [SharpnessHelpers.lean](Papers/arxiv_2508_11302/SharpnessHelpers.lean) — Section 3 cut-counting toolkit, even-degree edge-connectivity promotion (`isEdgeConnected_of_even_of_pred`), and reusable clique-ring block and star-of-blocks constructions.
- [SharpnessEdgeConn.lean](Papers/arxiv_2508_11302/SharpnessEdgeConn.lean) — Section 3 Proposition 8 (`infinite_odd_counterexamples_edgeConnectivity`, `infinite_even_counterexamples_edgeConnectivity`, `infinite_counterexamples_not_starFree`, `sharpness_proposition_eight`).
- [SharpnessNeighborhood.lean](Papers/arxiv_2508_11302/SharpnessNeighborhood.lean) — Section 3 Proposition 9 (`infinite_counterexamples_neighborSet_inter_le_two`) across all $r \ge 4$ ($r = 4$, $r = 5$, and $r \ge 6$).

## Source Correspondence

| Paper item (`arXiv:2508.11302v1`) | Lean declaration(s) |
| :--- | :--- |
| Section 1 definitions ($K_{1,m}$-free, path system, spanning path-cycle system, distance $\ge 3$ implication) | `IsStarFree`, `isStarFree_three_iff_isClawFree`, `HasPathSystem`, `HasSpanningPathCycleSystem`, `ncard_neighborSet_inter_le_one_of_pairwise_edist_ge_three` |
| Section 1, Kaiser (2008) | `hasPathSystem_of_isEdgeConnected_of_isRegularOfDegree` |
| Section 1, Furuya–Kano (2023) path systems | `hasPathSystem_of_connected_of_isClawFree`, `hasPathSystem_of_connected_of_isStarFree_three` |
| Section 1, Lu–Kano (2020) | `forall_hasPathSystem_iff_forall_componentsCard_le`, `forall_hasPathSystem_iff_forall_set_componentsCard_le` |
| Section 1, Furuya–Kano (2023) cubic spanning path-cycle systems | `hasSpanningPathCycleSystem_of_isClawFree_three_regular`, `hasSpanningPathCycleSystem_of_isStarFree_three_regular`, `exists_witness_theorem_four` |
| Section 1 & 2, $r \ge 4$ distance-$\ge 3$ theorem | `hasSpanningPathCycleSystem_of_pairwise_edist_ge_three`, `exists_witness_theorem_five` |
| Section 1 & 2, $r \ge 4$ neighborhood-intersection theorem & discharging proof (Claims 1–5) | `hasSpanningPathCycleSystem_of_ncard_neighborSet_inter_le_one`, `exists_witness_theorem_six_not_five` |
| Section 2, Tutte's $f$-factor theorem & parity congruence | `hasFFactor_iff_forall_disjoint_tutteDeficiency_nonneg`, `tutteDeficiency_modEq_two` |
| Section 3, even-$r$ $(r-1)$-edge-connectivity remark | `isEdgeConnected_of_even_of_pred` |
| Section 3, Proposition 8 | `infinite_odd_counterexamples_edgeConnectivity`, `infinite_even_counterexamples_edgeConnectivity`, `infinite_counterexamples_not_starFree`, `sharpness_proposition_eight` |
| Section 3, Proposition 9 | `infinite_counterexamples_neighborSet_inter_le_two` |

## Upstream Dependencies

- `Mathlib.Combinatorics.SimpleGraph.{Tutte, Connectivity.EdgeConnectivity, Finite, Metric, DegreeSum}`
- `PaperLib.Combinatorics.GraphFactor.{ParityFactor, AmahashiBlowup}`
- `PaperLib.Combinatorics.SimpleGraph.OddIndependence`
- `PaperLib.Combinatorics.EdgeConnectivity.SpanningTreePacking`

## Formalization Notes

None.
