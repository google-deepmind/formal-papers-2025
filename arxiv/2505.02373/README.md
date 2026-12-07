# Guarding Terrains with Guards on a Line (`arXiv:2505.02373`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of **Byeonguk Kang, Hwi Kim, and Hee-Kap Ahn**,
*"Guarding Terrains with Guards on a Line"* (`arXiv:2505.02373`). Every compiled definition,
lemma (Lemmas 1–21), and theorem (Theorems 1–5) from `main.tex`
is formalized in `namespace Papers.arxiv_2505_02373` with both exact geometric correctness proofs
and verified running-time bounds in `Cslib.Algorithms.Lean.TimeM`.

## Source & Attribution

- **Title**: *Guarding Terrains with Guards on a Line*
- **Author(s)**: Byeonguk Kang, Hwi Kim, Hee-Kap Ahn
- **Copyright**: Copyright © 2025 Byeonguk Kang, Hwi Kim, Hee-Kap Ahn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.02373 (`arXiv:2505.02373v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Summary of Formalized Results

Every numbered lemma and theorem in `main.tex` maps 1:1 to a
compiled Lean declaration below:

| Paper item | Source location | Lean declaration (`Papers.arxiv_2505_02373.*`) | Module |
| --- | --- | --- | --- |
| Lemma 1 (`lem:guard.monotone`) | `main.tex:128-131` | `Terrain.visible_of_add_y_pos` | `Defs.lean` |
| Lemma 2 (`lem:ATC.guard_location_Necessary_Condition`) | `main.tex:396-402` | `Terrain.two_guards_cover_necessary` | `Visibility.lean` |
| Lemma 3 (`lem:ATC.g_1_location`) | `main.tex:422-425` | `Terrain.visSet_subset_visSet_fFunc`, `Terrain.visSet_subset_visSet_gFunc` | `Visibility.lean` |
| Lemma 4 (`lem:ATC.visibility_of_left_guards`) | `main.tex:430-437` | `Terrain.not_visible_of_lt_x`, `Terrain.not_visible_of_gt_x` | `Visibility.lean` |
| Lemma 5 (`lem:ATC.f(h)_left_visible`) | `main.tex:439-442` | `Terrain.visible_of_le_fFunc`, `Terrain.visible_of_gFunc_le` | `Visibility.lean` |
| Lemma 6 (`lem:ATC.vertex_visibility_SPT`) | `main.tex:489-494` | `Terrain.fPoint_vert_eq_rayHitX_sptRight`, `Terrain.gPoint_vert_eq_rayHitX_sptLeft` | `Visibility.lean` |
| Lemma 7 (`lem:ATC.edge_strong_visibility_case`) | `main.tex:517-521` | `Terrain.fEdge_eq_case`, `Terrain.gEdge_eq_case` | `Visibility.lean` |
| Lemma 8 (`lem:ATC.f(h)_properties_time_complexity`) | `main.tex:548-565` | `Terrain.fFunc_mono`, `Terrain.gFunc_anti`, `Terrain.computeFFuncM_correct`, `Terrain.computeFFuncM_time`, `Terrain.computeGFuncM_correct`, `Terrain.computeGFuncM_time` | `EnvelopeFG.lean` |
| Lemma 9 (`lem:ATC.comparison_time`) | `main.tex:583-588` | `Terrain.minGuardsAtAltitudeM_spec`, `Terrain.minGuardsAtAltitudeM_time`, `Terrain.checkATCFeasibleM_spec`, `Terrain.checkATCFeasibleM_time` | `ATCFixedAltitude.lean` |
| Lemma 10 (`lem:ATC.first_binary_search`) | `main.tex:600-611` | `Terrain.computeFirstIntervalM_spec`, `Terrain.computeFirstIntervalM_time` | `ATCTwoPeaks.lean` |
| Lemma 11 (`lem:ATC.second_binary_search`) | `main.tex:646-685` | `Terrain.computeSecondIntervalM_spec`, `Terrain.computeSecondIntervalM_time` | `ATCTwoIntervals.lean` |
| **Theorem 1** (`thm:ATC_two`) | `main.tex:697-715` | `Terrain.solveATCTwoM_spec`, `Terrain.solveATCTwoM_time` | `ATCTwoGuards.lean` |
| Lemma 12 (`lem:ATC_even.guard_location_Necessary_Condition`) | `main.tex:741-750` | `Terrain.guard_location_necessary_recursive` | `ATCMultiSubseg.lean` |
| Lemma 13 (`lem:ATC_even.g_i_location`) | `main.tex:770-774` | `Terrain.guard_location_greedy_recursive` | `ATCMultiDefs.lean` |
| Lemma 14 (`lem:ATC_even.rational_function_degree`) | `main.tex:818-857` | `Terrain.rational_function_degree` | `ATCMultiDefs.lean` |
| Lemma 15 (`lem:ATC_even.first_interval`) | `main.tex:870-882` | `Terrain.computeI1M_spec`, `Terrain.computeI1M_time` | `ATCMultiRefine.lean` |
| Lemma 16 (`lem:ATC_even.compute_strong_visibility_each_edge`) | `main.tex:886-917` | `Terrain.computeNextIntervalM_spec`, `Terrain.computeNextIntervalM_time` | `ATCMultiGuards.lean` |
| **Theorem 2** (`thm:ATC_even`) | `main.tex:936-939` | `Terrain.solveATCEvenM_spec`, `Terrain.solveATCEvenM_time` | `ATCMultiGuards.lean` |
| **Theorem 3** (`thm:ATC_odd`) | `main.tex:952-959` | `Terrain.solveATCOddM_spec`, `Terrain.solveATCOddM_time` | `ATCMultiGuards.lean` |
| Lemma 17 (`lem:BATC.lowest_guard_location_main`) | `main.tex:976-988` | `Terrain.single_guard_on_terrain_x_range`, `Terrain.subchain_guard_on_x_range` | `BATCBasic.lean` |
| Lemma 18 (`lem:BATC.edge_fully_covered_main`) | `main.tex:1000-1017` | `Terrain.exists_vertex_partition_of_batcPartition`, `Terrain.exists_optimal_vertex_partition_guards`, `Terrain.exists_optimal_vertex_partition_altitude` | `BATCBasic.lean` |
| Lemma 19 (`lem:BATC.lowest_verex_all_indices_main`) | `main.tex:1044-1068` | `Terrain.computeLowestVerticesM_spec`, `Terrain.computeLowestVerticesM_time` | `BATCGuards.lean` |
| **Theorem 4** (`thm:BATC_(1)_main`) | `main.tex:1085-1087` | `Terrain.solveBATCGuardsM_spec`, `Terrain.solveBATCGuardsM_time` | `BATCGuards.lean` |
| Lemma 20 (`lem:BATC.lowest_verex_properties`) | `main.tex:1177-1184` | `Terrain.lowestVertex_eq_posFull_inter_negPrefix`, `Terrain.exists_mem_subchainRegion_iff_posFull_negPrefix` | `BATCAltitudeEnv.lean` |
| Lemma 21 (`lem:BATC.computing_indices_recursively`) | `main.tex:1188-1214` | `Terrain.computeBATCNextIntervalsM_spec`, `Terrain.computeBATCNextIntervalsM_time` | `BATCAltitude.lean` |
| **Theorem 5** (`thm:BATC_(2)_3_main`) | `main.tex:1227-1230` | `Terrain.solveBATCAltitudeM_spec`, `Terrain.solveBATCAltitudeM_time` | `BATCAltitude.lean` |

## Formalization Notes

Three minor statement clarifications in `arXiv:2505.02373` were identified during formalization,
each accompanied by a compiling Lean counterexample theorem to the literal wording together with
the exact repaired theorem used throughout the downstream proofs:

1. **Lemma 6 (`lem:ATC.vertex_visibility_SPT`, `main.tex:489-494`, `arXiv:2505.02373`)**: The
   literal statement equates $f(v, h)$ with the intersection of $L(h)$ and the line through the
   first edge $v\pi_n(v)$ along the shortest path from $v$ to $v_n$ without restricting to edges
   of strictly positive slope. In `Visibility.lean`, `Terrain.lemma6_literal_counterexample`
   exhibits the 4-vertex terrain $\langle (0, 0), (1, 2), (2, 0), (3, 1) \rangle$ at altitude
   $h = 3 \ge y(T) = 2$, where $v_1 = (1, 2)$ has parent $\pi_n(v_1) = (3, 1)$ with negative
   slope $-1/2$ so $f(v_1, 3) = +\infty \ne \overline{v_1 \pi_n(v_1)} \cap L(3)$. The exact
   two-case characterization (positive vs. non-positive parent slope, matching Lemmas 7 and 8) is
   proved in `Terrain.fPoint_vert_eq_rayHitX_sptRight`,
   `Terrain.fPoint_vert_eq_top_of_sptRight_le`, `Terrain.gPoint_vert_eq_rayHitX_sptLeft`, and
   `Terrain.gPoint_vert_eq_bot_of_sptLeft_le`.
2. **Lemma 18 (`lem:BATC.edge_fully_covered_main`, `main.tex:1000-1017`, `arXiv:2505.02373`)**:
   The prose asserts that *every* optimal partition of $T$ into $k$ subchains has every edge fully
   covered by a single guard. In `BATCBasic.lean`, `Terrain.lemma18_literal_counterexample`
   exhibits the 4-vertex trapezoid $\langle (0, 0), (1, 1), (2, 1), (3, 0) \rangle$ with split
   point $x = 3/2$ in the strict interior of the flat edge $(1, 1)\text{--}(2, 1)$ and guards
   $(1, 1), (2, 1)$ on $L(1)$, which is optimal for both BATC case (1) ($h = 1, k = 2$) and BATC
   case (2) ($k = 2, h = 1$) yet is not a vertex partition. The existential form needed by
   Theorems 4 and 5—that there always *exists* an optimal vertex (edge) partition—is proved in
   `Terrain.exists_vertex_partition_of_batcPartition`,
   `Terrain.exists_optimal_vertex_partition_guards`, and
   `Terrain.exists_optimal_vertex_partition_altitude`.
3. **Lemma 20 (`lem:BATC.lowest_verex_properties`, `main.tex:1177-1184`, `arXiv:2505.02373`)**:
   The statement equates $w(i, j)$ with the lowest vertex of $\mathcal{E}^+(i, n) \cap
   \mathcal{E}^-(i, j)$ without explicitly repeating the standing altitude constraint $y \ge y(T)$.
   In `BATCAltitudeEnv.lean`, `lemma20_unbounded_counterexample` exhibits the 4-vertex terrain
   $\langle (0, 4), (1, 0), (2, 3), (3, 4) \rangle$ with $i = 0, j = 2$, where the unconstrained
   region $\mathcal{E}(0, 2)$ contains $(1, 0)$ at height $0$, whereas every point in
   $\mathcal{E}^+(0, 3) \cap \mathcal{E}^-(0, 2)$ satisfies $y \ge 8/5 > 0$. Restricting to the
   standing region $\{y \ge y(T)\}$ gives the exact identity
   `Terrain.lowestVertex_eq_posFull_inter_negPrefix` and the exact feasibility equivalence
   `Terrain.exists_mem_subchainRegion_iff_posFull_negPrefix` used in Lemma 21 and Theorem 5.

## Module Architecture

- **Core geometry & ATC foundations**: `Defs.lean`, `Visibility.lean`, `SPT.lean`,
  `PiecewiseLinear.lean`, `EnvelopeFG.lean`, `AmortizedDeque.lean`, `HullDeque.lean`,
  `ATCFixedGeom.lean`, `ATCFixedAltitude.lean`, `ATCOptBasic.lean`.
- **Two-guard ATC (Theorem 1)**: `ATCTwoPeaks.lean`, `ATCTwoIntervals.lean`, `ATCTwoAlgebra.lean`,
  `ATCTwoGuards.lean`.
- **Multi-guard ATC (Theorems 2–3)**: `DavenportSchinzel.lean`, `RatEnvelope.lean`,
  `MinMaxSearch.lean`, `ATCMultiSubseg.lean`, `ATCMultiDefs.lean`, `ATCMultiMono.lean`,
  `ATCMultiRefine.lean`, `ATCMultiRayHits.lean`, `ATCMultiBlockers.lean`,
  `ATCMultiPhase1Helpers.lean`, `ATCMultiPhase1Bridges.lean`, `ATCMultiPhase1Steps.lean`,
  `ATCMultiPhase1.lean`, `ATCMultiGuards.lean`.
- **Bijective ATC (Theorems 4–5)**: `BATCBasic.lean`, `BATCPosChain.lean`, `BATCGuards.lean`,
  `BATCAltitudeEnv.lean`, `BATCAltitudeSlice.lean`, `BATCAltitude.lean`.
- **Non-degenerate witnesses & root re-export**: `Witnesses.lean`, `Papers/arxiv_2505_02373.lean`.
