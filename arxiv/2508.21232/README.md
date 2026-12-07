# A Note on Distance-Fall Colorings

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of **Wayne Goddard** and **Sonwabile Mafunda**, *A Note on Distance-Fall Colorings* (`arXiv:2508.21232v1`, submitted 28 Aug 2025, updated 1 Sep 2025; manuscript dated 26 Aug 2025).

## Formalization Notes

Recorded against *A Note on Distance-Fall Colorings* (`arXiv:2508.21232v1`, submitted 28 Aug 2025, updated 1 Sep 2025; manuscript dated 26 Aug 2025).

### 1. Domain Bounds for the Beineke–Henning Tree Independent Distance-Domination Inequality

- **Source location**: `A_Note_on_Distance-Fall_Colorings.tex`, Abstract (lines 68–70) and Section 2 (lines 191–193).
- **Source text**: The Abstract states that *"every tree of order $n$ has an independent distance-$d$-dominating set of size at most $n/(d + 1)$"*, and Section 2 deduces from Theorem 2.2 that *"the independent distance-$k$ domination number of a tree is at most $n/(k+1)$"*.
- **Note**: Without the hypotheses `1 ≤ d` and `d + 1 ≤ n` inherited from applying Theorem 2.2 with `k = d + 1` colors (`k ≥ 2` and order `≥ k`), the unqualified inequality fails in two regimes on finite trees:
  1. **Small-order regime (`1 ≤ n ≤ d`, with `d ≥ 1`)**: Any nonempty tree `T` of order `n` has `i_d(T) ≥ 1`, because the empty set does not dominate any vertex, whereas `n / (d + 1) < 1`. In particular, the single-vertex tree `pathGraph 1` satisfies `i_d(pathGraph 1) = 1`, so `(d + 1) * i_d(pathGraph 1) = d + 1 > 1 = n`.
  2. **Zero-distance regime (`d = 0`, with `n ≥ 2`)**: When `T` contains at least one edge (for example `pathGraph 2`), the only `0`-dominating vertex set is `Set.univ`, which contains adjacent vertices and is therefore not independent; thus no independent `0`-dominating set exists (`i_0^∞(pathGraph 2) = ⊤`).
- **Lean counterexamples**:
  - `Papers.arxiv_2508_21232.indepDistDomNum_pathGraph_one` and `Papers.arxiv_2508_21232.not_add_one_mul_indepDistDomNum_le_card_pathGraph_one` in `Papers/arxiv_2508_21232/TreeColoring.lean` (establishing `¬ ((d + 1) * (pathGraph 1).indepDistDomNum d ≤ Fintype.card (Fin 1))` for all `d ≥ 1`).
  - `Papers.arxiv_2508_21232.indepDistDomNumENat_pathGraph_two_zero` in `Papers/arxiv_2508_21232/TreeColoring.lean` (establishing `(pathGraph 2).indepDistDomNumENat 0 = ⊤`).
- **Amended formalization**: `Papers.arxiv_2508_21232.add_one_mul_indepDistDomNum_le_card_of_isTree`, `Papers.arxiv_2508_21232.exists_isIndepDistDominatingSet_card_mul_le_of_isTree`, and `Papers.arxiv_2508_21232.indepDistDomNum_le_card_div_add_one_of_isTree` in `Papers/arxiv_2508_21232/TreeColoring.lean` state the bound with the explicit sharp hypotheses `hd : 1 ≤ d` and `hcard : d + 1 ≤ Fintype.card V`.

## Source & Attribution

- **Title**: *A Note on Distance-Fall Colorings*
- **Author(s)**: Wayne Goddard, Sonwabile Mafunda
- **Copyright**: Copyright © 2025 Wayne Goddard, Sonwabile Mafunda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.21232v1 (`arXiv:2508.21232v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All paper-specific declarations live inside `namespace Papers.arxiv_2508_21232` and formalize all main definitions, observations, theorems, corollaries, and constructions proved in Sections 1–2 of the paper:

- Distance-`d` good vertices, fall colorings, distance-`k` fall colorings, equivalence with partitions into independent distance-`k` dominating sets, and partial distance-fall colorings (including pigeonhole bounds on `SimpleGraph.indepDistDomNum`);
- Introductory observations on diameter-`≤ 2` graphs, connected nontrivial bipartite graphs, the distance-`2` characterization of isolating sets (`G.edistToSet w S = 1`), and `C_5` obstructions (for arbitrary color types `α` as well as partitions into three independent isolating sets);
- Distance-`2` fall `3`-colorings of finite connected `3`-colorable graphs of order `≥ 3` (Theorem 2.1), odd cycles, the `n / 3` independent distance-`2` domination bound, and path–complete graph sharpness (`pathCompleteGraph m k`, including both the distance-`2` obstruction and distance-`3` witness on `pathCompleteGraph 2 4`);
- Distance-`(k - 1)` fall `k`-colorings of finite trees of order `≥ k ≥ 2` (Theorem 2.2) and the Beineke–Henning bound `i_d(T) ≤ n / (d + 1)` under the sharp domain hypotheses `1 ≤ d` and `d + 1 ≤ n` (matching Theorem 2.2 applied with `k = d + 1`; see [Formalization Notes](#formalization-notes) for the `1 ≤ n ≤ d` and `d = 0` counterexamples on `pathGraph 1` and `pathGraph 2`);
- Distance-`3` fall partial `3`-colorings of finite connected graphs of order `≥ 3` (Theorem 2.3) and the resulting independent distance-`3` domination bound `3 * G.indepDistDomNum 3 ≤ n`;
- Cartesian product permanence for `G □ H` via modular sums (including the `d = 1` Kaul–Mitillos fall-coloring theorem) and ordered-pair colorings.
- **Outside scope**: Passing remarks summarizing external literature results (`[BGindep]` on near-partitions into independent isolating sets and `[BCKZ]` on bipartite graphs) are not formalized.

## Module Guide

| Paper section / result | Lean module | Key declarations |
|:--- |:--- |:--- |
| Export umbrella | `Papers/arxiv_2508_21232.lean` | `Papers.arxiv_2508_21232` |
| Reusable distance domination & isolating sets | `PaperLib/Combinatorics/SimpleGraph/DistanceDomination.lean` | `SimpleGraph.IsDistDominatingSet`, `SimpleGraph.IsIndepDistDominatingSet`, `SimpleGraph.indepDistDomNum`, `SimpleGraph.mul_indepDistDomNum_le_card_of_partition`, `SimpleGraph.IsIsolatingSet` |
| Section 1 & Section 2 foundations | `Papers/arxiv_2508_21232/Basic.lean` | `Papers.arxiv_2508_21232.IsDistGood`, `Papers.arxiv_2508_21232.IsFallColoring`, `Papers.arxiv_2508_21232.IsDistFallColoring`, `Papers.arxiv_2508_21232.DistFallColorable`, `Papers.arxiv_2508_21232.IsPartialColoring`, `Papers.arxiv_2508_21232.IsDistFallPartialColoring`, `Papers.arxiv_2508_21232.isDistFallColoring_iff_forall_isIndepDistDominatingSet`, `Papers.arxiv_2508_21232.isFallColoring_of_connected_of_nontrivial`, `Papers.arxiv_2508_21232.isIsolatingSet_iff_isDistDominatingSet_two_and_forall_adj_edistToSet`, `Papers.arxiv_2508_21232.not_isFallColoring_cycleGraph_five` |
| Section 2: `3`-colorable graphs (Theorem 2.1) & `pathCompleteGraph` | `Papers/arxiv_2508_21232/ThreeColorable.lean` | `Papers.arxiv_2508_21232.distFallColorable_two_three_of_connected_of_colorable`, `Papers.arxiv_2508_21232.distFallColorable_two_three_cycleGraph_odd`, `Papers.arxiv_2508_21232.three_mul_indepDistDomNum_two_le_card_of_connected_of_colorable`, `Papers.arxiv_2508_21232.pathCompleteGraph`, `Papers.arxiv_2508_21232.not_distFallColorable_pathCompleteGraph`, `Papers.arxiv_2508_21232.distFallColorable_three_four_pathCompleteGraph` |
| Section 2: Trees (Theorem 2.2) & Beineke–Henning bound | `Papers/arxiv_2508_21232/TreeColoring.lean` | `Papers.arxiv_2508_21232.distFallColorable_pred_of_isTree`, `Papers.arxiv_2508_21232.add_one_mul_indepDistDomNum_le_card_of_isTree`, `Papers.arxiv_2508_21232.exists_isIndepDistDominatingSet_card_mul_le_of_isTree`, `Papers.arxiv_2508_21232.indepDistDomNum_le_card_div_add_one_of_isTree`, `Papers.arxiv_2508_21232.distFallColorable_pred_pathGraph` |
| Section 2: Partial `3`-colorings (Theorem 2.3) | `Papers/arxiv_2508_21232/PartialColoring.lean` | `Papers.arxiv_2508_21232.exists_isDistFallPartialColoring_three_of_connected`, `Papers.arxiv_2508_21232.three_mul_indepDistDomNum_three_le_card_of_connected`, `Papers.arxiv_2508_21232.indepDistDomNum_three_le_card_div_three_of_connected`, `Papers.arxiv_2508_21232.not_colorable_three_top_fin_four`, `Papers.arxiv_2508_21232.isDistFallPartialColoring_three_top_fin_four` |
| Section 2: Cartesian graph products `G □ H` | `Papers/arxiv_2508_21232/BoxProduct.lean` | `Papers.arxiv_2508_21232.boxProdAdd`, `Papers.arxiv_2508_21232.IsDistFallColoring.boxProdAdd`, `Papers.arxiv_2508_21232.IsFallColoring.boxProdAdd`, `Papers.arxiv_2508_21232.boxProdAddGroup`, `Papers.arxiv_2508_21232.boxProdPair`, `Papers.arxiv_2508_21232.boxProdMul`, `Papers.arxiv_2508_21232.IsDistFallColoring.boxProdMul`, `Papers.arxiv_2508_21232.DistFallColorable.boxProd` |

## Build and Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2508_21232
```
