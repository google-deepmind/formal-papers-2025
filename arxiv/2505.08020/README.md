# Reconfiguration of List Colourings (`arXiv:2505.08020`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Reconfiguration of List Colourings*
- **Author(s)**: Stijn Cambie, Wouter Cames van Batenburg, Daniel W. Cranston, Jan van den Heuvel, Ross J. Kang
- **Copyright**: Copyright © 2025 Stijn Cambie, Wouter Cames van Batenburg, Daniel W. Cranston, Jan van den Heuvel, Ross J. Kang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.08020 (`arXiv:2505.08020v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of *Reconfiguration of List
Colourings* (`arXiv:2505.08020`), verified entirely under **standard Lean axioms only**
(`propext`, `Classical.choice`, `Quot.sound`), with zero megatheorems and zero open-conjecture
axioms.

All declarations live in `namespace Papers.arxiv_2505_08020` and are exported through the umbrella
module `Papers/arxiv_2505_08020.lean`. Open questions and conjectures from the paper (Conjecture 2,
Conjecture 27, and the Section 5 connectivity and correspondence-colouring open problems) are
formalized as named `Prop` definitions in
`PaperLib/Combinatorics/SimpleGraph/Kempe/ReconfigurationConjectures.lean` and linked in
`Papers/arxiv_2505_08020/SharpnessAndConjectures.lean` without axiomatizing them.

One repairable discrepancy in the Möbius–Kantor `K_4` correspondence-cover example
(`arXiv-version.tex:1593-1643`, Figure 4) is formally refuted and
repaired in `Papers/arxiv_2505_08020/MobiusKantor.lean`; see
[Formalization Notes](#formalization-notes) for details.

## Module Structure

| Module | Contents |
| --- | --- |
| `Defs.lean` | `+t`-list assignments, frozen/unfrozen vertices and colourings, `listRecoloringGraph`, `unfrozenListRecoloringGraph`, recolouring sequences, `listRestrict`/`overrideColoring` (Observation 3), greedy colouring existence, good and very good pairs (Definition 11). |
| `UnfreezePath.lean` | Path-unfreezing (Lemma 4) and unique bad neighbour recolouring (Lemma 5) with explicit step bounds and support localization. |
| `KeyLemma.lean` | `fixLeaf` (Lemma 6), moving an unfrozen vertex (Observation 10), and Key Lemma, precise version (Corollary 7) proving connectedness and `diam(C(G, L)) ≤ (3n^2 + 5n) / 2`. |
| `LinearDiameter.lean`, `LinearDiameterBound.lean` | Lemma 8 bounding the diameter linearly in terms of average degree and `n`. |
| `RegularGraphs.lean`, `RegularTwoCut.lean`, `RegularTheorem.lean` | Lemma 12, Lemma 13, Claims 1–3 of Theorem 14, and Theorem 14 (`≤ 6n^2` steps for `2`-connected `Δ`-regular graphs with `Δ ≥ 3`). |
| `CycleWinding.lean`, `Cycles.lean` | Winding-number characterization (Example 15) and Lemma 16 for cycles `C_m` (`m ≥ 3`). |
| `Paths.lean` | Lemma 17 for paths `P_m` (`m ≥ 3`). |
| `P3AndCliques.lean` | Lemma 18 for `P_3` (`≤ 12` steps) and Lemma 21 for cliques with `|⋃_x L(x)| > n` (`≤ 3n/2 + 2` steps). |
| `ClawPaw.lean` | Lemmas 19 and 20 for subdivided claws and paws (`≤ (3n^2 + 9n)/2 + 35` steps; `≤ 34` steps for `K_{1,3}` and `K_{1,3} + e`). |
| `TwoConnectedNonIdentical.lean` | Lemma 22 (`≤ 3n^2 + 2n + 30` steps when `L(v) ⊄ L(w)` and `G - v` is connected). |
| `EndblockStructure.lean`, `EndblockClaims.lean` | Endblock degree/cycle lemmas and Claims 1, 2, and 3 of Theorem 23 (`≤ 10n^2` steps). |
| `Claim4BClique.lean`, `Claim4BCycle.lean` | Claim 4 of Theorem 23 reducing clique endblocks (`|B| ≥ 3`) and `4^+`-cycle endblocks (`≤ 10n^2` steps). |
| `LeafRayBase.lean`, `LeafRayReduction.lean` | Inductive step `all_endblocks_K2_step` when every endblock is `K_2` (`≤ 10n^2` steps). |
| `FewFrozen.lean` | Lemma 24 (`|C^f| / |C| ≤ 2^{-n / Δ^4}` for `G ≠ K_n`) and asymptotic vanishing of frozen colourings when `Δ = o(n^{1/4})`. |
| `SharpnessAndConjectures.lean` | Lemma 25, `Main Results` item 3, `k`-connected vertex-deletion observation, Section 5 connectivity question, and Conjectures 2, 27, and correspondence-colouring open problems. |
| `CorrespondenceExamples.lean` | Section 5 clique examples for correspondence (DP) colouring reconfiguration. |
| `MobiusKantor.lean` | Formal analysis of the literal `K_4` covers (`arXiv-version.tex:1596-1643`, Figure 4) and verification of the repaired Möbius–Kantor cover `GP(8, 3)`. |
| `MainTheorem.lean` | Theorem 23 with explicit constant `C = 10`, Theorem 1 (Feghali–Johnson–Paulusma), `Main Results` items 1–3, and non-vacuity witness `connected_thm_nonvacuous`. |

## Source-to-Lean Result Map

| Paper Result | Lean Declaration (`Papers.arxiv_2505_08020.*`) |
| --- | --- |
| Main Results, Item 1 (Key Lemma) | `mainResult_keyLemma`, `keyLemma_exists_seq`, `keyLemma_connected`, `keyLemma_diam_le` |
| Main Results, Item 2 (Main Theorem) | `mainResult_mainTheorem`, `mainResult_mainTheorem_asymptotic`, `connected_thm_exists_seq`, `connected_thm_diam_le` |
| Main Results, Item 3 (Shattering) | `mainResult_shattering`, `exists_exponential_shattering_components` |
| Theorem 1 (Feghali–Johnson–Paulusma) | `fjp_exists_seq`, `fjp_unfrozen_preconnected`, `fjp_unfrozen_connected_of_ne_top`, `fjp_diam_le` |
| Observation 3 (subgraph restriction) | `isVertexUnfrozen_induce_of_isVertexUnfrozen`, `lift_listRecoloringSeq_of_induce` |
| Lemma 4 (path unfreezing) | `unfreeze_along_path`, `isVertexUnfrozen_of_plusTwo_recolored` |
| Lemma 5 (unique bad neighbour) | `recolouringToUniqueBadNeighbour` |
| Lemma 6 (`fixLeaf`) | `fixLeaf` |
| Corollary 7 (Key Lemma, precise version) | `keyLemma_exists_seq`, `keyLemma_connected`, `keyLemma_diam_le` |
| Lemma 8 (linear diameter bound) | `exists_seq_linear_of_three_le_minDegree`, `diam_le_add_half_avgDeg_of_three_le_minDegree`, `diam_le_linear_of_three_le_minDegree` |
| Observation 10 (move unfrozen vertex) | `exists_unfrozen_at_of_isColoringUnfrozen` |
| Lemma 12 (very good pair recolouring) | `twomatch_exists_seq`, `twomatch_equiv` |
| Lemma 13 (`3`-connected regular graphs) | `threeConnected_regular_exists_seq`, `threeConnected_regular_equiv`, `threeConnected_regular_unfrozen_preconnected` |
| Claims 1, 2, 3 of Theorem 14 | `disjoint_veryGoodPairs_exists_seq_of_ne`, `disjoint_veryGoodPairs_exists_seq`, `regular_clm2A`, `regular_clm3A` |
| Theorem 14 (`2`-connected regular graphs) | `twoConnected_regular_exists_seq`, `twoConnected_regular_unfrozen_preconnected`, `twoConnected_regular_unfrozen_connected` |
| Lemma 16 (cycles) | `cycleGraph_exists_seq` |
| Lemma 17 (paths) | `pathGraph_exists_seq` |
| Lemma 18 (`P_3`) and Lemma 21 (cliques) | `pathGraph_three_exists_seq`, `clique_exists_seq_of_union_card_gt` |
| Lemma 19 (claws) and Lemma 20 (paws) | `claw_subdiv_exists_seq`, `claw_k13_exists_seq`, `paw_subdiv_exists_seq`, `paw_k13e_exists_seq` |
| Lemma 22 (`2`-connected non-identical lists) | `twoConnected_nonId_exists_seq`, `twoConnected_nonId_equiv` |
| Claims 1, 2, 3 of Theorem 23 | `endblock_clm1B`, `endblock_clm2B`, `endblock_clm3B` |
| Claim 4 of Theorem 23 | `endblock_clique_step`, `endblock_cycle_step` |
| All-`K_2` endblock step | `all_endblocks_K2_step` |
| Theorem 23 (Main Theorem) + Remark (`C = 10`) | `connected_thm_exists_seq`, `connected_thm_equiv`, `connected_thm_dist_le`, `connected_thm_unfrozen_connected_of_ne_top`, `connected_thm_diam_le` |
| Lemma 24 (exponentially few frozen colourings) | `frozen_ratio_le_rpow`, `frozen_ratio_tendsto_zero`, `frozen_to_unfrozen_ratio_tendsto_zero` |
| Lemma 25 (basic shattering lemma) | `basic_shatter_lemma` |
| Section 5 question, Conjecture 2, Conjecture 27, correspondence open problems | `kConnected_delete_small_lists_connected_plusOne`, `listColoringRapidMixingConjecture_iff_isPlusList`, `keyLemmaLinearDiamConjecture_iff_listRecoloringGraph`, `unfrozenLinearDiamConjecture_iff_unfrozenListRecoloringGraph`, `boundedDegTwoLinearDiamConjecture_iff_unfrozenListRecoloringGraph`, `dpKeyLemma_linearDiam_of_conjecture` |
| Section 5 clique correspondence examples | Formalized in `CorrespondenceExamples.lean` |
| Möbius–Kantor `K_4` cover (Section 5, Figure 4) | `mobiusKantorPaperCover_connected`, `mobiusKantorTikzCover_connected`, `mobiusKantorRepairedCover_iso_mobiusKantor`, `mobiusKantorRepairedCover_two_components` (see [Formalization Notes](#formalization-notes)) |

## Formalization Notes

This section records verified mathematical discrepancies found in the compiled LaTeX source
`arXiv-version.tex` of Stijn Cambie, Wouter Cames van Batenburg,
Daniel W. Cranston, Jan van den Heuvel, and Ross J. Kang, *Reconfiguration of List Colourings*
(`arXiv:2505.08020`, `https://arxiv.org/abs/2505.08020`).

### 1. Möbius–Kantor `K_4` correspondence cover example (`arXiv-version.tex:1593-1643`, Figure 4)

#### Source statement
In Section 5 ("Correspondence Colouring", `arXiv-version.tex:1593-1603`) and Figure 4
(`arXiv-version.tex:1605-1643`), the paper constructs a 4-fold correspondence cover of `K_4`
intended to be isomorphic to the Möbius–Kantor graph `GP(8, 3)` and to have a
correspondence-recolouring graph consisting of two connected components of size `24` (with no
frozen colourings). Although line 1596 introduces indices `j ∈ {1, 2, 3, 4}`, line 1597 of
`arXiv-version.tex` literally uses 0-based colour indices `{0, 1, 2, 3}` when listing the five
twisted edges `(v_1,0)(v_2,1), (v_1,1)(v_2,0), (v_2,0)(v_3,2), (v_2,2)(v_3,3), (v_2,3)(v_3,0)`
(corresponding in 1-based indexing to `(v_1,1)(v_2,2), (v_1,2)(v_2,1), (v_2,1)(v_3,3),
(v_2,3)(v_3,4), (v_2,4)(v_3,1)`), while the TikZ diagram in Figure 4 (`arXiv-version.tex:1617-1630`)
draws a slightly different five-edge twist on the same two edges `v_1 v_2` and `v_2 v_3`.

#### Formal refutation of both literal covers
Under both the literal text specification (`Papers.arxiv_2505_08020.mobiusKantorPaperCover`) and
the literal TikZ diagram (`Papers.arxiv_2505_08020.mobiusKantorTikzCover`), the resulting
16-vertex cover graph is not isomorphic to the triangle-free Möbius–Kantor graph `GP(8, 3)` and
its correspondence-recolouring graph is connected rather than disconnected into two components of
size `24`. Formally proved in `Papers/arxiv_2505_08020/MobiusKantor.lean` under standard Lean
axioms only:

- `Papers.arxiv_2505_08020.mobiusKantorPaperCover_has_triangle` and
  `Papers.arxiv_2505_08020.mobiusKantorTikzCover_has_triangle`: both cover graphs contain a `K_3`
  triangle (whereas `GP(8, 3)` has girth `6`).
- `Papers.arxiv_2505_08020.mobiusKantorPaperCover_card` and
  `Papers.arxiv_2505_08020.mobiusKantorTikzCover_card`: both covers admit exactly `41` proper
  colourings (rather than `48`).
- `Papers.arxiv_2505_08020.mobiusKantorPaperCover_connected` and
  `Papers.arxiv_2505_08020.mobiusKantorTikzCover_connected`: both covers have a **connected**
  reconfiguration graph (a single component of size `41`).

#### Repaired construction
Replacing the matchings along the directed triangle `0 → 1 → 2 → 0` of `K_4` with the cyclic shift
`k ↦ k + 1 (mod 4)` while keeping the three matchings incident to vertex `3` straight produces the
cover `Papers.arxiv_2505_08020.mobiusKantorRepairedCover`, which satisfies every property claimed
by the paper:

- `Papers.arxiv_2505_08020.mobiusKantorRepairedCover_iso_mobiusKantor`: the cover graph is
  isomorphic to the Möbius–Kantor graph `GP(8, 3)`.
- `Papers.arxiv_2505_08020.mobiusKantorRepairedCover_card`: there are exactly `48` proper
  colourings.
- `Papers.arxiv_2505_08020.mobiusKantorRepairedCover_not_isIsolated`: every proper colouring is
  unfrozen (no isolated vertices in the reconfiguration graph).
- `Papers.arxiv_2505_08020.mobiusKantorRepairedCover_two_components`,
  `Papers.arxiv_2505_08020.mobiusKantorRepairedCover_unfrozen_two_components`, and
  `Papers.arxiv_2505_08020.mobiusKantorRepairedCover_component_card`: the reconfiguration graph
  (equivalently, the unfrozen reconfiguration graph) has exactly `2` connected components, each of
  cardinality `24`.
