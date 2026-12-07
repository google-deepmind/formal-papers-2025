# Fan's Condition for Completely Independent Spanning Trees (`arXiv:2502.11522v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jie Ma and Junqing Cai, *Fan's condition for completely independent spanning trees* (`arXiv:2502.11522v1`), built on canonical `Mathlib`, `TauCeti`, and `PaperLib` graph-theory carriers and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Fan's condition for completely independent spanning trees*
- **Author(s)**: Jie Ma, Junqing Cai
- **Copyright**: Copyright © 2025 Jie Ma, Junqing Cai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.11522 (`arXiv:2502.11522v1`, `arXiv:2502.11522v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every declaration lives in `namespace Papers.arxiv_2502_11522` and is re-exported by [`Papers/arxiv_2502_11522.lean`](Papers/arxiv_2502_11522/).
- Cited background prerequisites — Fan's Hamiltonian theorem (`FanHamiltonian.lean`), Araki's equivalence and square-graph theorems (`ArakiEquivalence.lean`, `SquareGraph.lean`), and the Hong–Zhang neighborhood theorem (`HongZhangCut.lean`–`HongZhang.lean`) — are all proved directly from first principles.
- Theorem 1.5 formalizes the corrected $n \ge 8$ order bound due to Qin et al. (as stated in `arXiv:2502.11522v1`), and `Sharpness.lean` includes the $K_{3,3}$ order-$6$ counterexample showing why $n \ge 5$ or $n \ge 6$ is insufficient.

## Module Map

| Module | Paper Coverage & Key Declarations |
| --- | --- |
| [`Papers/arxiv_2502_11522.lean`](Papers/arxiv_2502_11522/) | Top-level public re-export of all 15 modules. |
| [`Defs.lean`](Papers/arxiv_2502_11522/Defs.lean) | Section 1 definitions (`AreCISTs`, `HasCISTs`, `bipartiteCutGraph`, `IsVertexPartition`, `IsCISTPartition`, `HasCISTPartition`, `twoPart`, `sigmaTwo`, `muTwo`, `wedgeComplete`), `K_n` base case `hasCISTPartition_top_two` ($n \ge 4$). |
| [`ArakiEquivalence.lean`](Papers/arxiv_2502_11522/ArakiEquivalence.lean) | Theorem 1.1 (Araki 2014): `hasCISTs_of_hasCISTPartition`, `hasCISTPartition_of_hasCISTs`, `hasCISTs_iff_hasCISTPartition`, `hasCISTs_iff_hasCISTPartition_two`, `hasCISTs_top_two`, and the $1$-vertex sanity check (`hasCISTs_bot_unit`, `not_hasCISTPartition_bot_unit`). |
| [`FanHamiltonian.lean`](Papers/arxiv_2502_11522/FanHamiltonian.lean) | Theorem 1.6 (Fan 1984): `isHamiltonian_of_fan`, `isHamiltonian_of_fan_nat`, plus $6$-vertex non-Dirac/non-Ore (`fanSixWitnessGraph`) and cut-vertex sharpness (`fanCutSharpnessGraph`) witnesses. |
| [`Preliminary.lean`](Papers/arxiv_2502_11522/Preliminary.lean) | Section 2: Lemmas 2.1, 2.2, and 2.3 (`exists_commonNeighbors_card_ge_two`, `isVertexConnected_two_of_muTwo_ge`, `card_connectedComponent_induce_compl_eq_two_of_cut`, `hasCISTPartition_two_of_vertexConnectivity_eq_two`). |
| [`Section3Setup.lean`](Papers/arxiv_2502_11522/Section3Setup.lean) | Section 3 setup, conditions (C1)–(C2), $(M, X, Y, D)$ partition (`IsExtremalDistTwoPair`, `partM`, `partX`, `partY`, `partD`), Claim 3.1 (`exists_adj_partM_union_partY_of_mem_partD`), Claim 3.2 (`card_connectedComponent_induce_compl_eq_two_of_card_three_cut`). |
| [`CaseOne.lean`](Papers/arxiv_2502_11522/CaseOne.lean) | Section 3, Case 1 ($|M| = 2$): Claims 3.3 and 3.4, Subcases 1.1–1.3 (`four_le_degree_or_of_card_partM_eq_two`, `preconnected_induce_compl_triple_of_card_partM_eq_two`, `hasCISTPartition_two_of_card_partM_eq_two`). |
| [`CaseTwoCut.lean`](Papers/arxiv_2502_11522/CaseTwoCut.lean) | Section 3, Case 2 ($|M| \ge 3$): Claim 3.5 (`isVertexConnected_card_partM`, `hasCISTPartition_two_of_cut_card_partM`), $D = \varnothing$ branch (`hasCISTPartition_two_of_partD_eq_empty`), Subcase 2.1 $Y = \varnothing$ (`hasCISTPartition_two_of_partY_eq_empty`). |
| [`CaseTwoDomination.lean`](Papers/arxiv_2502_11522/CaseTwoDomination.lean) | Section 3, Case 2, Subcase 2.2 ($D \ne \varnothing$, $Y \ne \varnothing$): dominating set $S$ (`IsOptimalDomSet`), Fact 3.1 (`card_le_card_partD_neighbors_of_optimal_domSet`), Proposition 3.1 (`hasCISTPartition_two_of_subcase221`), Claim 3.6, Propositions 3.2–3.3 (`hasCISTPartition_two_of_subcase222`), and `hasCISTs_two_of_three_le_card_partM`. |
| [`MainTheorem.lean`](Papers/arxiv_2502_11522/MainTheorem.lean) | Theorem 1.7 (`hasCISTPartition_two_of_muTwo_ge`, `hasCISTs_two_of_muTwo_ge`, `hasCISTs_two_of_forall_edist_eq_two`), Corollary 1.1 (`isHamiltonian_of_muTwo_ge`), Theorem 1.2 (`hasCISTs_two_of_minDegree_ge_half`, `hasCISTs_two_of_minDegree_ge_half_nat`), Theorem 1.4 (`hasCISTs_two_of_sigmaTwo_ge`, `hasCISTs_two_of_forall_nonadj_degree_sum`), Lemma 2.3 (`hasCISTs_two_of_vertexConnectivity_eq_two`). |
| [`Sharpness.lean`](Papers/arxiv_2502_11522/Sharpness.lean) | Edge-count bound (`mul_card_sub_one_le_card_edgeFinset_of_hasCISTs`), Remark 1.1(1) $n \ge 7$ sharpness via $K_{3,3}$ (`sharpness_order_seven_completeBipartiteGraph_fin_three`), $K_{3,3}$ counterexample to $n \ge 5$ for Hong–Zhang (`hong_zhang_counterexample_completeBipartiteGraph_fin_three`), Remark 1.1(2) $\mu_2(G) \ge n$ sharpness via $K_1 \vee (K_s \sqcup K_t)$ (`sharpness_muTwo_wedgeComplete`). |
| [`SquareGraph.lean`](Papers/arxiv_2502_11522/SquareGraph.lean) | Theorem 1.3 (Araki 2014): `hasCISTs_two_graphPower_two` ($G^2$ for $2$-connected $G$, $n \ge 4$) via the non-acyclic strengthening (`hasCISTs_two_graphPower_two_of_connected_of_not_isAcyclic`). |
| [`HongZhangCut.lean`](Papers/arxiv_2502_11522/HongZhangCut.lean) | Theorem 1.5 (Hong–Zhang–Qin, $n \ge 8$): connectivity setup, extremal nonadjacent pair (`IsMinCommonNonadjPair`), disconnected $G - M$ branch, and $D = \varnothing$ branch (`hasCISTs_two_of_minCommon_of_partD_eq_empty`). |
| [`HongZhangExtremal.lean`](Papers/arxiv_2502_11522/HongZhangExtremal.lean) | Theorem 1.5 symmetric extremal bipartition weight (`InExtremalBipFamily`, `IsMinExtremalBipSet`), cut-vertex concentration (`mem_same_nonTreeComponent_of_cut_left`), and leaf-reduction step (`weight_lt_of_leaf_not_cut_left`). |
| [`HongZhangTwoTree.lean`](Papers/arxiv_2502_11522/HongZhangTwoTree.lean) | Theorem 1.5 elimination of tree components of order $\ge 2$ (`card_eq_one_of_mem_bipTreeComps_of_isMinExtremalBipSet`). |
| [`HongZhang.lean`](Papers/arxiv_2502_11522/HongZhang.lean) | Theorem 1.5 isolated-vertex elimination (`bipTreeComps_eq_empty_of_isMinExtremalBipSet`) and full proof of the Hong–Zhang–Qin theorem (`hasCISTPartition_two_of_union_ge_of_inter_ge_three`, `hasCISTs_two_of_union_ge_of_inter_ge_three`, and real-division variants). |
