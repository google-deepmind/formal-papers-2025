# Formalization of `arXiv:2504.03910`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Zeev Nutov's paper *Tight analysis of the primal-dual method for edge-covering pliable set families* (`arXiv:2504.03910`, v1). Every definition, lemma, theorem, and corollary in the paper is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms or megatheorems.

## Source & Attribution

- **Title**: *Tight analysis of the primal-dual method for edge-covering pliable set families*
- **Author(s)**: Zeev Nutov
- **Copyright**: Copyright (c) 2025 Zeev Nutov
- **Source**: https://arxiv.org/abs/2504.03910 (`arXiv:2504.03910v2`, version `v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2504_03910` and are re-exported through [Papers/arxiv_2504_03910.lean](Papers/arxiv_2504_03910/):

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2504_03910.Defs` | Edge cuts, covers, inclusion-minimal covers, witness sets, residual families, cores, pliable / $\gamma$-pliable / sparse / $\beta$-crossing families; Lemmas 3 and 5. |
| `Papers.arxiv_2504_03910.WGMV` | Primal LP `(P)`, dual LP `(D)`, weak duality, Phase 2 reverse delete, residual reduction (Lemma 1), complete `WGMVRun` execution model, constructive existence (`wgmvRun_exists`), and Lemma 2. |
| `Papers.arxiv_2504_03910.LaminarWitness` | Unconditional proof of laminar witness family existence (Lemma 6, BCGI). |
| `Papers.arxiv_2504_03910.ShortcutTree` | Abstract weighted black-white rooted trees, size bounds, Lemma 8, bad-pair weight redistribution, token-charging (Lemma 16), and leaf-avoiding black-node selection. |
| `Papers.arxiv_2504_03910.LaminarTree` | Augmented laminar family tree (`augLaminar`, `laminarParent`, `laminarChildren`), core owners, black/white sets, witness endpoints, edge-weight indicators, and Lemma 10. |
| `Papers.arxiv_2504_03910.WhiteChain` | White chains (Definition 2), Lemmas 7, 11, 12, and 13, and sparsity parent-blackness. |
| `Papers.arxiv_2504_03910.PliableApprox` | Shortcut black-white tree construction, Lemma 9, Lemma 4, and Theorem 1 ($7$-approximation for $\gamma$-pliable families). |
| `Papers.arxiv_2504_03910.SparseApprox` | Lemma 15, Corollary 2, Lemma 14, Lemma 17, and Theorem 2 ($6$- and $(6 - \frac{1}{\beta + 1})$-approximations for sparse / $\beta$-crossing families). |
| `Papers.arxiv_2504_03910.SmallCuts` | `Small Cuts Cover` (`smallCuts`, `smallCutsSimple`), $\gamma$-pliability, sparsity, $\beta$-crossing, Corollary 1 for both multigraphs and `SimpleGraph`, and non-degenerate joint-hypothesis witnesses. |

## Correspondence with Source Paper

Every definition, lemma, theorem, and corollary in Zeev Nutov's paper (`arXiv:2504.03910`, v1) maps 1-to-1 to declarations under `Papers.arxiv_2504_03910`:

| Source item | Lean declaration(s) |
| :--- | :--- |
| Definition 1 (Section 1) | `IsPliable`, `HasPropertyGamma`, `IsGammaPliable`, `IsSparse`, `IsBetaCrossing` (`Finset.Crosses` from `TauCeti.Data.Finset.Laminar`) |
| Theorem 1 | `theorem_1_gammaPliable_seven_approx`, `theorem_1_gammaPliable_seven_approx_cover`, `theorem_1_gammaPliable_seven_approx_primal`, `theorem_1_exists_wgmv_seven_approx` |
| Theorem 2 | `theorem_2_sparse_six_approx`, `theorem_2_sparse_betaCrossing_approx` (+ `_cover`, `_primal`, `theorem_2_exists_wgmv_sparse_approx`) |
| Corollary 1 | `smallCuts_isGammaPliable`, `smallCuts_isSparse`, `smallCuts_isBetaCrossing`, `corollary_smallCutsCover_approx`, `corollary_smallCutsCover_approx_cover`, `corollary_smallCutsCover_approx_primal`, `corollary_smallCutsCover_simpleGraph_approx` |
| Lemma 1 (Section 2, residual reduction) | `residual_isMinimalCover_and_cores` |
| Lemma 2 | `WGMVRun.cost_le_mul_dual`, `WGMVRun.approx_ratio_cover`, `WGMVRun.approx_ratio_primal`, `wgmvRun_exists` |
| Lemma 3 | `IsPliable.of_residualPairs`, `IsPliable.of_residual`, `IsGammaPliable.of_residualPairs`, `IsGammaPliable.of_residual` |
| Lemma 4 | `core_degree_sum_le_seven_mul_card_sub_two`, `core_degree_sum_le_seven_mul_card` |
| Lemma 5 | `IsPliable.core_subset_or_crosses`, `IsPliable.cores_pairwise_disjoint` |
| Lemma 6 (BCGI) | `exists_laminar_witnessFamily` |
| Definition 2 (White chain) | `WhiteChain` |
| Lemma 7 | `whiteChain_weight_le_five`, `whiteChain_bottom_black_of_weight_five` |
| Lemma 8 | `BlackWhiteTree.totalWeight_le_seven_mul_black_sub_two`, `BlackWhiteTree.totalWeight_le_seven_mul_black_sub_two_of_badPair_bounds` |
| Lemma 9 | `shortcutTree_badPair_properties` |
| Lemma 10 | `white_child_crosses`, `white_uniqueChild_sdiff_subset` |
| Lemma 11 | `whiteChain_core_inter_bottom`, `whiteChain_bottom_owns_of_a0_mem`, `whiteChain_len_eq_of_a_mem`, `whiteChain_len_of_b_mem` |
| Lemma 12 | `heavy_whiteChain_cases` |
| Lemma 13 | `badPair_whiteChains_upper_and_lower` |
| Lemma 14 | `sparse_core_degree_sum_le_six_mul_card_sub_two`, `sparse_core_degree_sum_le_six_mul_card` |
| Lemma 15 | `sparse_shortcutEdge_weight_five_ends_black`, `sparse_shortcutEdge_weight_four_end_black` |
| Corollary 2 | `sparse_badPair_properties` |
| Lemma 16 | `BlackWhiteTree.totalWeight_le_token_bound` |
| Lemma 17 | `sparse_betaCrossing_core_degree_sum_nat_sub_two`, `sparse_betaCrossing_core_degree_sum_nat`, `sparse_betaCrossing_core_degree_sum_bound` |

## Formalization Notes

- **Minor typographical correction in Lemma 12 (`heavy_whiteChain_cases`)**: In item (1) of Lemma 12, the source manuscript prints the four endpoints of a length-1 white chain as $a_0, b_2, a_1, b_2$ (repeating $b_2$ in place of $b_1$). The formalization uses the intended endpoints $a_0, b_1, a_1, b_2$ of the chain edges $a_0 b_1$ and $a_1 b_2$, matching Definition 2 and the accompanying figure.
- **Explicit non-emptiness hypothesis for the $-2$ bound in Lemma 14 (`sparse_core_degree_sum_le_six_mul_card_sub_two`)**: The bound $\sum_{C \in \mathcal{C}} d_I(C) \le 6|\mathcal{C}| - 2$ in Lemma 14 requires $\mathcal{F}$ to be nonempty so that $|\mathcal{C}| \ge 1$ (for $\mathcal{F} = \emptyset$, the left-hand side is $0$ while $6|\mathcal{C}| - 2 = -2$). The formalization makes `ℱ.Nonempty` explicit in `sparse_core_degree_sum_le_six_mul_card_sub_two` (stated in `ℕ` as `(∑ C ∈ cores ℱ, cutDeg ends I C) + 2 ≤ 6 * #(cores ℱ)`) and also proves the unconditional bound `sparse_core_degree_sum_le_six_mul_card` ($\sum_{C \in \mathcal{C}} d_I(C) \le 6|\mathcal{C}|$) for all $\mathcal{F}$. The same convention is used for the sharpened $-2$ natural-number bounds in Lemma 4 (`core_degree_sum_le_seven_mul_card_sub_two`) and Lemma 17 (`sparse_betaCrossing_core_degree_sum_nat_sub_two`).
- **Explicit standing hypotheses in Lemmas 7, 8, and 16**: Where the paper's statements of Lemmas 7, 8, and 16 inherit standing assumptions from the surrounding section (such as $\gamma$-pliability, laminarity of the witness family, edge weights $w(e) \le 5$, or the sparse endpoint and bad-pair conditions), the corresponding Lean declarations list those hypotheses explicitly.

## Upstream Dependencies

This formalization directly reuses canonical library definitions and theorems across `Mathlib`, `TauCeti`, and `CslibFrontier`:

- `TauCeti.Data.Finset.Laminar`: `Finset.Crosses`, `Finset.NestedOrDisjoint`.
- `TauCeti.Data.Sym.Crosses`: `Sym2.Crosses`.
- `CslibFrontier.Foundations.Combinatorics.Multigraph`: `Cslib.Multigraph.edgeCut`, `Cslib.Multigraph.toGraph`, `Cslib.Multigraph.coe_edgeCut_eq_toGraph_edgeCut`.
- `TauCeti.Combinatorics.Graph.Connectivity.{EdgeConnectivity,EdgeCut}` and `Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity`: `Graph.IsEdgeConnected`, `SimpleGraph.IsEdgeConnected`, `Graph.edgeCut_deleteEdges`, `Graph.Reachable.mem_of_edgeCut_eq_empty`, `Graph.isEdgeConnected_ofSimpleGraph_iff`.
