# Preorder Induced by Rainbow Forbidden Subgraphs (`arXiv:2502.00667`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Shun-ichi Maezawa and Akira Saito, *Preorder Induced by Rainbow Forbidden Subgraphs*, `rainbow_forbidden_for_arXiv.tex`.

## Source & Attribution

- **Title**: *Preorder induced by rainbow forbidden subgraphs*
- **Author(s)**: Shun-ichi Maezawa, Akira Saito
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2502.00667 (`arXiv:2502.00667v1`); DOI: https://doi.org/10.1016/j.disc.2025.114817; Discrete Mathematics
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Coverage**: All definitions, constructions, numbered theorems, lemmas, corollaries, claims, and Section 4 remarks in `rainbow_forbidden_for_arXiv.tex` are formalized inside `namespace Papers.arxiv_2502_00667` on shared `SimpleGraph`, `EdgeLabeling`, `RainbowPreorder`, `CycleGirth`, and `cyclomaticNumber` carriers.
- **Scope and Open Problems**:
  - As noted in [Formalization Notes](#formalization-notes), Theorem A (`rainbow_forbidden_for_arXiv.tex`, L277–284) requires connectedness of both $H_1$ and $H_2$ (`clms_connected_iff`), with compiling counterexamples on $\mathcal{H}_0$ (`clms_disconnected_counterexample`, `clms_disconnected_path4_counterexample`), and its two boundary invocations on $C_3$ ($|V(C_3)| = 3 < 4$, L900 and L2330) are proved directly (`not_rainbowPreorder_Z1Graph_cycleGraph_three`, `not_rainbowPreorder_of_isStrictSubgraph_cycleGraph_three`).
  - Section 6 ("Concluding Remarks", L2524–2541) poses two open `Problem`s—whether $(\mathcal{H}/\!\equiv, \le)$ contains any non-singleton equivalence class other than $\{K_{1,k}, K_{1,k}^+\}$, and what the immediate successors of $\{C_3\}$, $\{P_5\}$, and $\{K_{1,4}, K_{1,4}^+\}$ are—which remain open questions and are not asserted here.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2502_00667.lean` | Umbrella module exporting all submodules below |
| [`Defs.lean`](Papers/arxiv_2502_00667/Defs.lean) | Pattern graphs `starPlusEdge`, `Z1Graph`, `barbellGraph`, `subdividedStar`, `spiderGraph` and copy helpers |
| [`Domain.lean`](Papers/arxiv_2502_00667/Domain.lean) | Domain `IsInFamilyH` ($\mathcal{H}$), Thomason–Wagner reduction (Theorem B, Lemma 1), poset `HClass` ($\mathcal{H}/\!\equiv$), and recoloring lemmas |
| [`Invariants.lean`](Papers/arxiv_2502_00667/Invariants.lean) | Section 3 edge/vertex/degree/cyclomatic invariants (Theorems 2, 3, and 4) |
| [`Cycles.lean`](Papers/arxiv_2502_00667/Cycles.lean) | Sections 4.1–4.2 cycle-vs-cycle (Theorem 5, Corollary 6, Theorems 7 and 8) and path-vs-cycle (Theorems 9 and 10) results |
| [`SpidersAndCycles.lean`](Papers/arxiv_2502_00667/SpidersAndCycles.lean) | Section 4.2 spider-vs-cycle results (Theorem 11, Corollary 12, Theorem 13) |
| [`BarbellAndCycles.lean`](Papers/arxiv_2502_00667/BarbellAndCycles.lean) | Section 4.2 barbell-vs-cycle theorem (Theorem 14, Claims 1 and 2) |
| [`TreeIncomparability.lean`](Papers/arxiv_2502_00667/TreeIncomparability.lean) | Section 4.3 pairwise incomparability of $S_{2,2,1}$, $S_{3,1,1}$, and $P_6$ (Theorem 15) |
| [`CLMS.lean`](Papers/arxiv_2502_00667/CLMS.lean) | `IsStrictSubgraph`, Theorem A (`clms_connected_iff`), $K_{1,k}^+ \equiv K_{1,k}$, $K_{1,k+1} \not\le K_{1,k}$, $C_3$ cases, and counterexamples |
| [`MinimumElements.lean`](Papers/arxiv_2502_00667/MinimumElements.lean) | Section 5 Lemma 17, Theorem 16 ($K_{1,3} \le H$, `isLeast_toHClass_starGraph_three`), and Lemma 18 ($P_5 \le B$) |
| [`NextMinimum.lean`](Papers/arxiv_2502_00667/NextMinimum.lean) | Section 5 Theorem 19 parts (1), (3), and (4) ($K_{1,4}$ / $P_5$ / $C_3$, $C_3$, $K_{1,4}$) |
| [`NextMinimumPathFive.lean`](Papers/arxiv_2502_00667/NextMinimumPathFive.lean) | Section 5 Theorem 19 part (2) ($H \le P_5 \implies H \simeq P_5$) |
| [`StarsAndCovers.lean`](Papers/arxiv_2502_00667/StarsAndCovers.lean) | Cover characterization (`covBy_toHClass_starGraph_three_iff`, Theorem 20, Corollary 21), `P_5`/`C_3` classes, Section 4 remarks |

## Result Inventory

| Paper item (`rainbow_forbidden_for_arXiv.tex`) | Lean declaration(s) |
| :--- | :--- |
| Section 1, Theorem A (connected repair, consequences & counterexamples) | `clms_connected_iff`, `rainbowEquiv_subdividedStar_starGraph`, `not_rainbowPreorder_starGraph_succ`, `not_rainbowPreorder_Z1Graph_cycleGraph_three`, `not_rainbowPreorder_of_isStrictSubgraph_cycleGraph_three`, `clms_disconnected_counterexample`, `clms_disconnected_path4_counterexample` |
| Section 2, Theorem B, $\mathcal{H}$, Lemma 1, $(\mathcal{H}/\!\equiv, \le)$ | `IsInFamilyH`, `rainbowPreorder_pathGraph_four`, `exists_isRainbowFree_of_isInFamilyH`, `HClass`, `instPartialOrderHClass` |
| Section 3, Theorem 2 (1)–(4) | `card_edgeFinset_le_add_one_of_rainbowPreorder`, `card_verts_le_add_two_of_rainbowPreorder`, `maxDegree_le_add_one_of_rainbowPreorder`, `card_maxDegree_verts_le_two_and_adj_of_rainbowPreorder`, `cyclomaticNumber_le_of_not_isTree_of_rainbowPreorder` |
| Section 3, Theorem 3, Theorem 4 | `isTree_of_rainbowPreorder_isTree`, `cyclomaticNumber_le_of_rainbowPreorder` |
| Section 4.1, Theorem 5, Corollary 6, Theorem 7, Theorem 8 | `rainbowPreorder_Z1Graph_cycleGraph`, `rainbowPreorder_cycleGraph_three_cycleGraph`, `rainbowPreorder_cycleGraph_mul_sub_two_add_two`, `rainbowPreorder_cycleGraph_four_even`, `not_rainbowPreorder_cycleGraph_four_odd` |
| Section 4.2, Theorem 9, Theorem 10, remarks | `rainbowPreorder_pathGraph_cycleGraph_of_le`, `not_rainbowPreorder_pathGraph_cycleGraph_sub_two`, `rainbowPreorder_pathGraph_six_cycleGraph_five`, `not_rainbowPreorder_cycleGraph_of_isTree`, `rainbowPreorder_cycleGraph_branch_bounds`, `not_rainbowPreorder_pathGraph_cycleGraph_of_le_sub_three` |
| Section 4.2, Theorem 11, Corollary 12, Theorem 13, remarks | `rainbowPreorder_spider221_cycleGraph`, `rainbowPreorder_pathGraph_five_cycleGraph_four`, `not_rainbowPreorder_spider311_cycleGraph_four`, `rainbowPreorder_spider311_cycleGraph`, `not_rainbowPreorder_spider221_cycleGraph_three`, `not_rainbowPreorder_spider311_cycleGraph_three`, `invariants_sharpness_spider221_cycleGraph_four` |
| Section 4.2, Claims 1 & 2, Theorem 14 | `barbell_cycle_at_most_one_high_color`, `exists_distant_pair_avoiding_color`, `rainbowPreorder_barbellGraph_cycleGraph`, `not_rainbowPreorder_barbellGraph_cycleGraph_of_le_five` |
| Section 4.3, Theorem 15 (1)–(4) & remarks | `not_rainbowPreorder_spider311_spider221`, `not_rainbowPreorder_pathGraph_six_spider221`, `not_rainbowPreorder_spider221_spider311`, `not_rainbowPreorder_pathGraph_six_spider311`, `not_rainbowPreorder_spider311_pathGraph_six`, `not_rainbowPreorder_spider221_pathGraph_six` |
| Section 5, Lemma 17, Theorem 16, Lemma 18 | `not_rainbowPreorder_pathGraph_five_starPlusEdge`, `not_rainbowPreorder_pathGraph_five_starGraph`, `rainbowPreorder_starGraph_three`, `iso_starGraph_three_or_subdividedStar_three_of_rainbowPreorder`, `isLeast_toHClass_starGraph_three`, `rainbowPreorder_pathGraph_five_barbellGraph` |
| Section 5, Theorem 19 (1)–(4) & cover classification | `rainbowPreorder_starFour_or_pathFive_or_cycleThree`, `iso_pathGraph_five_of_rainbowPreorder_pathGraph_five`, `iso_cycleGraph_three_of_rainbowPreorder_cycleGraph_three`, `iso_starGraph_four_or_subdividedStar_four_of_rainbowPreorder`, `toHClass_eq_pathGraph_five_iff`, `toHClass_eq_cycleGraph_three_iff`, `covBy_toHClass_starGraph_three_iff`, `hclass_covBy_min_pairwise_ne` |
| Section 5, Theorem 20 & Corollary 21 | `iso_starGraph_or_subdividedStar_between_of_rainbowPreorder`, `rainbowEquiv_starGraph_iff`, `toHClass_eq_starGraph_iff`, `covBy_toHClass_starGraph_succ` |

## Formalization Notes

Notes below refer to `rainbow_forbidden_for_arXiv.tex` (`arXiv:2502.00667v1`, Shun-ichi Maezawa and Akira Saito, *Preorder Induced by Rainbow Forbidden Subgraphs*). All Lean declarations reside in `Papers/arxiv_2502_00667/` (`namespace Papers.arxiv_2502_00667`) and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Connectedness Hypothesis in Theorem A (Section 1, lines 277–284)

- **Source statement (`rainbow_forbidden_for_arXiv.tex`, L144–146 and L277–284)**:
  Section 1 defines $\mathcal{H}_0$ as the set of all finite simple graphs with vertex set in $\mathbb{N}$ (including disconnected graphs), before Section 2 restricts attention to the connected class $\mathcal{H}_1$. Theorem A (citing Q. Cui, Q. Liu, C. Magnant, and A. Saito, *Implications in rainbow forbidden subgraphs*, Discrete Math. 344 (2021), Paper No. 112267) is stated for $H_1, H_2 \in \mathcal{H}_0$ with $|V(H_2)| \ge 4$:
  $$H_2 \subsetneq H_1 \text{ and } H_1 \le H_2 \iff (H_1, H_2) = (K_{1,k}^+, K_{1,k}) \text{ for some } k \ge 3.$$
- **Discrepancy**: Without connectedness of both $H_1$ and $H_2$, the forward implication does not hold on $\mathcal{H}_0$:
  1. **Disconnected $H_1$, connected $H_2$ (`clms_disconnected_counterexample` in `CLMS.lean`)**: Take $(H_1, H_2) = (C_4 \sqcup K_1, C_4)$. Then $|V(C_4)| = 4 \ge 4$, $C_4 \subsetneq C_4 \sqcup K_1$, and $C_4 \sqcup K_1 \le C_4$ (taking threshold $t = 7$: any finite complete graph with at least $7$ edge colors has $\binom{|V|}{2} \ge 7$ and hence $|V| \ge 5$, so any rainbow $C_4$ inside it extends by an outside vertex to a rainbow $C_4 \sqcup K_1$), yet $C_4 \sqcup K_1$ is disconnected and $C_4 \not\simeq K_{1,k}$.
  2. **Connected $H_1$, disconnected $H_2$ (`clms_disconnected_path4_counterexample` in `CLMS.lean`)**: Take $(H_1, H_2) = (P_4, 2K_2)$. Then $|V(2K_2)| = 4 \ge 4$, $P_4$ is connected, $2K_2 \subsetneq P_4$, and $P_4 \le 2K_2$ (by Thomason–Wagner, `rainbowPreorder_pathGraph_four`), yet $2K_2$ is disconnected and $|V(P_4)| = 4 < 5 \le k + 2$ for every $k \ge 3$.
- **Formalized repair**: Restoring the connectedness hypotheses `H₁.Connected` and `H₂.Connected` (matching both the connected domain $\mathcal{H}_1$ of Section 2 and the original theorem of Cui–Liu–Magnant–Saito) yields the proved equivalence `clms_connected_iff` in [`CLMS.lean`](Papers/arxiv_2502_00667/CLMS.lean).

### 2. Boundary Invocations of Theorem A at $|V(C_3)| = 3 < 4$ (lines 900 and 2330)

- **Source locations**: At line 900 (Section 4.1, showing $Z_1 \not\le C_3$) and line 2330 (Section 5, proof of Theorem 19 (3), showing no connected proper supergraph $H \supsetneq C_3$ satisfies $H \le C_3$), the text cites Theorem A with $H_2 = C_3$.
- **Discrepancy**: Since $|V(C_3)| = 3 < 4$, $C_3$ falls outside the $|V(H_2)| \ge 4$ hypothesis of Theorem A (indeed, among connected graphs of order $3$, $(K_{1,2}^+, K_{1,2}) = (P_4, P_3)$ satisfies $P_3 \subsetneq P_4$ and $P_4 \le P_3$).
- **Formalized resolution**: Both order-$3$ assertions for $C_3$ hold unconditionally and are proved directly under standard Lean axioms in [`CLMS.lean`](Papers/arxiv_2502_00667/CLMS.lean) as `not_rainbowPreorder_Z1Graph_cycleGraph_three` and `not_rainbowPreorder_of_isStrictSubgraph_cycleGraph_three`.
