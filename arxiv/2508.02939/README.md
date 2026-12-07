# Cliques and High Odd Holes in Graphs with Chromatic Number Equal to Maximum Degree

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2508.02939v2`.

## Source & Attribution

- **Title**: *Cliques and High Odd Holes in Graphs with Chromatic Number Equal to Maximum Degree*
- **Authors**: Rachel Galindo, Jessica McDonald, and Songling Shan
- **Source**: https://arxiv.org/abs/2508.02939 (`arXiv:2508.02939v2`, `2025-08-13`, `UpdatedCliquesAndHighOddHoles.tex`)
- **Copyright**: Copyright © 2025 Rachel Galindo, Jessica McDonald, and Songling Shan, retained under CC BY 4.0.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source preprint is provided without warranties of any kind, per Section 5 (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0.
- **Modifications**: The Lean 4 modules (`Papers/arxiv-2508.02939.lean` and `Papers/arxiv-2508.02939/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from the source preprint.
- **Non-Endorsement**: No endorsement by the original authors or attribution parties is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `SimpleGraph.BorodinKostochkaConjecture` (`PaperLib.Combinatorics.SimpleGraph.BorodinKostochka`) — passed as an explicit `Prop` hypothesis in `Papers.arxiv_2508_02939.exists_isNClique_of_borodinKostochkaConjecture` (joint-hypothesis non-vacuity of `9 ≤ G.maxDegree ∧ G.chromaticNumber = G.maxDegree` is certified by `Papers.arxiv_2508_02939.witness_borodinKostochka_premise`).

## Mathematical Scope

This directory provides a complete formalization of `arXiv:2508.02939v2` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with every declaration encapsulated in `namespace Papers.arxiv_2508_02939`. Following Galindo, McDonald, and Shan's uniform, self-contained proof (avoiding the Strong Perfect Graph Theorem), we prove on Mathlib's `SimpleGraph` carrier:

1. **Main Connected Dichotomy (`thm: main`, Theorem 2)**: Every connected finite simple graph $G$ with $\chi(G) = \Delta(G)$ that is not isomorphic to $\overline{C_7}$ (`(cycleGraph 7)ᶜ`) contains either a clique of size $\Delta(G)$ (`G.IsNClique G.maxDegree`) or a *high odd hole* (`Papers.arxiv_2508_02939.HasHighOddHole` / `Papers.arxiv_2508_02939.IsHighOddHole`) — an induced odd cycle of length at least $5$ whose vertices all have degree at least $\Delta(G) - 1$ in $G$. Moreover, among connected finite simple graphs with $\chi(G) = \Delta(G)$, `(cycleGraph 7)ᶜ` is up to graph isomorphism the unique graph containing neither $K_{\Delta(G)}$ nor a high odd hole.
2. **Chen–Lan–Lin–Zhou Theorem (`thm: ChenLanLinZhou`, Theorem 1)**: Every (not necessarily connected) finite simple graph $G$ satisfying $\chi(G) = \Delta(G) \ge 7$ (and more generally $\Delta(G) \ge 5$) contains either $K_{\Delta(G)}$ or a high odd hole, deduced via connected-component decomposition and Brooks' theorem.
3. **Small-Degree Cases, Borodin–Kostochka Link, and Intended-Domain Witnesses**: Unconditional proof for $\Delta(G) \le 3$ without connectivity assumptions, conditional deduction of $K_{\Delta(G)}$ existence for $\Delta(G) \ge 9$ from `SimpleGraph.BorodinKostochkaConjecture`, and concrete witnesses realizing the clique branch (`Papers.arxiv_2508_02939.cliqueWithLeaf` and `Papers.arxiv_2508_02939.k4WithLeaf`), the high-odd-hole branch (`Papers.arxiv_2508_02939.cycleEightSquare`), the unique connected exception `(cycleGraph 7)ᶜ`, and disconnected $\Delta \ge 7$ graphs (`Papers.arxiv_2508_02939.disconnectedSevenWitness`).

## Module Overview & Source Correspondence

All declarations below live in `namespace Papers.arxiv_2508_02939`:

| Module | Source Location (`UpdatedCliquesAndHighOddHoles.tex`) | Key Declarations (`Papers.arxiv_2508_02939.*`) |
| :--- | :--- | :--- |
| `Papers/arxiv-2508.02939/Defs.lean` | Section 1 (lines 77, 87, 102) | `IsHighOddHole`, `HasHighOddHole`, `hasHighOddHole_iff_exists_isHighOddHole`, `HasHighOddHole.hasOddHole`, `hasHighOddHole_of_induce`, `cliqueWithLeaf`, `k4WithLeaf` |
| `Papers/arxiv-2508.02939/IntroAndWitnesses.lean` | Section 1 (lines 87, 93, 102) | `connected_compl_cycleGraph_seven`, `chromaticNumber_eq_maxDegree_compl_cycleGraph_seven`, `cliqueFree_four_compl_cycleGraph_seven`, `not_hasHighOddHole_compl_cycleGraph_seven`, `chromaticNumber_le_maxDegree_add_one`, `hasOddHole_of_chromaticNumber_eq_three_of_cliqueFree`, `exists_isNClique_or_hasHighOddHole_of_maxDegree_le_three`, `exists_isNClique_of_borodinKostochkaConjecture`, `cliqueWithLeaf` & `k4WithLeaf` witness theorems |
| `Papers/arxiv-2508.02939/KempeClaims.lean` | Section 2 setup and Claims 1–2 (`clm:adj0`, `clm:reg`, lines 106–121) | `minDegree_induce_ge_and_maxDegree_induce_eq`, `adj_of_unique_colors_on_neighbors`, `adj_of_unique_colors_on_neighbors_of_isVertexCritical`, `eq_univ_and_isRegularOfDegree_of_isVertexCritical`, `isVertexCritical_and_isRegularOfDegree_of_no_clique_no_highOddHole` |
| `Papers/arxiv-2508.02939/NeighborhoodStructure.lean` | Section 2 Claims 3–5 (`clm:nbhd`, `clm:NaBv`, `clm:4nbrs`) and $\Delta \ge 5$ case (lines 123–175) | `exists_neighborFinset_partition_indep_clique`, `card_filter_adj_eq_maxDegree_sub_three`, `exists_four_neighbors_induce_path`, `exists_induce_four_neighbors_iso_pathGraph_four`, `maxDegree_eq_four_of_no_clique_no_highOddHole` |
| `Papers/arxiv-2508.02939/CycleSquareClassification.lean` | Section 2 $\Delta = 4$ locally-$P_4$ cycle-square classification (lines 176–185) | `exists_iso_cycleGraph_graphPower_two_of_four_regular_path_nbhd` |
| `Papers/arxiv-2508.02939/CycleSquareModThree.lean` | Section 2 $C_n^2$ modulo-$3$ classification and $C_8^2$ witness (lines 187–192) | `colorable_three_cycleGraph_graphPower_two_of_dvd`, `not_isVertexCritical_four_cycleGraph_graphPower_two_of_mod_eq_two`, `cycleGraphSevenGraphPowerTwoIsoCompl`, `hasOddHole_cycleGraph_graphPower_two_of_three_mul_add_one`, `cycleEightSquare` & `(cycleGraph 8).graphPower 2` witness theorems |
| `Papers/arxiv-2508.02939/MainTheorem.lean` | Section 1 (`thm: ChenLanLinZhou`, `thm: main`) and Section 2 conclusion (lines 89–97, 187–192) | `exists_isNClique_or_hasHighOddHole_of_connected`, `not_cliqueFree_or_hasHighOddHole_of_connected`, `nonempty_iso_compl_cycleGraph_seven_iff_cliqueFree_and_not_hasHighOddHole`, `exists_isNClique_or_hasHighOddHole_of_five_le`, `exists_isNClique_or_hasHighOddHole_of_seven_le`, `witness_*` |
| `Papers/arxiv-2508.02939.lean` | Umbrella export | Re-exports all modules above |

## Formalization Notes

None.
