# Well-Failed Graphs (`arXiv:2501.19357v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bonnie C. Jacob, *Well-failed graphs*, `arXiv:2501.19357v1`
(`notes_on_well_failed_15.tex`, lines 1–581, licensed under CC BY 4.0).

## Source & Attribution

- **Title**: *Well-failed graphs*
- **Author(s)**: Bonnie Jacob
- **Copyright**: Copyright © 2025 Bonnie Jacob (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.19357 (`arXiv:2501.19357v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, observations, theorems, and corollaries of the compiled
manuscript are formalized in `namespace Papers.arxiv_2501_19357` over `SimpleGraph` and proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Two statements in `arXiv:2501.19357v1` omit mild boundary hypotheses (`IsAcyclic` on general
graphs in Corollary 2.6 and `3 ≤ Nat.card V` on trees in Corollary 3.11); both are documented in
[Formalization Notes](#formalization-notes) with compiling counterexamples and repaired theorems.

## Module Overview

| Module | Paper Section | Key Declarations |
| --- | --- | --- |
| [`Basic.lean`](Papers/arxiv_2501_19357/Basic.lean) | Section 1 (Def. 1.1–1.2, Lem. 1.3, Def. 1.4, Obs. 1.5, Prop. 1.6, Lem. 1.7) | `IsMaximalStalledZeroForcingSet`, `IsFort`, `IsMinimalFort`, `IsMinimumFort`, `IsZeroBlockingSet`, `IsMinimalZeroBlockingSet`, `IsMinimumZeroBlockingSet`, `IsMinimumZeroForcingSet.isMinimalZeroForcingSet`, `exists_subset_isMinimalZeroForcingSet`, `IsWellFailed`, `IsWellForced`, `tfae_isMaximalStalled_isMaximalFailed_isMinimalFort_isMinimalZeroBlocking`, `AreDoublePendants`, `HasDoublePendant`, `AreDoublePendants.eq_pair_of_isMinimalFort`, `isMinimumFort_pathStandardWhiteSet`, `isWellFailed_pathGraph_iff` |
| [`Irrelevant.lean`](Papers/arxiv_2501_19357/Irrelevant.lean) | Def. 1.8 & Section 2 (Lem. 2.1, Prop. 2.2, Lem. 2.3, Thm. 2.4, Cor. 2.6, Prop. 2.7, Cor. 2.8) | `starRemovalSet`, `starRemove`, `IsStarCenterAt`, `IsStarCenter`, `IsFortIrrelevant`, `IsZeroForcingIrrelevant`, `IsFailedZeroForcingIrrelevant`, `IsMinimalZeroForcingSet.inter_isMinimalFort_nonempty`, `isMinimalZeroForcingSet_iff_isMinimalCover_isMinimalFort`, `IsMinimalFort.exists_isMinimalZeroForcingSet_mem`, `isFortIrrelevant_iff_isZeroForcingIrrelevant`, `IsAcyclic.isFortIrrelevant_of_isStarCenter`, `not_isFortIrrelevant_starCenter_counterexample`, `isZeroForcingSet_singleton_iff_exists_iso_pathGraph`, `forall_isMinimalFort_mem_iff_exists_iso_pathGraph`, `isFailedZeroForcingIrrelevant_iff_exists_iso_pathGraph` |
| [`LeafyAndStars.lean`](Papers/arxiv_2501_19357/LeafyAndStars.lean) | Section 3 (Def. 3.1, Thm. 3.2, Prop. 3.3, Prop. 3.4) | `IsLeafy`, `IsLeafy.isWellFailed`, `IsLeafy.isWellForced`, `IsHighDegree`, `IsGeneralizedStar`, `IsPendentPath`, `standardTwoLegWhiteSet`, `isMinimalFort_standardTwoLegWhiteSet`, `adjustedGenStarWhiteSet`, `IsGeneralizedStar.isMinimalFort_adjustedGenStarWhiteSet` |
| [`DoubleStars.lean`](Papers/arxiv_2501_19357/DoubleStars.lean) | Section 3 (Lem. 3.5, Lem. 3.6, Lem. 3.7, Lem. 3.8, Lem. 3.9) | `isGeneralizedStar_subdividedClaw`, `isWellFailed_subdividedClaw`, `IsGeneralizedStar.isWellFailed_iff`, `IsPendentGenStar`, `IsTree.exists_two_isPendentGenStar`, `IsDoubleGenStar`, `doubleAdjustedWhiteSet`, `IsDoubleGenStar.isMinimalFort_doubleAdjustedWhiteSet`, `IsDoubleGenStar.isWellFailed_iff_isLeafy` |
| [`TreeIrrelevance.lean`](Papers/arxiv_2501_19357/TreeIrrelevance.lean) | Section 3 (Lem. 3.10, Cor. 3.11, Lem. 3.14 setup) | `IsFort.exists_leaf_to_leaf_path_mem`, `IsMinimalFort.three_le_ncard_of_not_areDoublePendants`, `not_three_le_ncard_pathGraph_one_erratum`, `not_three_le_ncard_pathGraph_two_erratum`, `singleStarRemoveSet`, `singleStarRemove`, `isFortIrrelevant_induce_starPieces_of_isFortIrrelevant` |
| [`PendentStarForts.lean`](Papers/arxiv_2501_19357/PendentStarForts.lean) | Section 3 (Thm. 3.12 & Lem. 3.13 reductions) | `exists_iso_pathGraph_of_no_highDegree`, `forall_mem_exists_isMinimalFort_pathGraph`, `forall_mem_exists_isMinimalFort_of_isGeneralizedStar_of_no_doublePendant`, `exists_shortest_leg_of_no_doublePendant`, `isMinimalFort_lift_of_isPendentGenStar`, `leafEndingWhiteSet`, `isMinimalFort_swap_len1_leg`, `induce_isPendentGenStar_props` |
| [`NoDoublePendantTrees.lean`](Papers/arxiv_2501_19357/NoDoublePendantTrees.lean) | Section 3 (Thm. 3.12, Lem. 3.13) | `IsTree.exists_isMinimalFort_mem_of_no_doublePendant`, `IsAcyclic.exists_isMinimalFort_mem_of_no_doublePendant`, `IsTree.exists_isMinimalFort_pair_of_isLeaf` |
| [`WellFailedTrees.lean`](Papers/arxiv_2501_19357/WellFailedTrees.lean) | Cor. 2.5 & Section 3 (Lem. 3.14, Thm. 3.15, Cor. 3.16) | `IsAcyclic.isFortIrrelevant_iff_isStarCenter`, `IsTree.isFortIrrelevant_iff_isStarCenter`, `isFortIrrelevant_starRemove_iff`, `isFortIrrelevant_singleStarRemove_iff`, `IsTree.isWellFailed_iff`, `IsTree.isWellForced_of_isWellFailed` |
| [`OtherGraphs.lean`](Papers/arxiv_2501_19357/OtherGraphs.lean) | Section 4 (Prop. 4.1, Obs. 4.2, Prop. 4.3) | `isWellFailed_cycleGraph_iff`, `IsFort.not_isMinimalFort_of_closedNeighborSet_subset`, `isWellFailed_top`, `isWellFailed_completeBipartiteGraph`, `isWellFailed_petersenGraph` |

## Formalization Notes

Two minor omitted hypotheses were identified while formalizing Bonnie C. Jacob, *Well-failed graphs*,
`arXiv:2501.19357v1` (`notes_on_well_failed_15.tex`, lines 1–581):

### 1. Corollary 2.6 (`\label{cor:starcenter}`, `notes_on_well_failed_15.tex`, lines 242–244)

- **Compiled statement**: *"In any graph $G$, every star center is fort-irrelevant."*
- **Discrepancy**: The statement omits an acyclicity hypothesis on $G$. While every vertex in $B_0$
  is fort-irrelevant in any finite graph (`HasDoublePendant.isFortIrrelevant` in
  [`Irrelevant.lean`](Papers/arxiv_2501_19357/Irrelevant.lean)), vertices in $B_k$ for $k \ge 1$ need not be
  fort-irrelevant when $G$ contains cycles: removing $B_0$ stars can create new leaves on a cycle
  that produce a star center in $B_1$ belonging to a minimal fort.
- **Counterexample**: Let $G$ be the 9-vertex graph on `Fin 9` with edges `0-1`, `2-1`, `3-4`,
  `5-4`, `1-6`, `1-7`, `6-7`, `4-8`, `4-7`, `8-7` (two triangles `1-6-7` and `4-8-7` sharing
  vertex `7`, with double pendants `{0, 2}` at `1` and `{3, 5}` at `4`). Then $B_0 = \{1, 4\}$,
  `starRemove G` is isomorphic to $P_3$ on `{6, 7, 8}` with center `7`, so `7` $\in B_1$ is a star
  center of $G$, yet `{2, 3, 5, 7}` is a minimal zero forcing set containing `7` (and
  `{6, 7, 8}` is a minimal fort containing `7`, complementary to the maximal failed set
  `{0, 1, 2, 3, 4, 5}`), so `7` is neither zero-forcing-irrelevant nor fort-irrelevant. Verified in
  `not_isZeroForcingIrrelevant_starCenter_counterexample` and
  `not_isFortIrrelevant_starCenter_counterexample` in [`Irrelevant.lean`](Papers/arxiv_2501_19357/Irrelevant.lean).
- **Repaired statement**: Assuming `G.IsAcyclic` (i.e., $G$ is a finite forest), every star
  center $v \in B_k$ ($k \ge 0$) is fort-irrelevant (`IsAcyclic.isFortIrrelevant_of_isStarCenter` in
  [`Irrelevant.lean`](Papers/arxiv_2501_19357/Irrelevant.lean), and the full equivalence
  `IsAcyclic.isFortIrrelevant_iff_isStarCenter` in [`WellFailedTrees.lean`](Papers/arxiv_2501_19357/WellFailedTrees.lean)).

### 2. Corollary 3.11 (`\label{cor:biggerthantwo}`, `notes_on_well_failed_15.tex`, lines 432–434)

- **Compiled statement**: *"If $w \in W$ for a minimal fort $W$ in a tree $T$, and $w$ is not a
  vertex in a double pendant, then $|W| \geq 3$."*
- **Discrepancy**: The statement omits the assumption $|V(T)| \ge 3$ excluding the one-vertex and
  two-vertex trees $P_1 = K_1$ and $P_2 = K_2$.
- **Counterexample**: For $T = P_1$ (`pathGraph 1`) or $T = P_2$ (`pathGraph 2`), the entire vertex
  set $W = V(T)$ is a minimal fort containing $w = 0$, and $0$ is not part of a double pendant, yet
  $|W| = 1 < 3$ and $|W| = 2 < 3$, respectively. Verified in
  `not_three_le_ncard_pathGraph_one_erratum` and `not_three_le_ncard_pathGraph_two_erratum` in
  [`TreeIrrelevance.lean`](Papers/arxiv_2501_19357/TreeIrrelevance.lean).
- **Repaired statement**: Adding `3 ≤ Nat.card V`, every minimal fort $W$ of a finite tree $T$
  containing a vertex $w \in W$ that is not part of a double pendant satisfies `3 ≤ W.ncard`
  (`IsMinimalFort.three_le_ncard_of_not_areDoublePendants` in
  [`TreeIrrelevance.lean`](Papers/arxiv_2501_19357/TreeIrrelevance.lean)).
