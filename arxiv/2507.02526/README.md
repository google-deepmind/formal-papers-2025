# New Orientable Sequences (`arXiv:2507.02526v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Chris J. Mitchell and Peter R. Wild
- **Title**: *New orientable sequences*
- **Source version**: `arXiv:2507.02526v1`
  (`Orientable_tuple_construction_250703_w_bbl.tex`,
  dated 3 July 2025; published in *Acta Informatica* **63** (2026), 14)
- **Umbrella module**: [`Papers/arxiv_2507_02526.lean`](Papers/arxiv_2507_02526/) (`Papers.arxiv_2507_02526`)

## Source & Attribution

- **Title**: *New orientable sequences*
- **Author(s)**: Chris J Mitchell, Peter R Wild
- **Copyright**: Copyright © 2025 Chris J Mitchell, Peter R Wild (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.02526 (`arXiv:2507.02526v1`); DOI: https://doi.org/10.1007/s00236-026-00528-z; *Acta Informatica* **63** (2026), 14
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, constructions, lemmas, theorems, corollaries, examples, and table verifications in
`Papers.arxiv_2507_02526` are formalized and proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

- **Formalized**: All mathematical definitions, lemmas, propositions, theorems, corollaries,
  constructions, explicit witness sequences, and period-ratio bounds across Sections 1–7, together
  with machine-checked verifications of Table 1 (`table1_bounds_verified`), Tables 2 and 3
  (Example 4.7 edge set $A_5(3)$ via `table2_verified` and $A_k(n)$ period/bound entries via
  `table3_diffRange_verified`), Tables 4, 5, and 6 (Example 5.14 edge sets $E$ via
  `table4_verified` and $D^{-1}(E)$ via `table5_verified`, plus dynamic-programming evaluation of
  the Lempel-pseudoweight construction via `table6_verified`, with row $n = 5$, $k = 3$ corrected
  from `999` to `99`), and the Theorem 2.22 upper-bound entries of Table 7
  (`table7_bounds_verified`).
- **Outside formalization scope**: Prior comparison bounds cited in parentheses in Table 1
  (`[Alhakim24a, Theorem 4.11]`) and external-literature period entries cited in Section 6 Table 7
  (`[Alhakim24a]`, `[Gabric25]`) are not separately formalized.

## Module Structure

| Section / Topic | Module | Key Declarations |
| :--- | :--- | :--- |
| Sec. 1.2, 2.1, 2.2 (words & symmetry) | [`WordDefs.lean`](Papers/arxiv_2507_02526/WordDefs.lean) | `reverseWord`, `wordPrefix`, `wordSuffix`, `consWord`, `snocWord`, `IsUniformWord`, `IsAlternatingWord`, `IsSymmetricWord`, `IsAsymmetricWord`, `IsLeftSemiSymmetric`, `IsRightSemiSymmetric` |
| Sec. 1.2 (periodic/window/orientable seqs) | [`SequenceDefs.lean`](Papers/arxiv_2507_02526/SequenceDefs.lean) | `seqWindow`, `reverseSeq`, `IsWindowSequence`, `IsDeBruijnSequence`, `IsOrientableSequence` |
| Sec. 1.2, 2.1, 3.2 (de Bruijn subgraphs) | [`DeBruijnSubgraphs.lean`](Papers/arxiv_2507_02526/DeBruijnSubgraphs.lean) | `zmodDeBruijnDigraph`, `wordSubdigraph`, `asymDeBruijnDigraph`, `edgeSubgraph`, `sequenceSubgraph` |
| Sec. 3.2, 5.2 (subgraph predicates) | [`SubgraphPredicates.lean`](Papers/arxiv_2507_02526/SubgraphPredicates.lean) | `IsActiveConnected`, `IsEulerianDigraph`, `IsAntisymmetricSubgraph`, `IsAntinegasymmetricSubgraph` |
| Sec. 2.5 (Lemma 2.19 tuple counts) | [`TupleCounting.lean`](Papers/arxiv_2507_02526/TupleCounting.lean) | `card_isSymmetricWord`, `card_isAsymmetricWord`, `card_isAlternatingWord`, `tuple_counts_of_three_le` |
| Sec. 2.1–2.2 (degree constraints) | [`DegreeConstraints.lean`](Papers/arxiv_2507_02526/DegreeConstraints.lean) | `sequenceSubgraph_basic_properties`, `vertex_degree_asymDeBruijnDigraph_of_three_le`, `exists_excluded_snocWord_*`, `exists_excluded_consWord_*` |
| Sec. 2.3–2.4 (parity & interactions) | [`ParityAndInteractionConstraints.lean`](Papers/arxiv_2507_02526/ParityAndInteractionConstraints.lean) | `even_inDegree_and_outDegree_sequenceSubgraph_of_isSymmetricWord`, `odd_inDegree_and_outDegree_asymDeBruijnDigraph_*`, `constraint_interaction_*` |
| Sec. 3.2 (Eulerian walk reconstruction) | [`EulerianWalks.lean`](Papers/arxiv_2507_02526/EulerianWalks.lean) | `isEulerianDigraph_edgeSubgraph_of_isWindowSequence`, `seqOfClosedWalk`, `windowClosedWalk`, `windowSequence_correspondence` |
| Sec. 1.2, 3.2 (Theorem 3.5 correspondence) | [`OrientableCorrespondence.lean`](Papers/arxiv_2507_02526/OrientableCorrespondence.lean) | `exists_isDeBruijnSequence`, `deBruijnSequenceEulerianCircuitEquiv`, `isOrientableSequence_iff_isAntisymmetricSubgraph`, `orientableSequence_correspondence`, `orientableSequenceEulerianCircuitEquiv` |
| Sec. 4.1 (Theorem 4.4 $A_k(n)$) | [`DifferenceConstruction.lean`](Papers/arxiv_2507_02526/DifferenceConstruction.lean) | `IsDiffInHalfRange`, `diffRangeSubgraph`, `arcCount_diffRangeSubgraph`, `isAntisymmetricSubgraph_diffRangeSubgraph`, `diffRangeSubgraph_eulerian`, `exists_isOrientableSequence_diffRange` |
| Sec. 4.1 (Remark 4.5, Example 4.7, Table 2) | [`DifferenceBoundaryAndExamples.lean`](Papers/arxiv_2507_02526/DifferenceBoundaryAndExamples.lean) | `isEulerianDigraph_diffRangeSubgraph_two`, `not_isActiveConnected_diffRangeSubgraph_of_le_four`, `example47Period`, `example47Seq`, `isOrientableSequence_example47Seq`, `table2Triples`, `table2_verified`, `mem_table2Triples_iff_adj` |
| Sec. 4.2 (variants $C_k(n)$, $A_k(n, t)$) | [`DifferenceVariants.lean`](Papers/arxiv_2507_02526/DifferenceVariants.lean) | `oddDiffSubgraph`, `oddDiffSubgraph_eulerian`, `oddDiffSubgraph_ne_diffRangeSubgraph`, `windowSumDiffSubgraph`, `windowSumDiffSubgraph_eulerian`, `windowSumDiffSubgraph_ne_diffRangeSubgraph` |
| Sec. 5.1 (Lemma 5.2 Lempel map $D_\beta$) | [`LempelHomomorphism.lean`](Papers/arxiv_2507_02526/LempelHomomorphism.lean) | `allZModWords`, `lempelMap`, `lempelDiff`, `lempelDigraphHom`, `lempelReconstruct`, `surjective_lempelMap_iff_coprime`, `card_preimage_lempelMap_eq_iff_coprime` |
| Sec. 5.2 (Lemma 5.4, Example 5.5) | [`LempelPullbackAndExample.lean`](Papers/arxiv_2507_02526/LempelPullbackAndExample.lean) | `lempelPullback`, `isAntisymmetricSubgraph_lempelPullback`, `lempelPullback_antisymmetric_and_balanced`, `example55Pullback_iff_mem`, `example55Seq`, `isOrientableSequence_example55Seq` |
| Sec. 5.3 (Theorem 5.7 pseudoweight) | [`PseudoweightConstruction.lean`](Papers/arxiv_2507_02526/PseudoweightConstruction.lean) | `symbolPseudoweight`, `pseudoweight`, `doublePseudoweight`, `pseudoweightSubgraph`, `isAntinegasymmetricSubgraph_pseudoweightSubgraph`, `pseudoweightCount`, `pseudoweightSubgraph_corollary` |
| Sec. 5.4 (Theorem 5.11, Example 5.14, Tables 4–5) | [`LempelConnectivity.lean`](Papers/arxiv_2507_02526/LempelConnectivity.lean) | `inDegree_and_outDegree_lempelPullback_pseudoweight_eq_zero_iff`, `isActiveConnected_lempelPullback_pseudoweightSubgraph`, `exists_isOrientableSequence_from_pseudoweight`, `example514Period`, `example514Seq`, `isOrientableSequence_example514Seq`, `table4_verified`, `table5_verified` |
| Sec. 2.6 (Lemma 2.20 excluded sets) | [`ExcludedEdgeBounds.lean`](Papers/arxiv_2507_02526/ExcludedEdgeBounds.lean) | `excludedEdges`, `two_mul_add_card_excludedEdges`, `excludedOutUnequal`, `excludedInUnequal`, `excludedOutParity`, `excludedInParity`, `sequenceSubgraph_arcCount_le_highLevel` |
| Sec. 2.7 (intersection bounds) | [`ExcludedEdgeIntersections.lean`](Papers/arxiv_2507_02526/ExcludedEdgeIntersections.lean) | `card_inter_excludedOutUnequal_excludedInUnequal_*`, `card_inter_excludedOutUnequal_excludedInParity_*`, `card_inter_excludedOutParity_excludedInUnequal_*`, `card_inter_excludedOutParity_excludedInParity_*` |
| Sec. 2.7–2.8 (Theorem 2.22, Table 1) | [`PeriodUpperBounds.lean`](Papers/arxiv_2507_02526/PeriodUpperBounds.lean) | `osPeriodBoundNum`, `osPeriodBound`, `IsOrientableSequence.period_le_osPeriodBound`, `os_period_upper_bound`, `not_exists_isOrientableSequence_two_two`, `not_exists_isOrientableSequence_two_three`, `table1_bounds_verified` |
| Sec. 4.1, 5.4, 6 (optimality & Tables 3, 6, 7) | [`OptimalityAndTables.lean`](Papers/arxiv_2507_02526/OptimalityAndTables.lean) | `exists_optimal_isOrientableSequence_two_diffRange`, `exists_optimal_isOrientableSequence_three_diffRange`, `table3_diffRange_verified`, `pseudoweightCount_two_eq`, `exists_optimal_isOrientableSequence_three_pseudoweight`, `pseudoweightCount_three_odd_eq`, `exists_optimal_isOrientableSequence_four_odd_pseudoweight`, `pwDP`, `pseudoweightCount_eq_pwDP`, `table6_verified`, `table7_bounds_verified` |
| Sec. 7 & Discrepancy witnesses | [`RatioBoundsAndErrata.lean`](Papers/arxiv_2507_02526/RatioBoundsAndErrata.lean) | `two_mul_period_lt_pow`, `two_mul_osPeriodBound_lt_pow`, `pseudoweightCount_le_pow_of_odd`, `pseudoweightCount_le_two_mul_pow`, `diffRange_period_ratio_gt_*`, `pseudoweight_period_ratio_gt_*`, `not_isOrientableSequence_example514_five_three`, `not_exists_isOrientableSequence_three_five_999` |

## Formalization Notes

Three minor statement and tabular discrepancies in `arXiv:2507.02526v1`
(`Orientable_tuple_construction_250703_w_bbl.tex`) have compiling
standard-Lean-axioms counterexamples and sharp repaired theorems in `Papers.arxiv_2507_02526`:

1. **Section 4.1, Remark 4.5 (`Orientable_tuple_construction_250703_w_bbl.tex:1014-1023`, `arXiv:2507.02526v1`)**:
   Line 1015 states without an order restriction that "$A_k(n)$ is not connected if $k < 5$" under
   the standing bounds $n \ge 2$ and $k \ge 3$ of Definition 4.1. At the boundary order $n = 2$,
   every vertex $u \in \mathbb{Z}_k^1$ has unique outgoing arc $(u, u + 1)$ in $A_k(2)$, so
   $A_k(2)$ is a single directed $k$-cycle and is strongly connected and Eulerian for every
   $k \ge 3$ including $k \in \{3, 4\}$
   (`Papers.arxiv_2507_02526.isStronglyConnected_diffRangeSubgraph_two`,
   `Papers.arxiv_2507_02526.isEulerianDigraph_diffRangeSubgraph_two`,
   `Papers.arxiv_2507_02526.isEulerianDigraph_diffRangeSubgraph_three_two`,
   `Papers.arxiv_2507_02526.isEulerianDigraph_diffRangeSubgraph_four_two`). Under the sharp
   restriction $n \ge 3$ and $k \in \{3, 4\}$, $A_k(n)$ fails to be strongly connected,
   active-connected, or Eulerian (`not_isStronglyConnected_diffRangeSubgraph_of_le_four`,
   `not_isActiveConnected_diffRangeSubgraph_of_le_four`,
   `not_isEulerianDigraph_diffRangeSubgraph_of_le_four`, with explicit $n = 3$ witnesses
   `not_isActiveConnected_diffRangeSubgraph_three_three`,
   `not_isEulerianDigraph_diffRangeSubgraph_three_three`,
   `not_isActiveConnected_diffRangeSubgraph_four_three`,
   `not_isEulerianDigraph_diffRangeSubgraph_four_three`).

2. **Section 5.4, Example 5.14 (`Orientable_tuple_construction_250703_w_bbl.tex:1406-1416`, `arXiv:2507.02526v1`)**:
   In specializing Corollary 5.12 to $k = 3$ and $n = 3$ (with $10$ ternary $3$-tuples in Table 4
   and $30$ ternary $4$-tuples in Table 5), line 1414 prints $\mathcal{OS}_5(3)$ where
   $\mathcal{OS}_3(4)$ is intended. Read literally as an $\mathcal{OS}_5(3)$, the period-$30$
   sequence `[01201 21202 01012 22011 20011 12200]` repeats the $3$-tuple `[0, 1, 2]` at positions
   $0$ and $3$ (`Papers.arxiv_2507_02526.not_isOrientableSequence_example514_five_three`).
   Formalized with the intended alphabet and order, `example514Seq` is verified to be a genuine
   $\mathcal{OS}_3(4)$ of period $30$ whose edge-subgraph equals
   `lempelPullback 3 3 (pseudoweightSubgraph 3 3)` (`isOrientableSequence_example514Seq`,
   `isOrientableSequence_and_edgeSubgraph_example514Seq`).

3. **Section 5.4, Table 6 (`Orientable_tuple_construction_250703_w_bbl.tex:1472`, `arXiv:2507.02526v1`)**:
   In Table 6 (row $n = 5$, column $k = 3$), the parenthesized Theorem 2.22 upper bound prints
   `(999)` instead of `(99)` ($(3^5 - 3\cdot 3^3 - 2\cdot 3^2 + 3^3 + 3\cdot 3^2)/2 = 99$,
   matching Table 1 and Table 7).
   `Papers.arxiv_2507_02526.not_exists_isOrientableSequence_three_five_999` proves
   `osPeriodBound 3 5 = 99 ∧ osPeriodBound 3 5 ≠ 999` and nonexistence of any period-$999$
   $\mathcal{OS}_3(5)$, while `os_period_upper_bound`, `table1_bounds_verified`,
   `table6_verified`, and `table7_bounds_verified` establish and verify the repaired bound `99`.

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2507_02526
```
