# Formalization of `arXiv:2508.00349v2`: Equivalence of Popular Matching Characterizations

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yuga Kanaya and Kenjiro Takazawa, *On the Equivalence of the
Graph-Structural and Optimization-Based Characterizations of Popular Matchings*
(`arXiv:2508.00349v2`).

## Formalization Notes

None.

## Source & Attribution

- **Title**: *On the Equivalence of the Graph-Structural and Optimization-Based Characterizations of Popular Matchings*
- **Author(s)**: Yuga Kanaya, Kenjiro Takazawa
- **Copyright**: Copyright © 2026 Yuga Kanaya, Kenjiro Takazawa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.00349 (`arXiv:2508.00349v2`); arXiv cs.GT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, preliminary theorems, structural characterizations, LP
duality/integrality derivations, and augmenting-path proofs across Sections 2–5 of `arXiv:2508.00349v2`,
for the three matching models studied in the paper:

1. **House Allocation (HA)** with strict preferences and attached last resorts;
2. **House Allocation with Ties (HAT)** with weak preferences and attached last resorts;
3. **Stable Matching with Incomplete lists (SMI)** with two-sided strict preferences.

All definitions and theorems are proved **under standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and no additional axioms or megatheorems. In particular:

- König's min-max theorem (`thm_konig`), the Dulmage–Mendelsohn properties (`lem_dm`), and
  Egerváry's matching-LP integrality theorem (`lem_int_mm`) are proved from first principles on
  bipartite simple graphs and totally unimodular incidence matrices.
- For each of HA, HAT, and SMI, the equivalence `GraphChar M ↔ OptChar M` (`graphChar_iff_optChar`)
  is proved directly by LP duality, LP integrality, Dulmage–Mendelsohn decomposition, and
  symmetric-difference augmentations without appealing to popularity (`IsPopular` or `voteDiff`).
- Concrete non-vacuity and sharpness witnesses (`witnessHA`, `hatWitness`, `smiWitness`) are
  verified to confirm joint satisfiability of hypotheses on finite intended-domain instances and the
  necessity of `GraphChar M` for the explicit dual potential constructions.

## Module Map

### Paper Modules (`Papers.arxiv_2508_00349`)

- `Papers/arxiv_2508_00349.lean`: Root barrel exporting all paper modules.
- `Papers/arxiv_2508_00349/Defs.lean`: Section 2.1 (`thm_konig`, `lem_dm`, `lem_int_mm`, matching-LP
  helpers) and Section 2.2 (`HouseAllocation`, `firstHouse`, `firstHouseSet`, `secondHouse`,
  `GraphChar`, `voteDiff`, `IsPopular`, `OptChar`).
- `Papers/arxiv_2508_00349/TiedAllocation.lean`: Section 2.3 (`HouseAllocationTies`, `firstHouses`,
  `firstGraph`, `firstMatching`, `secondHouses`, `GraphChar`, `voteDiff`, `IsPopular`, `OptChar`).
- `Papers/arxiv_2508_00349/IncompleteLists.lean`: Section 2.4 (`EdgeSign`,
  `StableMatchingIncomplete`, `alphaLabel`, `betaLabel`, `IsPlusPlusEdge`, `reducedGraph`,
  `liftMatching`, `GraphChar`, `phiLabel`, `psiLabel`, `weightZ`, `weight`, `voteDiff`,
  `IsPopular`, `OptChar`).
- `Papers/arxiv_2508_00349/HouseAllocation.lean`: Section 3 (`lem_prime_ha`, `dualStarA`, `dualStarH`,
  `lem_dual_ha`, `graphChar_imp_optChar`, `cor_wcover_ha`, `cor_ha`, `lem_int_ha`, `lem_y01_ha`,
  `lem_a0_ha`, `lem_a1_ha`, `lem_firstHouseSet_matched_ha`, `optChar_imp_graphChar`,
  `graphChar_iff_optChar`), Section 2.2 (`thm_opt_ha`, `thm_graph_ha`), and `witnessHA` witnesses.
- `Papers/arxiv_2508_00349/HouseAllocationTies.lean`: Section 4 (`lem_prime_hat`, `dualStarA`,
  `dualStarH`, `lem_dual_hat`, `graphChar_imp_optChar`, `cor_wcover_hat`, `cor_hat`, `lem_y01_hat`,
  `lem_a0_h1`, `lem_a0_hat`, `a1Prime`, `lem_cover_hat`, `lem_mf_hat`, `lem_a1_hat`,
  `optChar_imp_graphChar`, `graphChar_iff_optChar`), Section 2.3 (`thm_opt_hat`, `thm_graph_hat`),
  and `hatWitness` witnesses.
- `Papers/arxiv_2508_00349/StableMatchingDual.lean`: Subsection 5.1 (`IsPlusPlusAltPath`,
  `CloserToU`, `CloserToV`, `uEven`, `uOdd`, `vEven`, `vOdd`, `lem_disjoint`, `dualStarU`,
  `dualStarV`, `lem_dual_smi`, `graphChar_imp_optChar`, `cor_wcover_smi`, `cor_smi`).
- `Papers/arxiv_2508_00349/StableMatchingAugment.lean`: Subsection 5.2 (`symmDiffWalk`,
  `exists_matching_gt_of_alternatingCycle_plusPlus`,
  `exists_matching_gt_of_alternatingPath_unmatched_plusPlus`,
  `exists_matching_gt_of_alternatingPath_two_plusPlus`, `optChar_imp_graphChar`,
  `graphChar_iff_optChar`), Section 2.4 (`thm_opt_smi`, `thm_graph_smi`), and `smiWitness`
  witnesses.

### Supporting Reusable Library Modules (`PaperLib`)

- `PaperLib/Combinatorics/SimpleGraph/DulmageMendelsohn.lean`: Bipartite maximum matchings,
  König's min-max theorem, alternating walks, and the Dulmage–Mendelsohn decomposition.
- `PaperLib/Optimization/IntegerProgramming/BipartiteMatchingLP.lean`: General bipartite matching
  LP, total unimodularity of the bipartite incidence matrix, weak/strong LP duality, and integral
  dual optimality.
- `PaperLib/Optimization/IntegerProgramming/LeftMatchingLP.lean`: Left-perfect bipartite matching
  LP, strong duality, complementary slackness, and integral dual optimality.

## Source-to-Lean Correspondence

| Paper Location | Lean Declarations |
|:--- |:--- |
| Section 2.1 (Theorem 2.1, Lemma 2.2, Lemma 2.3) | `thm_konig`, `lem_dm`, `lem_int_mm` |
| Section 2.2 (Theorem 2.4, Theorem 2.5) | `HouseAllocation.GraphChar`, `HouseAllocation.OptChar`, `HouseAllocation.thm_graph_ha`, `HouseAllocation.thm_opt_ha` |
| Section 2.3 (Theorem 2.6, Theorem 2.7) | `HouseAllocationTies.GraphChar`, `HouseAllocationTies.OptChar`, `HouseAllocationTies.thm_graph_hat`, `HouseAllocationTies.thm_opt_hat` |
| Section 2.4 (Theorem 2.8, Theorem 2.9) | `StableMatchingIncomplete.GraphChar`, `StableMatchingIncomplete.OptChar`, `StableMatchingIncomplete.thm_graph_smi`, `StableMatchingIncomplete.thm_opt_smi` |
| Subsection 3.1 (Lemma 3.1, Lemma 3.2, Corollary 3.3, Corollary 3.4) | `HouseAllocation.lem_prime_ha`, `HouseAllocation.lem_dual_ha`, `HouseAllocation.graphChar_imp_optChar`, `HouseAllocation.cor_wcover_ha`, `HouseAllocation.cor_ha` |
| Subsection 3.2 (Lemma 3.5, Lemma 3.6, Lemma 3.7, Lemma 3.8, Lemma 3.9) | `HouseAllocation.lem_int_ha`, `HouseAllocation.lem_y01_ha`, `HouseAllocation.lem_a0_ha`, `HouseAllocation.lem_a1_ha`, `HouseAllocation.lem_firstHouseSet_matched_ha`, `HouseAllocation.optChar_imp_graphChar`, `HouseAllocation.graphChar_iff_optChar` |
| Subsection 4.1 (Lemma 4.1, Corollary 4.2, Corollary 4.3) | `HouseAllocationTies.lem_prime_hat`, `HouseAllocationTies.lem_dual_hat`, `HouseAllocationTies.graphChar_imp_optChar`, `HouseAllocationTies.cor_wcover_hat`, `HouseAllocationTies.cor_hat` |
| Subsection 4.2 (Lemma 4.4, Lemma 4.5, Lemma 4.6, Lemma 4.7, Lemma 4.8) | `HouseAllocationTies.lem_y01_hat`, `HouseAllocationTies.lem_a0_h1`, `HouseAllocationTies.lem_a0_hat`, `HouseAllocationTies.a1Prime`, `HouseAllocationTies.lem_cover_hat`, `HouseAllocationTies.lem_mf_hat`, `HouseAllocationTies.lem_a1_hat`, `HouseAllocationTies.optChar_imp_graphChar`, `HouseAllocationTies.graphChar_iff_optChar` |
| Subsection 5.1 (Lemma 5.1, Lemma 5.2, Corollary 5.3, Corollary 5.4) | `StableMatchingIncomplete.lem_disjoint`, `StableMatchingIncomplete.dualStarU`, `StableMatchingIncomplete.dualStarV`, `StableMatchingIncomplete.lem_dual_smi`, `StableMatchingIncomplete.graphChar_imp_optChar`, `StableMatchingIncomplete.cor_wcover_smi`, `StableMatchingIncomplete.cor_smi` |
| Subsection 5.2 (Cases 1–3) & Section 5 | `StableMatchingIncomplete.exists_matching_gt_of_alternatingCycle_plusPlus`, `exists_matching_gt_of_alternatingPath_unmatched_plusPlus`, `exists_matching_gt_of_alternatingPath_two_plusPlus`, `StableMatchingIncomplete.optChar_imp_graphChar`, `StableMatchingIncomplete.graphChar_iff_optChar` |
