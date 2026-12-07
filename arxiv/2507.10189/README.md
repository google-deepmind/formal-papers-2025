# A New Look at Twin Reduction (`arXiv:2507.10189`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peter J. Cameron, *"A new look at twin reduction"* (`arXiv:2507.10189`),
all modules proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`)
strictly inside `namespace Papers.arxiv_2507_10189`.

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *A new look at twin reduction*
- **Author(s)**: Peter J. Cameron
- **Copyright**: Copyright © 2025 Peter J. Cameron (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.10189 (`arXiv:2507.10189v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **every** formal definition, lemma, proposition, theorem, extremal case,
and concrete Figure 1 example in Sections 1–4 of `twins.tex`
(staged from `arXiv:2507.10189`, publication date 2025-07-14):

- **Included**:
  - Section 1 (including Figure 1): open/closed twin exclusivity, the mutual-twin equivalence
    `twinEquiv`, embeddings of direct products of symmetric groups on twin classes into `G ≃g G`,
    quotient graphs `quotientGraph` and modular setoids `IsModularSetoid`, partition-merging and
    vertex-deletion twin reductions together with their equivalence, and the `4`-vertex `pawGraph`
    witness showing reduction steps create new twins.
  - Section 2 (Theorem 2.1 and Proposition 2.2): 1-vertex complement/disjoint-union generation
    (`IsComplUnionGenerated`), the five-way `List.TFAE` equivalence characterizing finite nonempty
    cographs (`tfae_cograph_characterizations`), sibling partitions (`IsSiblingPartition`),
    localization of twins within parts, and invariance of sibling partitions along twin reduction.
  - Section 3 (Theorem 3.1 and extremal cases): lattice join of partitions via `joinPartGraph`,
    closure of sibling partitions under arbitrary and finite joins (`isSiblingPartition_sSup`,
    `IsSiblingPartition.sup`), the unique maximal sibling partition `maxSiblingPartition`, exact
    coincidence with complete twin reduction (`isCompleteTwinReduction_iff_eq_maxSiblingPartition`),
    isomorphism uniqueness of complete vertex-deletion twin reductions, complement/isomorphism
    symmetries, extremal cases (`⊥` for twin-free, `⊤` for cographs), and separating witnesses.
  - Section 4 (Theorem 4.1 and extremal cases): the canonical normal subgroup
    `siblingFixSubgroup G ≤ (G ≃g G)`, the normal series `siblingNormalSeries G` (with terms normal
    in both `siblingFixSubgroup G` and `G ≃g G`) built from alternating open-twin and closed-twin
    reduction stages whose factors are direct products of symmetric groups over fiber-isomorphism
    classes (`stageFiberEquiv`), injective embedding of `(G ≃g G) ⧸ siblingFixSubgroup G` into the
    automorphism group of the twin-free quotient graph `quotientGraph G (maxSiblingPartition G)`,
    extremal cases (`⊥` and `⊤`), and concrete finite-graph witnesses.
- **Informal prose omitted**:
  - The brief Section 3 remark noting that a random graph is almost surely twin-free.
  - The closing Section 4 remarks, two open questions on commuting/generating/power graphs of
    finite groups, and the cited external calculation (`M₁₁`) in Biswas–Cameron–Das–Dey (2024).

## Section-to-Module Mapping

| Source section (`twins.tex`) | Module | Key declarations |
|:--- |:--- |:--- |
| Section 1 & Figure 1 (lines 22–87) | [`Basic.lean`](Papers/arxiv_2507_10189/Basic.lean) | `not_isFalseTwin_and_isTrueTwin_of_vertex`, `areTwins_trans_of_ne`, `twinEquiv`, `swapTwinsIso`, `twinClassPermToAut`, `twinClassPermToAut_injective`, `mem_range_twinClassPermToAut_iff`, `quotientGraph`, `IsModularSetoid`, `mergeParts`, `TwinReductionStep`, `TwinReductionReachable`, `IsCompleteTwinReduction`, `TwinDeleteStep`, `TwinDeleteReachable`, `IsCompleteTwinDeleteReduction`, `exists_isCompleteTwinDeleteReduction_of_quotient`, `exists_isCompleteTwinReduction_of_delete`, `pawGraph`, `pawGraph_step1_new_open_twins`, `pawGraph_step2_new_closed_twins`, `isCompleteTwinReduction_pawGraph_top` |
| Section 2 (lines 88–135) | [`Cographs.lean`](Papers/arxiv_2507_10189/Cographs.lean) | `IsComplUnionGenerated`, `IsCograph.isComplUnionGenerated`, `isCograph_of_twinDeleteReachable_ncard_eq_one`, `isCograph_of_twinReductionReachable_top`, `IsCograph.isCompleteTwinReduction_top`, `tfae_cograph_characterizations`, `IsSiblingPartition`, `isSiblingPartition_iff_uniform`, `IsSiblingPartition.areTwins_iff_induce`, `mergeParts_preserves_isSiblingPartition`, `TwinReductionReachable.isSiblingPartition` |
| Section 3 (lines 136–224) | [`MainTheorem.lean`](Papers/arxiv_2507_10189/MainTheorem.lean) | `setoid_le_iff_subset_part`, `joinPartGraph`, `joinPartGraph_reachable_iff_sup`, `IsSiblingPartition.not_rel_of_p4`, `isSiblingPartition_sSup`, `IsSiblingPartition.sup`, `maxSiblingPartition`, `isGreatest_isSiblingPartition`, `not_hasTwinPair_quotientGraph_maxSiblingPartition`, `isCompleteTwinReduction_iff_eq_maxSiblingPartition`, `IsCompleteTwinReduction.unique`, `IsCompleteTwinDeleteReduction.nonempty_iso`, `maxSiblingPartition_eq_bot_iff`, `maxSiblingPartition_eq_top_iff`, `maxSiblingPartition_compl`, `Iso.quotientGraphMaxSiblingPartition` |
| Section 4 (lines 226–254) | [`Automorphism.lean`](Papers/arxiv_2507_10189/Automorphism.lean) | `quotientActionHom`, `partFixSubgroup`, `maxSiblingPartitionAutHom`, `siblingFixSubgroup`, `quotientMaxSiblingActionHom`, `quotientMaxSiblingActionHom_injective`, `exists_injective_hom_aut_twinFree`, `openTwinEquiv`, `closedTwinEquiv`, `liftSetoid`, `stageSetoid`, `stageSetoid_two_mul_card_eq_maxSiblingPartition`, `partFixSubgroupMulEquivOfLe`, `fiberIsoRefinement`, `liftStepFactorMulEquiv`, `seriesSubgroup`, `seriesSubgroupZeroMulEquiv`, `seriesSubgroupSuccFactorMulEquiv`, `siblingNormalSeries`, `siblingNormalSeries_factor_isDirectProductPerm`, `siblingFixSubgroup_normal_series_and_quotient_embedding`, `siblingFixSubgroup_eq_bot_iff`, `IsCograph.siblingFixSubgroup_eq_top` |
| Umbrella re-export | [`../arxiv-2507.10189.lean`](Papers/arxiv_2507_10189/) | Re-exports `Basic`, `Cographs`, `MainTheorem`, and `Automorphism` |
