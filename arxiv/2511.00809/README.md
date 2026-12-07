# An Elementary Approach to MacWilliams Extension Property and Constant Weight Code with Respect to Weighted Hamming Metric

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2511.00809v1` by Yang Xu, Haibin Kan, and Guangyue Han.

## Source & Attribution

- **Title**: *An Elementary Approach to MacWilliams Extension Property and Constant Weight Code with Respect to Weighted Hamming Metric*
- **Author(s)**: Yang Xu, Haibin Kan, Guangyue Han
- **Copyright**: Copyright © 2025 Yang Xu, Haibin Kan, Guangyue Han (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.00809 (`arXiv:2511.00809v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, proposition, lemma, theorem, and remark of `arXiv:2511.00809v1` is formalized inside `namespace Papers.arxiv_2511_00809` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Section 2, Equations (2.1)–(2.4) | `Papers/arxiv-2511.00809/Defs.lean` | `supp`, `chi`, `subspaceChi`, `coe_subspaceChi_eq_subcodeSupport`, `card_subspaceChi_eq_ncard_subcodeSupport`, `orthogonalSubspace` (via `Submodule.euclideanDual`), `colMap` |
| Section 2.1, Equations (2.5)–(2.6) & metric | `Papers/arxiv-2511.00809/Defs.lean` | `wt`, `setWt`, `subspaceWt`, `subspaceWt_const_one`, `weightedHammingDist`, `weightedHammingMetricSpace`, `weightedHammingDist_const_one` |
| Section 2.1, Definition 2.1 | `Papers/arxiv-2511.00809/Defs.lean` | `PreservesWeight`, `IsWeightIsometry`, `IsWeightIsometry.toLinearEquiv`, `SatisfiesMEP`, `IsTransitiveWeight` |
| Section 2.1, Definition 2.2 | `Papers/arxiv-2511.00809/Defs.lean` | `LocallyEquivalent`, `GloballyEquivalent`, `GloballyEquivalent.locallyEquivalent` |
| Section 2.1, Definition 2.3 | `Papers/arxiv-2511.00809/Defs.lean` | `IsConstantWeightCode`, `isConstantWeightCode_const_one_iff_exists_isEquidistantCode` |
| Section 2.1, Definition 2.4 | `Papers/arxiv-2511.00809/Defs.lean` | `SatisfiesUDP`, `SatisfiesSingleUDP`, `satisfiesSingleUDP_const_one` |
| Section 2.2, $q$-binomials & subspace count | `Papers/arxiv-2511.00809/LocalEquivalence.lean` | `qBinom_cast_real_eq_ite_prod`, `card_subspaces_containing_eq_qBinom` |
| Section 2.2 & Section 3, Proposition 2.1 (Eqs. 2.7–2.8) | `Papers/arxiv-2511.00809/LocalEquivalence.lean` | `sum_wt_subspace_eq`, `sum_wt_subspace_eq_zpow`, `sum_wt_subspace_eq_card_mul`, `sum_subspaceWt_containing_eq` |
| Section 2.2 & Section 3, Theorem 2.1 (Eq. 2.9, Eqs. 3.1–3.2) | `Papers/arxiv-2511.00809/LocalEquivalence.lean` | `LocallyEquivalent.subspaceWt_map_eq`, `locallyEquivalent_of_subspaceWt_map_eq`, `subspaceWt_map_basis_subspace_eq`, `locallyEquivalent_iff_sum_colMap_mem_line_eq` |
| Section 3, Lemma 3.1 | `Papers/arxiv-2511.00809/ExtensionProperty.lean` | `isWeightIsometry_iff_exists_equiv_supp`, `isWeightIsometry_iff_exists_monomialEquiv` (via `TauCeti.monomialEquiv`) |
| Section 2.2 & Section 3, Theorem 2.2 | `Papers/arxiv-2511.00809/ExtensionProperty.lean` | `LocallyEquivalent.globallyEquivalent_of_satisfiesUDP` |
| Section 2.2 & Section 3, Theorem 2.3 | `Papers/arxiv-2511.00809/ExtensionProperty.lean` | `SatisfiesMEP.isTransitiveWeight`, `IsTransitiveWeight.satisfiesSingleUDP`, `SatisfiesSingleUDP.satisfiesMEP`, `satisfiesMEP_iff_isTransitiveWeight`, `satisfiesMEP_iff_satisfiesSingleUDP`, `isTransitiveWeight_iff_satisfiesSingleUDP`, `SatisfiesMEP.globallyEquivalent_of_locallyEquivalent`, `satisfiesMEP_iff_locallyEquivalent_imp_globallyEquivalent` |
| Section 2.2, Remark 2.1 | `Papers/arxiv-2511.00809/ExtensionProperty.lean` | `locallyEquivalent_const_one_imp_globallyEquivalent`, `satisfiesMEP_const_one`, `isTransitiveWeight_const_one`, `macWilliams_extension_hamming`, `hammingNorm_eq_imp_exists_monomialEquiv`, `remark2_1_weight`, `not_satisfiesMEP_remark2_1_weight`, `remark2_1_local_udp_witness` |
| Section 2.3 & Section 3, Proposition 2.2 | `Papers/arxiv-2511.00809/ConstantWeightCode.lean` | `IsConstantWeightCode.subspaceWt_eq_of_finrank_eq`, `isConstantWeightCode_of_subspaceWt_eq_of_finrank_eq` |
| Section 2.3 & Section 3, Theorem 2.4 (Eqs. 2.10–2.12, Eqs. 3.3–3.4) | `Papers/arxiv-2511.00809/ConstantWeightCode.lean` | `subspaceWt_generatedBy_subspace_eq`, `sum_omega_colMap_mem_subspace_eq`, `subspaceWt_eq_of_sum_colMap_mem_line_eq`, `isConstantWeightCode_iff_exists_sum_colMap_mem_line_eq`, `isConstantWeightCode_of_card_colMap_mem_line_weight_eq`, `card_colMap_mem_line_weight_eq_of_isConstantWeightCode` |
| Section 2.3, Remark 2.2 | `Papers/arxiv-2511.00809/ConstantWeightCode.lean` | `IsEquidistantCode.ncard_subcodeSupport_eq_of_finrank_eq`, `exists_isEquidistantCode_of_ncard_subcodeSupport_eq`, `card_colMap_mem_line_eq_const_of_isEquidistantCode`, `exists_isMonomialEquivalent_replicatedSimplexCode_of_isEquidistantCode`, `mem_replicatedSimplexCode_iff_exists_mem_euclideanDual_projectiveHammingCode`, `isMonomialEquivalent_replicatedSimplexCode_one_zero_dual_projectiveHammingCode`, `isEquidistantCode_of_isMonomialEquivalent_replicatedSimplexCode` |
| Non-vacuity & sharpness witnesses | `Papers/arxiv-2511.00809/Examples.lean` | `witness_constantWeightCode_and_mep`, `witness_nonConst_constantWeightCode_and_mep`, `counterexample_nonUDP_constantWeightCode_violates_2_12` |
