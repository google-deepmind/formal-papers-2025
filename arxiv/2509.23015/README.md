# A note on the structural stability of almost one-to-one maps

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A note on the structural stability of almost one-to-one maps*
- **Author(s)**: María Isabel Cortez, Till Hauser
- **Copyright**: Copyright © 2025 María Isabel Cortez, Till Hauser (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.23015 (`arXiv:2509.23015v1`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, characterizations, counterexamples, propositions, and main theorems from Sections 1–4 of `arXiv:2509.23015v1`, proved unconditionally in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). It includes complete proofs of the cited literature results in Theorem 1.1 (Ditor–Eifler on openness of measure pushforwards, Glasner on metrizable semi-openness, and Vietoris hyperspace equivalences for openness, semi-openness, and irreducibility), Milman's partial converse to the Krein–Milman theorem (Lemma 2.2), and the three open questions in Question 1.3 and Remark 4.4 alongside their affirmative resolutions for compact metrizable domains.

## Section-to-Module Mapping

| Paper section / result | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1: semi-open, injectivity points, almost one-to-one, irreducible, minimal factors, metrizable coincidence | `Papers/arxiv_2509_23015/MapProperties.lean` | `IsSemiOpenMap`, `IsInjectivityPoint`, `injectivityPoints`, `IsAlmostOneToOne`, `isSemiOpenMap_iff_forall_dense_preimage`, `isIrreducibleMap_iff_isAlmostOneToOne`, `isSemiOpenMap_of_isMinimal_equivariant`, `isAlmostOneToOne_iff_dense_image_of_isMinimal` |
| Section 1: Alexandroff double-arrow counterexample; Sections 1 & 4: clamping counterexample | `Papers/arxiv_2509_23015/Counterexamples.lean` | `DoubleArrow`, `doubleArrowProj`, `isIrreducibleMap_doubleArrowProj`, `not_isAlmostOneToOne_doubleArrowProj`, `exists_irreducible_not_isAlmostOneToOne`, `clampZero`, `collapseToZero`, `example_clampZero_collapseToZero`, `example_nonemptyCompacts_map_clampZero` |
| Section 1, 2 (Prop 2.4), 3 (Prop 3.1): Vietoris hyperspace $\mathcal{H}(X)$ and $\mathcal{H}(\pi)$ stability | `Papers/arxiv_2509_23015/HyperspaceMaps.lean` | `closedsHomeomorphNonemptyCompacts`, `nonemptyCloseds_compact_t2_and_metrizable_iff`, `vietorisNonemptyOpenBasis`, `isOpenMap_nonemptyCompacts_map_iff`, `isSemiOpenMap_nonemptyCompacts_map_iff`, `isIrreducibleMap_nonemptyCompacts_map_iff`, `isAlmostOneToOne_nonemptyCompacts_map` |
| Section 1 & Lemma 2.2: Milman's theorem, $\mathcal{M}(X)$, Banach–Alaoglu compactness, metrizability, $\mathcal{M}(\pi)$ | `Papers/arxiv_2509_23015/MeasureSpace.lean` | `milman_extremePoints_subset_closure`, `RegularProbabilityMeasure`, `toWeakDual`, `diracProbMeasure`, `diracConvexHull`, `metrizableSpace_regularProbabilityMeasure_iff`, `measureMap`, `continuous_measureMap`, `surjective_measureMap` |
| Section 2 (Props 2.1, 2.3), Section 3 (Prop 3.1): $\mathcal{M}_i$, $\mathcal{M}_a^\Leftarrow$, $\mathcal{M}_a^m$, $\mathcal{M}_s^\Rightarrow$ | `Papers/arxiv_2509_23015/MeasureMaps.lean` | `isIrreducibleMap_measureMap_iff`, `isAlmostOneToOne_measureMap`, `isAlmostOneToOne_measureMap_iff_of_metrizable`, `isSemiOpenMap_of_measureMap` |
| Theorem 1.1 ($\mathcal{M}_o$, $\mathcal{M}_s^m$): Ditor–Eifler and Glasner theorems | `Papers/arxiv_2509_23015/MeasureOpenMaps.lean` | `isOpenMap_measureMap_iff`, `isSemiOpenMap_measureMap_iff_of_metrizable` |
| Section 4 (Props 4.1, 4.2): products, composition, decomposition | `Papers/arxiv_2509_23015/ProductsAndComposition.lean` | `injectivityPoints_pi_map`, `isAlmostOneToOne_pi_map_iff`, `isIrreducibleMap_pi_map_iff`, `isOpenMap_pi_map_iff`, `isSemiOpenMap_pi_map_iff`, `composition_decomposition_properties` |
| Theorems 1.1–1.2, Question 1.3, Props 3.1, 4.1, Remark 4.4, witnesses | `Papers/arxiv_2509_23015/MainResults.lean` | `literature_hyperspace_and_measure_stability`, `irreducible_and_almostOneToOne_stability`, `QuestionSemiOpenMeasureMap`, `QuestionAlmostOneToOneMeasureMap`, `QuestionAlmostOneToOneHyperspaceMap`, `QuestionAlmostOneToOneComp`, `example_measureMap_id_unitInterval`, `example_measureMap_clampZero` |
| Root umbrella export | `Papers/arxiv_2509_23015.lean` | Re-exports all eight submodules in `Papers.arxiv_2509_23015` |
