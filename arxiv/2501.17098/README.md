# Automorphism Groups of Measures on the Cantor Space. Part I: Good Measures and Rokhlin Properties

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michal Doucha, Dominik Kwietniak, Maciej Malicki, and Piotr Niemiec, *Automorphism groups of measures on the Cantor space. Part I: Good measures and Rokhlin properties* (`arXiv:2501.17098v1`, DOI: `10.1090/proc/17680`, *Proceedings of the American Mathematical Society*, 2026).

## Source & Attribution

- **Title**: *Automorphism groups of measures on the Cantor space. Part I: Good measures and Rokhlin properties*
- **Author(s)**: Michal Doucha, Dominik Kwietniak, Maciej Malicki, Piotr Niemiec
- **Copyright**: Copyright © 2026 Michal Doucha, Dominik Kwietniak, Maciej Malicki, Piotr Niemiec (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.17098v1 (`arXiv:2501.17098v1`); DOI: https://doi.org/10.1090/proc/17680; Proceedings of the American Mathematical Society
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Module Map

- `Papers/arxiv-2501.17098.lean` — Root entry point re-exporting the 16 submodules below.
- `Papers/arxiv-2501.17098/Preliminaries.lean` — Group-like, $\mathbb{Q}$-like, and ring-like subsets of $[0, 1]$, density in $[0, 1]$, common finite partition refinements (Lemma 2.1), categorical directedness/amalgamation/cofinal/weak amalgamation notions, and existence of Fraïssé chains.
- `Papers/arxiv-2501.17098/PolishRokhlin.lean` — Rokhlin and strong Rokhlin properties in Polish groups, Effros–Pettis $G_\delta$ theorem for dense non-meager conjugacy classes, and Rosendal's non-meager conjugacy class criterion.
- `Papers/arxiv-2501.17098/GoodMeasures.lean` — Cantor space `CantorSpace := ℕ → Bool`, Polish measure-preserving homeomorphism group `MeasurePreservingHomeo μ`, clopen values set $V_\mu$, subset condition, automatic nonatomicity of full measures satisfying the subset condition (Proposition 3.1), Akin's group-likeness theorem, and the countable amalgamation category $\mathcal{F}_V$.
- `Papers/arxiv-2501.17098/GoodMeasureHelpers.lean` — Real-valued clopen measure arithmetic, projective cylinder extensions, homeomorphism invariance, and back-and-forth conjugacy lemmas for good measures.
- `Papers/arxiv-2501.17098/PartitionBackAndForth.lean` — Cylinder partitions, refining clopen partition isomorphism chains, and subdivision refinements.
- `Papers/arxiv-2501.17098/Ultrahomogeneous.lean` — Partial $\mu$-isomorphisms, ultrahomogeneous measures, and maximal measures (Definition 3.2).
- `Papers/arxiv-2501.17098/FraisseMeasure.lean` — Fraïssé inverse limit measures (Proposition 3.3), Akin's uniqueness theorem for good measures, and the characterization of good measures as full maximal ultrahomogeneous measures (Theorem 3.4 / Theorem A).
- `Papers/arxiv-2501.17098/ExamplesAndGenericity.lean` — Non-maximal ultrahomogeneous mixture of $3$-adic and irrational-rotation measures (Example 3.5) and ultrahomogeneous measure with trivial automorphism group (Example 3.6).
- `Papers/arxiv-2501.17098/GenericGoodMeasures.lean` — Weak* vs. strong descriptive complexity of $\mathrm{Full}(V)$ and good-measure conjugacy classes (Proposition 3.7).
- `Papers/arxiv-2501.17098/BalancedMatrices.lean` — Equi-summed, balanced, and cycle matrices, cycle decomposition (Lemma 4.1), categories $\mathcal{M}_V$ and $\mathcal{C}_V$, and cofinality of $\mathcal{C}_V$ in $\mathcal{M}_V$ (Corollary 4.2).
- `Papers/arxiv-2501.17098/MatrixTopologyAndLifts.lean` — Compact-open basis neighborhoods $[A]$ and $\pi$-lifts (Proposition 4.3), going-up lemma for cycle matrices (Lemma 4.4), and reverse projection from Fraïssé chains (Lemma 4.5).
- `Papers/arxiv-2501.17098/RokhlinCriteria.lean` — Conjugacy transfer in $[A]$ (Lemma 4.6), nonemptiness of $[A]$ (Corollary 4.7), directedness of $\mathcal{M}_V$ iff the Rokhlin property (Theorem 4.8), weak amalgamation and non-meager conjugacy classes (Theorem 4.9), and the strong Rokhlin criterion (Corollary 4.10).
- `Papers/arxiv-2501.17098/CycleTuples.lean` — Cycle tuple categories $\mathcal{C}_V^v$, concatenation and multiplicity scaling, and categorical bridge to $\mathcal{C}_V$.
- `Papers/arxiv-2501.17098/CofinalAmalgamation.lean` — Characterization of cofinal amalgamation of $\mathcal{C}_V$ via directed summands (Proposition 5.1).
- `Papers/arxiv-2501.17098/RationalGoodMeasures.lean` — Rokhlin property for ring-like $V_\mu$ (Lemma 5.2), denominator divisibility (Lemma 5.4, Corollaries 5.5–5.6), classification of rational-valued good measures (Theorem 5.7 / Theorem B), and the prime-exponent criterion (Corollary 5.8).
- `Papers/arxiv-2501.17098/NonRationalDichotomy.lean` — Characterization of $\mathbb{Q}$-like sets (Lemma 5.9), amalgamation of $\mathcal{C}_V$ for $\mathbb{Q}$-like $V$ (Theorem 5.10), strong Rokhlin property for $\mathbb{Q}$-like $V$ (Corollary 5.11), and the rescaling dichotomy for non-$\mathbb{Q}$-like sets (Proposition 5.12).

## Key Formalized Results

All declarations below reside in `namespace Papers.arxiv_2501_17098`:

- **Lemma 2.1**: `IsGroupLike.exists_common_partition`
- **Proposition 3.1**: `isGoodMeasure_of_isOpenPosMeasure_and_hasSubsetCondition`
- **Proposition 3.3**: `countable_measPartition`, `directed_measPartition`, `amalgamation_measPartition`, `exists_maximal_ultrahomogeneous_measure`
- **Theorem A / Theorem 3.4**: `isGoodMeasure_iff_maximal_and_ultrahomogeneous`
- **Example 3.5**: `example_nonGood_ultrahomogeneous`, `example_nonGood_ultrahomogeneous_not_transitive`
- **Example 3.6**: `example_ultrahomogeneous_trivial_homeo`
- **Proposition 3.7**: `polishSpace_strongFullTopology`, `strongFullTopology_le_induced`, `isFSigmaDelta_fullValuesSet`, `isFSigmaDelta_conjugacyClass_weakStar`, `dense_conjugacyClass_weakStar`, `isGδ_conjugacyClass_strongFullTopology`, `dense_conjugacyClass_strongFullTopology`, `unique_dense_Gδ_orbit_strongFullTopology`
- **Lemma 4.1 & Corollary 4.2**: `IsEquiSummed.exists_cycle_decomposition`, `isCofinalSubcat_isCyclePartMatrix`
- **Proposition 4.3, Lemmas 4.4–4.6, Corollary 4.7**: `isTopologicalBasis_matrixCompatSet`, `isTopologicalBasis_piLift`, `exists_lift_of_isCyclePartMatrix`, `exists_reverseProjection_of_fraisse`, `conj_mem_matrixCompatSet_of_hom`, `matrixCompatSet_nonempty`
- **Theorems 4.8–4.9 & Corollary 4.10**: `isDirectedCat_balancedPartMatrix_iff_hasRokhlinProperty`, `exists_nonmeager_conjugacyClass_of_hasWeakAmalgamation`, `hasStrongRokhlinProperty_of_isDirectedCat_and_hasWeakAmalgamation`
- **Proposition 5.1**: `hasCofinalAmalgamation_cyclePartMatrix_iff`
- **Lemmas 5.2 & 5.4, Corollaries 5.5–5.6**: `hasRokhlinProperty_of_isRingLike`, `div_nat_mem_of_hasRokhlinProperty`, `eq_zero_one_or_isModuleLike_of_hasRokhlinProperty`, `not_hasRokhlinProperty_of_rat_subset_not_isQLike`
- **Theorem B / Theorem 5.7 & Corollary 5.8**: `hasStrongRokhlinProperty_iff_hasRokhlinProperty_iff_isRingLike`, `hasStrongRokhlinProperty_iff_primeSupExp`
- **Lemma 5.9, Theorem 5.10, Corollary 5.11 & Proposition 5.12**: `isQLike_iff_rat_subset_and_hasRokhlinProperty`, `hasAmalgamation_cyclePartMatrix_of_isQLike`, `hasStrongRokhlinProperty_of_isQLike`, `dichotomy_rescaledValues_rokhlin`
