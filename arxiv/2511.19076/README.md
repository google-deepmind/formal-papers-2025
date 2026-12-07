# Formalization of *The Eulerian numbers can D.I.E* (`arXiv:2511.19076v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Eulerian numbers can D.I.E*
- **Author(s)**: Matjaž Konvalinka, T. Kyle Petersen
- **Copyright**: Copyright © 2025 Matjaž Konvalinka, T. Kyle Petersen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.19076 (`arXiv:2511.19076v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, observations, equations, bijections, sign-reversing involutions, and worked examples from the compiled LaTeX source `EulerianDIE_arxiv.tex` (`arXiv:2511.19076v1`). Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Module & Section Correspondence

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2511.19076.lean` | Umbrella export | Imports all eight submodules below. |
| `Papers/arxiv-2511.19076/Basic.lean` | Preliminaries & D.I.E. Lemma | `die_sum_eq_fixed`, `die_sum_neg_one_pow_eq_fixed`, `descents`, `des`, `eulerianNumber`, `sum_eulerianNumber_eq_factorial`, `stirlingSecond_succ_succ_mul_factorial` |
| `Papers/arxiv-2511.19076/BarredPermutations.lean` | Section 1.1 (Equation (1), Observations `obs1`–`obs4`, `obs:perm`) | `BarredPerm`, `barredPermEquivBoxPlacement`, `card_barredPerm`, `AnchoredBarredPerm`, `card_anchoredBarredPerm_pureAnchor`, `card_anchoredBarredPermWithFloats`, `iota1`, `sum_sign_anchoredBarredPermOfPerm`, `eulerianNumber_eq_alternating_sum` |
| `Papers/arxiv-2511.19076/PPartitions.lean` | Section 1.2 (Equations (4), (6), (5), Figures `fig:LP`, `fig:example`) | `IsPosetLinearExtension`, `posetEulerianNumber`, `IsPPartition`, `IsPiPartition`, `isPPartition_iff_exists_unique_linearExtension`, `orderPolyCount`, `pCompatibleBarredPermEquivPPartition`, `AnchoredBarredPermOfPoset`, `posetEulerianNumber_eq_alternating_sum`, `vPoset3`, `examplePoset5` |
| `Papers/arxiv-2511.19076/SetCompositions.lean` | Section 2.1 (Set compositions & ordered Stirling numbers) | `SetComposition`, `setCompositionEquivOrderedFinpartition`, `card_setComposition` |
| `Papers/arxiv-2511.19076/DecoratedSetCompositions.lean` | Section 2.1 (Equation (2), Observation `obs5`) | `DecoratedSetComp`, `card_decoratedSetCompWithBlocks`, `iota2`, `eulerianNumber_eq_stirling_sum` |
| `Papers/arxiv-2511.19076/SimplicialComplexes.lean` | Sections 2.2–2.3 (Equation (9), Observation `obs6`) | `AugFace`, `card_augFace_eq_augFaceCount`, `ComplexPartition`, `DecoratedFace`, `card_decoratedFaceCard`, `iota3`, `hNumber_eq_card_anchor` |
| `Papers/arxiv-2511.19076/BarycentricSubdivision.lean` | Section 2.4 & Examples (Equation (10), Figures `fig:nonpure`, `fig:pure`) | `simplexComplex`, `simplexBoundaryComplex`, `barycentricSimplex`, `barycentricSimplexBoundary`, `augFaceBarycentricBoundaryEquivSetComp`, `augFaceCount_barycentricSimplexBoundary`, `augFaceCount_barycentricSimplex`, `nonpureExampleComplex`, `pureExampleComplex`, `pureExamplePartition` |
| `Papers/arxiv-2511.19076/BarycentricPartition.lean` | Section 2.4 (`\Delta_n`/`\Delta'_n` partitions, Observation lines 848–850, Equations (3), (2)) | `barycentricSimplexPartition`, `card_anchor_barycentricSimplexPartition`, `eulerianNumber_eq_stirling_succ_sum`, `barycentricSimplexBoundaryPartition`, `card_anchor_barycentricSimplexBoundaryPartition`, `eulerianNumber_eq_stirling_sum_via_complex` |
