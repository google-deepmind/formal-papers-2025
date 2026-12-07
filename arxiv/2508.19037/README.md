# $G\text{-CGWH}$ spaces and their (homotopy) colimits (`arXiv:2508.19037v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *$G\mathrm{-CGWH}$ spaces and their (homotopy) colimits*
- **Author(s)**: Aleksandar Miladinović
- **Copyright**: Copyright © 2025 Aleksandar Miladinović (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.19037 (`arXiv:2508.19037v1`); arXiv math.AT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This directory contains a `sorry`-free Lean 4 formalization covering every definition, construction, lemma, proposition, and corollary of Aleksandar Miladinović's paper *"$G\mathrm{-CGWH}$ spaces and their (homotopy) colimits"* (`arXiv:2508.19037v1`).

The formalization covers **every** definition, construction, lemma, proposition, and corollary in **Section 2** (model categories, cofibrant/fibrant replacements, homotopy categories of cofibrant and fibrant objects, total left derived homotopy colimit functors, and sequential cofibrant replacements) and **Section 3** (`G`-CGWH spaces, orbit spaces `G ⧸ H`, `UCGWHSpace` for finite and sequential `G`-CW complexes, standard model structure classes and closed `G`-inclusion property of standard cofibrations via weak-Hausdorff equivariant mapping cylinders and mapping path fibrations, `k`-ified CGWH mapping spaces `cgwhMappingSpace K X` with conjugation action, subgroup fixed-point subspaces, equivariant homotopy groups, sequential colimits of closed `G`-inclusions, sequential homotopy colimits, preservation of `G`-weak homotopy equivalences and `G`-Serre fibrations by `mappingSpaceFunctor K` for compact `G`-CW complexes `K` of a compact finite-dimensional real Lie group `G`, commutation of `hocolim` with `Map(K, -)` in `Ho(G-CGWH)` and `GCGWHObj`, and sequential colimits of equivariant homotopy groups).

All results in this formalization are proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms. The compact-Lie-group mapping-space preservation theorems and Corollary 3.13 invoke the following proved theorem from `PaperLib`:

### Key `PaperLib` Results Used

- `TopologicalSpace.illman_homogeneous_space_equivariantFiniteCWSkeleton` (from `PaperLib.Topology.CWComplex.EquivariantRestriction`, proved under standard Lean axioms): Illman's equivariant triangulation theorem giving a finite $H$-CW complex structure on homogeneous spaces $G/K$ for closed subgroups $H, K$ of a compact Lie group $G$, used in `MappingSpacePreservation.lean` and Corollary 3.13 (`MappingSpaceHocolim.lean`).

## Source-to-Module Mapping

| Paper Section & Item | Lean Module | Key Declarations (`namespace Papers.arxiv_2508_19037`) |
|:--- |:--- |:--- |
| Sec. 2, Defs. 2.1–2.5 & Rem. 2.6 (retracts, replacements, `M_f`, `M_c`) | `Papers/arxiv_2508_19037/ModelCategories.lean` | `retract_iff_retractArrow_id`, `fibrantReplacementFunctor`, `cofibrantReplacementFunctor` |
| Sec. 2, Ex. 2.7 (Quillen model structure on `Top`) | `Papers/arxiv_2508_19037/ModelCategories.lean` | `serreFibrations_terminal_from` |
| Sec. 2, Def. 2.8 & Lem. 2.9 (`Ho(M_f) ≃ Ho(M)`, `Ho(M_c) ≃ Ho(M)`) | `Papers/arxiv_2508_19037/ModelCategories.lean` | `cofibrantHoEquiv`, `fibrantHoEquiv` |
| Sec. 2, Def. 2.10 & Ex. 2.11 (derived functors & `hocolim := 𝕃^tot colim` via projective Quillen adjunction) | `Papers/arxiv_2508_19037/ModelCategories.lean` | `isRightQuillen_const_of_objectwise`, `isLeftQuillen_colim_of_objectwise`, `hocolimFunctor` |
| Sec. 2, Ex. 2.12 (computing `hocolim` via sequential cofibrant replacement) | `Papers/arxiv_2508_19037/ModelCategories.lean` | `hocolimFunctor_obj_iso_of_isCofibrant`, `hasLiftingProperty_initial_to_of_nat_cofibration_steps`, `isCofibrant_of_nat_cofibration_steps`, `hocolimFunctor_nat_obj_iso_colimit` |
| Sec. 3, Def. 3.1 & Rem. 3.2 (`G`-CGWH spaces) | `Papers/arxiv_2508_19037/GCGWHSpaces.lean` | `GCGWHObj`, `GCGWHObj.of`, `GCGWHObj.EquivariantHom` |
| Sec. 3, Prop. 3.3 (`G/H` and `G`-CW complexes are CGWH) | `Papers/arxiv_2508_19037/GCGWHSpaces.lean` | `instUCGWHSpaceQuotientSubgroupOfIsClosed`, `uCGWHSpace_equivariantFiniteCWSkeleton`, `uCGWHSpace_equivariantCWPresentation`, `equivariantFiniteCWSkeleton_nonempty`, `equivariantCWPresentation_nonempty` |
| Sec. 3, Standard model structure (`[Swe, Prop. B.7]`) | `Papers/arxiv_2508_19037/StandardModelStructure.lean` | `GCGWHHom`, `instCategoryGCGWHObj`, `mappingSpaceFunctor`, `standardGWeakEquivalences`, `standardGFibrations`, `standardGCofibrations`, `standardGFibrations_terminal_from` |
| Sec. 3, Prop. 3.4 (standard cofibrations are closed `G`-inclusions) | `Papers/arxiv_2508_19037/MappingCylinder.lean`, `Papers/arxiv_2508_19037/MappingCylinderCofibrations.lean` | `WHCyl`, `cylIncl₀`, `isClosedEmbedding_cylIncl₀`, `pathCylObj`, `pathCylProj`, `isClosedEmbedding_of_standardGCofibrations` |
| Sec. 3, Rem. 3.5 (CGWH `Map(K, X)`, conjugation action, `X^H`, `Map(K, X)^H ≃ₜ k(Map_H(K, X))`) | `Papers/arxiv_2508_19037/GCGWHSpaces.lean` | `conjAct`, `continuous_conjAct`, `cgwhMappingSpace`, `cgwhMappingSpacePostcomp`, `isClosed_fixedPoints_of_uCGWHSpace`, `uCGWHSpace_fixedPoints`, `fixedPointsConjContinuousMapHomeomorph`, `fixedPointsCgwhMappingSpaceHomeomorph` |
| Sec. 3, Prop. 3.6 (`colim Map(K, X_n) ≃ Map(K, colim X_n)`) | `Papers/arxiv_2508_19037/SequentialColimits.lean` | `exists_factor_through_stage`, `colimitToContinuousMapEquiv`, `colimitToContinuousMap_equivariant`, `colimitToEquivariantMapEquiv` |
| Sec. 3, Def. 3.8 (`π_k^H(X, x) := π_k(X^H, x)`) | `Papers/arxiv_2508_19037/GCGWHSpaces.lean` | `equivariantHomotopyGroup`, `equivariantHomotopyGroupMap` |
| Sec. 3, Lem. 3.9 (`colim π_k^H(X_n, x_n) ≃ π_k^H(colim X_n, x_∞)`) | `Papers/arxiv_2508_19037/SequentialHomotopy.lean` | `isColimit_fixedPointsCocone`, `colimitToEquivariantHomotopyGroupEquiv`, `colimitToEquivariantHomotopyGroup_ι_app_mul` |
| Sec. 3, Supporting lemma `[Swe, Prop. A.17]` (sequential colimits of closed embeddings preserve WHEs) | `Papers/arxiv_2508_19037/SequentialHomotopy.lean` | `isWeakHomotopyEquivalence_colimit_map` |
| Sec. 3, Prop. 3.10 (sequential colimit of closed `G`-inclusions computes `hocolim`) | `Papers/arxiv_2508_19037/HomotopyColimits.lean` | `isClosedEmbedding_step_of_projective_isCofibrant`, `colimit_map_mem_standardGWeakEquivalences_of_isClosedEmbedding`, `isColimit_homotopyColimit_of_isClosedEmbedding` |
| Sec. 3, Cor. 3.12 (`colim Map(K, X_n) → Map(K, colim X_n)` is a `G`-WHE) | `Papers/arxiv_2508_19037/SequentialHomotopy.lean`, `Papers/arxiv_2508_19037/MappingSpaceHocolim.lean` | `corollary_3_12_isWeakHomotopyEquivalence`, `corollary_3_12_gcgwh_weakEquivalence` |
| Sec. 3, Preservation of `G`-WHE & `G`-fibrations by `Map(K, -)` for compact `G`-CW complexes `K` | `Papers/arxiv_2508_19037/SerreFibrationPullback.lean`, `Papers/arxiv_2508_19037/DiskSphereMappingSpaces.lean`, `Papers/arxiv_2508_19037/EquivariantMappingSpaces.lean`, `Papers/arxiv_2508_19037/MappingSpacePreservation.lean` | `isWeakHomotopyEquivalence_pullback_map`, `serreFibrations_closedBall_sphere_cornerMap`, `mappingSpaceFunctor_map_mem_standardGWeakEquivalences_of_compactGCW`, `mappingSpaceFunctor_map_mem_standardGFibrations_of_compactGCW` |
| Sec. 3, Cor. 3.13 (`hocolim Map(K, X_n) → Map(K, hocolim X_n)` is a `G`-WHE) | `Papers/arxiv_2508_19037/MappingSpaceHocolim.lean` | `derivedMappingSpaceFunctor`, `hocolimFunctor_mappingSpace_iso`, `hocolim_mappingSpace_weakEquivalence`, `hocolim_mappingSpace_weakEquivalence_of_finiteGCW`, `compactLie_compactGCW_nonempty` |
| Sec. 3, Prop. 3.14 (`colim π_k^H(X_n) ≃ π_k^H(hocolim X_n)`) | `Papers/arxiv_2508_19037/HomotopyColimits.lean` | `equivariantHomotopyGroupNatIso`, `colimitToHocolimEquivariantHomotopyGroupEquiv`, `colimitToHocolimEquivariantHomotopyGroupEquiv_ι_app_mul` |

## Formalization Notes

- **Definition 3.1 (equivariant morphisms)**: The source preprint writes "continuous (not necessarily equivariant) maps" in Definition 3.1, whereas the standard model structure and all subsequent results in Section 3 use $G$-equivariant continuous maps. `GCGWHSpaces.lean` exposes both `GCGWHObj.Hom` and `GCGWHObj.EquivariantHom`, and the category instance `instCategoryGCGWHObj` in `StandardModelStructure.lean` uses $G$-equivariant continuous maps (`GCGWHHom`).
- **Definition 2.10 (Kan extension direction)**: The source preprint swaps Left and Right Kan extensions in Definition 2.10; `hocolimFunctor` uses the standard total left derived functor (`Adjunction.totalLeftDerived`) from `Mathlib`/`PaperLib`.
- **Example 2.12 (initial stage cofibrancy)**: Projective cofibrancy of a sequential diagram `CX : ℕ ⥤ C` with cofibration step maps additionally requires `[IsCofibrant (CX.obj 0)]`, made explicit in `isCofibrant_of_nat_cofibration_steps` and `hocolimFunctor_nat_obj_iso_colimit`.
- **Proposition 3.3 ($G$-CW presentation)**: Following the paper's proof, `EquivariantCWPresentation` presents a $G$-CW complex as a sequential colimit of finite $G$-CW skeletons along closed $G$-inclusions.
- **Corollary 3.12 (compact Hausdorff $K$)**: Corollary 3.12 (`corollary_3_12_isWeakHomotopyEquivalence`, `corollary_3_12_gcgwh_weakEquivalence`) assumes `[T2Space K]` alongside `[CompactSpace K]` for compact-open continuity and weak-Hausdorff mapping spaces; for compact $G$-CW complexes in Corollary 3.13, Hausdorffness is proved automatically (`t2Space_of_compact_equivariantCWPresentation`).
- **Lemma 3.9 & Proposition 3.14 (basepoints)**: Both results take an explicit $G$-fixed basepoint (`x₀ ∈ X₀^G` in Lemma 3.9, and `cx₀ ∈ (CX₀)^G` pushing forward along `w₀` to `X₀^G` in Proposition 3.14), matching Definition 3.8.
