# The hyperspace $\omega(f)$ when $f$ is a transitive dendrite mapping (`arXiv:2502.02778v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jorge M. Martínez-Montejano, Héctor Méndez, and Yajaida N. Velázquez-Inzunza, *"The hyperspace $\omega(f)$ when $f$ is a transitive dendrite mapping"* (`arXiv:2502.02778v1`, `main.tex`), inside `namespace Papers.arxiv_2502_02778`.

## Scope & Verification

All theorems, definitions, constructions, and examples in the paper are formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical topological, hyperspace, dendrite, and dynamical-systems types (`TopologicalSpace.NonemptyCompacts`, `TopologicalSpace.IsDendrite`, `Dynamics.discreteOmegaLimit`, `Dynamics.IsPosTopologicallyTransitive`, `Dynamics.IsTopologicallyMixing`). In particular:

- The paper defines *totally disconnected* for compact metric spaces via separation by complementary clopen subsets (Mathlib's `TotallySeparatedSpace`, which implies `TotallyDisconnectedSpace`), and adopts $\mathbb{N} = \{1, 2, \dots\}$ for topological transitivity (`Dynamics.IsPosTopologicallyTransitive`, which coincides with `Dynamics.IsTopologicallyTransitive` on nontrivial connected Hausdorff spaces). Both `TotallySeparatedSpace` and `TotallyDisconnectedSpace` statements are proved in both Sections 3 and 4.

## Formalization Notes

None.

## Source & Attribution

- **Title**: *The hyperspace ω(f) when f is a transitive dendrite mapping*
- **Author(s)**: Jorge M. Martínez-Montejano, Héctor Méndez, Yajaida N. Velázquez-Inzunza
- **Copyright**: Copyright © 2025 Jorge M. Martínez-Montejano, Héctor Méndez, Yajaida N. Velázquez-Inzunza (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.02778 (`arXiv:2502.02778v1`); arXiv math.GN (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Source-to-Lean Correspondence

### Sections 1–3: General Hyperspace Results

| Paper item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Abstract (i) / Theorem 3.1 (`main.tex:110, 258-268`) | `Papers.arxiv_2502_02778.interior_omegaHyperspace_eq_empty` | `Papers/arxiv_2502_02778/Defs.lean` |
| Abstract (ii) / Corollary 3.3 (`main.tex:110, 321-332`) | `Papers.arxiv_2502_02778.totallySeparatedSpace_omegaHyperspace_of_freeArc`, `totallyDisconnectedSpace_omegaHyperspace_of_freeArc` | `Papers/arxiv_2502_02778/Defs.lean` |
| Abstract (iii) (`main.tex:110`) | `Papers.arxiv_2502_02778.exists_dendrite_transitive_not_totallyDisconnected_omegaHyperspace` | `Papers/arxiv_2502_02778/ExampleArc.lean` |
| Hyperspace $\omega(f)$ (`main.tex:192`) | `Papers.arxiv_2502_02778.omegaHyperspace`, `omegaLimitCompact` | `Papers/arxiv_2502_02778/Defs.lean` |
| Remark 2.1 (`main.tex:204-206`) | `Dynamics.IsPosTopologicallyTransitive.dense_discreteOmegaLimit_eq_univ`, `discreteOmegaLimit_eq_univ_mem_residual` | `PaperLib/Dynamics/Topological/OmegaLimit.lean` |
| Lemma 2.2 (`main.tex:208-212`) | `Dynamics.finite_discreteOmegaLimit_iff` | `PaperLib/Dynamics/Topological/OmegaLimit.lean` |
| Lemma 2.3 (`main.tex:216-219`) | `TopologicalSpace.IsDendrite.exists_isOpen_isConnected_closure_subset_frontier_finite` | `PaperLib/Topology/Connected/Dendrite.lean` |
| Lemma 2.4 (`main.tex:223-225`) | `TopologicalSpace.NonemptyCompacts.closure_vietorisBasic` | `PaperLib/Topology/Hyperspace/VietorisClosure.lean` |
| Lemma 2.5 (`main.tex:227-244`) | `TopologicalSpace.NonemptyCompacts.exists_mem_closure_sdiff_of_mem_closure_sdiff_vietorisBasic` | `PaperLib/Topology/Hyperspace/VietorisClosure.lean` |
| Theorem 3.2 (`main.tex:272-317`) | `Papers.arxiv_2502_02778.totallySeparatedSpace_omegaHyperspace`, `totallyDisconnectedSpace_omegaHyperspace` | `Papers/arxiv_2502_02778/Defs.lean` |
| Corollary 3.4 (`main.tex:334-354`) | `Papers.arxiv_2502_02778.totallySeparatedSpace_omegaHyperspace_of_isClosed_endPoints`, `totallyDisconnectedSpace_omegaHyperspace_of_isClosed_endPoints` | `Papers/arxiv_2502_02778/Defs.lean` |
| Corollary 3.5 (`main.tex:359-361`) | `Papers.arxiv_2502_02778.totallySeparatedSpace_omegaHyperspace_unitInterval`, `totallyDisconnectedSpace_omegaHyperspace_unitInterval` | `Papers/arxiv_2502_02778/Defs.lean` |

### Section 4: Transitive/Mixing Map on $D_\infty$ and Arc in $\omega(f)$

| Paper item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Dyadic sequences $\Gamma = \{a_n\}$, $\{b_k\}$ & Remark 4.1 (`main.tex:368-387`) | `seqOmegaLimit`, `dyadicSeq`, `dyadicSubseq`, `seqOmegaLimit_dyadicSeq`, `seqOmegaLimit_dyadicSubseq` | `Papers/arxiv_2502_02778/ExampleDyadic.lean` |
| Planar stars, beams, $D_n$, $D_\infty$ (`main.tex:397-468`) | `Plane`, `Beam`, `rootBeam`, `beamAt`, `starCone`, `starSet`, `DLevel`, `DUnionSet`, `DInftySet`, `DInfty` | `ExampleFrame`, `ExampleGeometry`, `ExampleStars`, `ExampleCone`, `ExampleCovers` |
| Finite & infinite itineraries (`main.tex:469-516`) | `DendriteItin`, `evalInf`, `evalItin`, `itinEquiv` | `Papers/arxiv_2502_02778/ExampleItin.lean` |
| $D_\infty$ and $D_{d+1}$ are dendrites (`main.tex:397-468`) | `isDendrite_DInfty`, `isDendrite_DLevel`, `DLevel_strict_subset` | `Papers/arxiv_2502_02778/ExampleSpace.lean` |
| Remark 4.2(i), (v), (vi) (`main.tex:480, 484-490`) | `branchC`, `branchE`, `complComponents_originPt`, `branchE_inter_eq`, `tendsto_diam_branchE`, `subDendriteEa`, `subDendriteEa_eq_starCone`, `isDendrite_subDendriteEa`, `tendsto_diam_subDendriteEa` | `Papers/arxiv_2502_02778/ExampleBranches.lean` |
| Definition & continuity of $f : D_\infty \to D_\infty$ (`main.tex:414-465, 518-526`) | `fInfSeq`, `fItin`, `fMap`, `shiftOne`, `retract`, `continuous_retract`, `continuous_fMap` | `ExampleRetract`, `ExampleMap` |
| Shift continuity, Steps 1–3, Remark 4.2(ii)–(v) (`main.tex:414-489`) | `continuous_shiftOne`, `fMap_image_B0`, `rootBeam_succ_homeomorph`, `fMap_image_DLevel`, `DLevel2_branch_succ_homeomorph`, `starSet_singleton_zero_homeomorph`, `discreteOmegaLimit_fMap_eq_origin_of_mem_DLevel`, `branchE_succ_homeomorph`, `iUnion_branchE_ge_homeomorph`, `fMap_image_branchE_zero`, `subDendriteEa_homeomorph` | `Papers/arxiv_2502_02778/ExampleShift.lean` |
| Proposition 4.2 (`main.tex:493-500`) | `exists_starCone_subset_of_isOpen`, `exists_iterate_image_starCone_eq_univ`, `isTopologicallyExact_fMap`, `isTopologicallyMixing_fMap`, `isPosTopologicallyTransitive_fMap`, `isTopologicallyTransitive_fMap` | `Papers/arxiv_2502_02778/ExampleMixing.lean` |
| Arc $\varphi([0, 1]) = \{D_r : r \in [0, 1]\}$ (`main.tex:528-532`) | `arcDrSet`, `arcDr`, `hausdorffEDist_arcDr`, `isEmbedding_arcDr`, `isArcBetween_arcDr`, `isArcSubset_range_arcDr` | `Papers/arxiv_2502_02778/ExampleArc.lean` |
| Proposition 4.3 (`main.tex:534-575`) | `seedPoint`, `discreteOmegaLimit_fMap_seedPoint`, `arcDr_mem_omegaHyperspace`, `range_arcDr_subset_omegaHyperspace`, `not_totallyDisconnectedSpace_omegaHyperspace_fMap`, `not_totallySeparatedSpace_omegaHyperspace_fMap` | `Papers/arxiv_2502_02778/ExampleArc.lean` |

## Supporting Library Modules

General topological, dendrite, hyperspace, and dynamical-systems prerequisites extracted as reusable components:

- `PaperLib/Topology/Hyperspace/VietorisClosure.lean`: closures, interiors, boundaries, and boundary-element extraction for Vietoris subsets on `Compacts X` and `NonemptyCompacts X`.
- `PaperLib/Dynamics/Topological/OmegaLimit.lean`: strong invariance of $\omega$-limit sets, equivalence of positive-time transitivity without isolated points, residuality of transitive points, and finite $\omega$-limit sets as periodic orbits.
- `PaperLib/Topology/Connected/PeanoContinuumExt.lean`: Moore–Mazurkiewicz theorem and arcwise connectedness of Peano continua.
- `PaperLib/Topology/Connected/Dendrite.lean`: unique arcs, arc-convexity, intersection connectedness, complementary component boundary singletons, and finite-boundary open connected bases on dendrites.
- `PaperLib/Topology/Connected/DendriteOrder.lean`: Menger–Urysohn order, ordinary/branch/end points, and endpoints in complementary components.
- `PaperLib/Topology/Connected/DendriteFreeArc.lean`: free arcs on dendrites, discreteness of branch points when endpoints are closed, and existence of free subarcs.
