# The Face Group of a Simplicial Complex

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Gregory Lupton, Nicholas A. Scoville, and P. Christopher Staecker**, *"The Face Group of a Simplicial Complex"*, `arXiv:2503.23651v2` (2025-05-21).

## Formalization Notes

**Paper**: Gregory Lupton, Nicholas A. Scoville, and P. Christopher Staecker, *"The Face Group of a Simplicial Complex"*, `arXiv:2503.23651v2` (2025-05-21), https://arxiv.org/abs/2503.23651.

None.

## Source & Attribution

- **Title**: *The Face Group of a Simplicial Complex*
- **Author(s)**: Gregory Lupton, Nicholas A. Scoville, P. Christopher Staecker
- **Copyright**: Copyright © 2025 Gregory Lupton, Nicholas A. Scoville, P. Christopher Staecker (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.23651 (`arXiv:2503.23651v2`, 2025-05-21); arXiv math.AT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, construction, lemma, proposition, theorem, corollary, and worked example in `arXiv:2503.23651v2` (Sections 1–9) is formalized inside `namespace Papers.arxiv_2503_23651` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`AbstractSimplicialComplex`, `Realization`, `SimpleGraph.cliqueComplex`, `GenLoop`, and `HomotopyGroup.Pi`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no conditional conjecture hypotheses.

- All simplicial approximation, subdivision, bridging, and homotopy-group isomorphism theorems hold unconditionally for arbitrary based abstract simplicial complexes `(X, x₀)` without finiteness assumptions on `X`.
- The digital-topology application announced in Section 9 (`π₂(X) ≅ F(cl(X)) ≅ π₂(|cl(X)|)`) is formalized and proved unconditionally for based simple graphs `(G, x₀)` via strong-grid digital spheres and strong-cylinder digital homotopies in `Papers/arxiv_2503_23651/DigitalHomotopy.lean`.

## Module Map

| Module | Paper Coverage | Highlights |
|:--- |:--- |:--- |
| `Papers/arxiv_2503_23651.lean` | Umbrella | Re-exports all 13 paper modules |
| `Papers/arxiv_2503_23651/Basic.lean` | Section 2 | `intervalAsc`, `rectComplex` (`I_m × I_n`), `rectTriangulation` (`I_{m, n}`), `rectBoundary`, `rectBridgeMap` (`E`), `cliqueComplex_gridCliqueGraph_eq_rectComplex` |
| `Papers/arxiv_2503_23651/FaceSphere.lean` | Sections 2, 6, 7 | `FaceSphere`, `TriangulatedSphere`, `FaceSphere.toTriangulatedSphere` (`g ∘ E`) |
| `Papers/arxiv_2503_23651/ContiguityPatching.lean` | Section 3.1 | Relative contiguity, lattice translations `intTranslateMap` (`T_{p, q}`), localized sub-rectangle patching `contiguityEquiv_patchSubRect`, contiguity of compositions and products |
| `Papers/arxiv_2503_23651/ExtensionContiguity.lean` | Section 3.2 | Interval-shrinking maps `intervalShrink`, `IntervalShrinkSeq`, `intervalShrinkIter`, `FaceSphere.extend`, `FaceSphere.trivialExt`, `ExtContiguityEquiv`, `faceSphereSetoid` |
| `Papers/arxiv_2503_23651/FaceGroup.lean` | Sections 4.1–4.4 | `FaceGroup`, diagonal multiplication `FaceSphere.mul`, well-definedness `ExtContiguityEquiv.mul`, horizontal reflection `FaceSphere.inv`, symmetric column reductions `symmColSphere`, four-slide commutativity `contiguityEquiv_mul_comm`, `instCommGroupFaceGroup` |
| `Papers/arxiv_2503_23651/Functoriality.lean` | Sections 4.5–4.7 | Induced homomorphism `FaceGroup.map` (`φ_#`), functoriality & based contiguity invariance, categorical product isomorphism `faceGroupProdMulEquiv : F(X × Y, (x₀, y₀)) ≃* F(X, x₀) × F(Y, y₀)` |
| `Papers/arxiv_2503_23651/IntrinsicFaceGroup.lean` | Section 5 | `EdgeLoop`, `EdgeGroup`, `IntrinsicFaceSphere`, row/column/spider moves `IntrinsicMove`, spider-move decomposition of contiguity, `intrinsicFaceGroupMulEquiv : IntrinsicFaceGroup X x₀ ≃* FaceGroup X x₀` |
| `Papers/arxiv_2503_23651/RectRealization.lean` | Section 6.1 | `intervalRealizationHomeomorph` (`\|I_m\| ≃ₜ I`), `rectTriangulationHomeomorph` (`\|I_{m, n}\| ≃ₜ I²`), `TriangulatedSphere.toGenLoop`, `MemClosedCarrier`, open-star cover, weak-realization straight-line relative homotopy |
| `Papers/arxiv_2503_23651/SimplicialApproximation.lean` | Section 6.2 | `IsSimplicialApproximation`, `exists_simplicialApproximation`, `subdivisionMap` (`ρ_k`), `isSimplicialApproximation_subdivide`, `exists_subdivide_sameContiguityClassPair_of_homotopic` |
| `Papers/arxiv_2503_23651/Bridging.lean` | Section 7 | `sameContiguityClassPair_rectBridgeMap_comp_subdivisionMap`, `gammaMap` (`γ`), `homotopic_toGenLoop_compGamma`, `digitalize` (`D_f`), `digitalize_const`, `areContiguous_compGamma_digitalize`, `extContiguityEquiv_digitalize_toTriangulatedSphere`, `TriangulatedSphere.ContiguityEquiv.digitalize` |
| `Papers/arxiv_2503_23651/HomotopyGroupIso.lean` | Sections 1 & 8 | `faceGroupToPi2Hom` (`Φ`), `faceGroupMulEquivPi2 : FaceGroup X x₀ ≃* π_ 2 (Realization X) (X.vertex x₀)` |
| `Papers/arxiv_2503_23651/OctahedronExample.lean` | Sections 2 & 8 | `octahedronComplex`, `octahedronRealizationHomeomorphSphere` (`\|X\| ≃ₜ S²`), `octahedronFaceGroupMulEquivInt : FaceGroup octahedronComplex negE1 ≃* Multiplicative ℤ`, `fig3FaceSphere` (`[fig3FaceSphere] = 1`), `fig15FaceSphere` (`Subgroup.zpowers [fig15FaceSphere] = ⊤`) |
| `Papers/arxiv_2503_23651/DigitalHomotopy.lean` | Section 9 | `IsDigitalMap`, `DigitalSphere`, `DigitalHomotopic`, `DigitalPi2`, `digitalPi2MulEquivFaceGroup`, `digitalPi2MulEquivPi2` |
