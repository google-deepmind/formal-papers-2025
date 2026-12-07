# Discrete differential geometry in homotopy type theory (`arXiv:2504.20363`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Greg Langmead, *Discrete differential geometry in homotopy type theory* (`arXiv:2504.20363`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

This formalization covers the definitions, constructions, lemmas, propositions, theorems, corollaries, and running octahedral sphere calculations in the compiled LaTeX source of `arXiv:2504.20363` (Sections 2–6 and Appendix A.1), using canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Torsor`, `TauCeti.IsEilenbergMacLaneSpace`, `TauCeti.classifyingSpace`, `TauCeti.homotopyQuotient`, `TauCeti.MappingPathFiber`, `TauCeti.IsHurewiczFibration`, `AlgebraicTopology.EilenbergMacLane.doldKanSpace`, `AbstractSimplicialComplex`, `AbstractSimplicialComplex.skeleton`, `PreAbstractSimplicialComplex.SimplicialMap`, `PreAbstractSimplicialComplex.link`, `HomotopyPushout`, `Circle`, `Circle.angleChange`, `Circle.degree`, and `Metric.sphere`).

Because Lean 4 has uniqueness of identity proofs rather than univalent homotopy type theory universes, the paper's higher inductive realizations, paths, pathovers, classifying universes, and principal circle-torsor bundles are modeled topologically via `HomotopyPushout`, `Path`/`Path.Homotopic`, `doldKanSpace` / Borel homotopy quotients `TauCeti.homotopyQuotient`, `TauCeti.MappingPathFiber`, and `TopCircleTorsor`. In Section 2.2, `Papers/arxiv_2504_20363/EMBundles.lean` formalizes Theorem 2.7 (Scoccola 2020, Proposition 2.39) in full generality for arbitrary abelian groups $G$, degrees $n \in \mathbb{N}$, and arbitrary topological base spaces $M$, proving both the classifying-map factoring equivalence (`emBundle_factors_principal_iff_nullhomotopic`) and the pullback identification with the principal path-space fibration (`emBundle_factors_principal_fibration_of_nullhomotopic`), alongside the cellular 1-skeleton / $\pi_n$-monodromy specialization in `Torsors.lean`. Theorem numbers below follow the paper's compiled numbering (in which remarks share the section theorem counter).

- **Section 2 (Torsors, Eilenberg–Mac Lane bundles, and pathovers)** — `Papers/arxiv_2504_20363/Torsors.lean`, `Papers/arxiv_2504_20363/EMBundles.lean`:
  - Right $G$-objects, right $G$-torsors (with the missing inhabitation hypothesis repaired; see `## Formalization Notes` below), equivariant maps/equivalences (`rightEquivMapEquivRightEquiv`, Lemma 2.2), characterization via equivalence with $\mathrm{reg}(G)$ (`isRightTorsor_iff_nonempty_equiv_reg`, Lemma 2.3), and delooping / $K(G, 1)$ characterization (`rightTorsor_delooping`, `classifyingSpace_isEilenbergMacLaneSpaceOne`, Corollary 2.4).
  - Unrestricted Eilenberg–Mac Lane bundles (`EMClassifyingSpace`, `emClassifyingProj`, `emFiberIncl`, `emAssociatedAction`, `EMUniversalTotalSpace`, `emUniversalProj`), full Theorem 2.7 for arbitrary topological base spaces (`emBundle_factors_principal_iff_nullhomotopic`, `emBundle_factors_principal_fibration_of_nullhomotopic`), nontrivial 2-dimensional principal $S^1$-bundle witness over the triangulated octahedron (`octahedronNontrivialPrincipalBundleWitness`) and non-orientable circle witness (`nonOrientableEMBundle_not_nullhomotopic`), together with the cellular 1-skeleton / $\pi_n$-monodromy specialization (`EMSpace`, `CellularEMBundle`, `cellularEMBundle_factors_principal_iff_nullhomotopic`, and orientable vs. Möbius circle-bundle witnesses over a loop).
  - Pathovers, dependent action on paths, and transport in path families (`transport`, `PathOver`, `apd`, `transport_path_family`, `pathFamilyTransport`, `pathFamilyTransport_evalAt_homotopic`).
  - Topological circle-torsors (`TopCircleTorsor`, `CircleTorsorEquiv`), automorphism group identification (`autToCircle`), and the evaluation homeomorphism (`evalHomeomorph`, Proposition 6.1).
- **Section 3.1–3.2 & 3.4 (Simplicial complexes, higher inductive realizations, orientations, and pointed faces)** — `Papers/arxiv_2504_20363/SimplicialRealization.lean`:
  - Abstract simplicial complexes (reusing canonical `AbstractSimplicialComplex.skeleton`, `PreAbstractSimplicialComplex.SimplicialMap`, and `PreAbstractSimplicialComplex.link`), complete simplices $\Delta(n)$ and boundaries $\partial \Delta(n)$, higher pushout realizations (`Realization0`, `Realization1`, `Realization2`, `CellularStep`, `CellularTower`), compactness, surface orientations (`FaceOrientation`, `ComplexOrientation`, `InducedEdgeOrder`, Definition 3.19), without-boundary condition (`WithoutBoundary`), and pointed oriented faces (`PointedOrientedFaces`, `WithoutBoundary.dirEdgeEquivFaceEdge`).
- **Section 3.3 (Polygons and rotations)** — `Papers/arxiv_2504_20363/Polygons.lean`, `Papers/arxiv_2504_20363/PolygonRotation.lean`:
  - Simplicial $n$-gons $C(n)$ and pushout realizations $\mathbb{C}(n)$, edge-contraction homotopy equivalences $\mathbb{C}(2) \simeq \mathbb{C}(1)$ and $\mathbb{C}(n) \simeq \mathbb{C}(n - 1)$ (`polygonTwoHomotopyEquivCircle`, `polygonStepHomotopyEquiv`, Lemma 3.15), equivalence of every polygon with $S^1$ (`polygonHomotopyEquivCircle`, `polygonHomeomorphCircle`, `polygon_isEilenbergMacLaneSpace`, Corollary 3.16), and simplicial/topological rotation $R$ (`polygonSimplicialRotation`, `polygonSimplicialRotationInv`, `PreAbstractSimplicialComplex.SimplicialMap`) with canonical homotopy $H_R$ from the identity (`polygonRotation`, `polygonRotationAutPath`, `polygonRotationHomotopy`, Definition 3.17 & Lemma 3.18).
- **Section 3.5 (The octahedron model of the sphere)** — `Papers/arxiv_2504_20363/Octahedron.lean`, `Papers/arxiv_2504_20363/OctahedronSphere.lean`:
  - Combinatorial octahedron $O = [O_0, O_1, O_2]$ on `{w, y, b, r, g, o}`, face counts (`6, 12, 8`), coherent orientation without boundary (`octahedronWithoutBoundary`), vertex links isomorphic to $C(4)$ (`mem_vertexLink_octahedronComplex_iff`), and homeomorphism / homotopy equivalence $\mathbb{O}_2 \simeq S^2$ (`octahedronRealizationHomeomorphSphere`, `octahedronRealizationHomotopyEquivSphere`, Lemma 3.20).
- **Section 4 & Appendix A.1 (Connections, flatness, local trivializations, and gauge transformations)** — `Papers/arxiv_2504_20363/Connections.lean`:
  - Cellular $k$-connections and cell flatness (`CellularConnection`, `CellFlatness`, `exists_cellularConnection_iff_forall_cellFlatness`, Lemma 4.3), principal circle 0-bundles, 1-connections, 2-connections, face holonomy, local trivialization prism coherence (`localTriv_prism_coherence`, Section 4.2), and gauge / based gauge transformations (`AutomorphismBundle`, `GaugeTransformation`, `BasedGaugeTransformation`, `actConnection_eq_self_imp_eq_one_of_connected`, Appendix A.1).
- **Sections 5 & 6.1–6.2 (Vector fields, swirling, cancellation, and total index equals total curvature)** — `Papers/arxiv_2504_20363/VectorFieldsTotals.lean`:
  - Vector fields (`VectorField`), torsor subtraction (`torsorSub`, `shearHomeomorph`), path multiplication (`multPath`, Lemma 5.4), edge rotations (`edgeRotation`, `comm_action_of_rho`, `edgeRotation_mul_symm`, Lemma 5.6), edge swirling and cancellation (`edgeSwirl`, `edgeSwirl_cancellation_multPath`, Lemma 5.7), face swirling and face index (`faceSwirl`, `faceIndex`, Definition 6.2), net holonomy triviality (`netHolonomy_eq_one`, Proposition 6.6), total flatness loop (`totalFlatnessLoop`, Corollary 6.7), total swirling triviality (`totalSwirling_homotopic_refl`, Proposition 6.8), and the main theorem relating the winding number of total flatness to the total index (`degree_totalFlatness_eq_totalIndex`, Theorem 6.9).
- **Sections 4.3, 5.3, & 6.3 (Octahedral tangent bundle, spin vector field, and total index calculation)** — `Papers/arxiv_2504_20363/OctahedronExample.lean`:
  - Octahedral tangent 0-bundle $T_0$, parallel transport 1-connection $T_1$, flatness 2-connection $T_2$ (`octaTangentZeroBundle`, `octaTangentOneConnection`, `octaTangentTwoConnection`), total curvature degree $2$ (`octahedron_totalFlatness_degree`), spin vector field $X_s$ (`octaSpinVectorField`) with full vertex/edge/face swirling verifications and hemisphere cancellations (`octaNorthSwirling_homotopic_refl`, `octaSouthSwirling_homotopic_refl`), per-face indices (`1, 0, 0, 0` on both hemispheres, `octaSpinVectorField_faceIndex`), and total index $2$ (`octaSpinVectorField_totalIndex`, `octahedron_totalFlatness_eq_totalIndex`).
- **Shared library foundations** — `PaperLib/Topology/Homotopy/HomotopyPushoutSquare.lean`, `PaperLib/Topology/CWComplex/Paracompact.lean`, and `PaperLib/AlgebraicTopology/EilenbergMacLane/DoldKanModel.lean`:
  - Gluing paths and 2-dimensional homotopy assembly on `HomotopyPushout`; unconditional normality and paracompactness (Miyazaki's theorem) for Hausdorff CW complexes; functorial Dold–Kan topological Eilenberg–Mac Lane spaces `doldKanSpace` with continuous pointed `MulAut G`-actions.

## Module Map

- `Papers/arxiv_2504_20363.lean` — Umbrella module exporting all paper modules.
- `Papers/arxiv_2504_20363/Torsors.lean` — Sections 2.1, 2.3, cellular 1-skeleton EM-bundle specialization, and Proposition 6.1.
- `Papers/arxiv_2504_20363/EMBundles.lean` — Section 2.2 (unrestricted `EM(G, n)`, universal `K(G, n)`-fibration, Theorem 2.7, and 2D/non-orientable witnesses).
- `Papers/arxiv_2504_20363/SimplicialRealization.lean` — Sections 3.1, 3.2, 3.4, and 6.2 combinatorics/realizations.
- `Papers/arxiv_2504_20363/Polygons.lean` — Section 3.3 polygons and edge-contraction homotopy equivalences.
- `Papers/arxiv_2504_20363/PolygonRotation.lean` — Section 3.3 circle homeomorphism and polygon rotation homotopy.
- `Papers/arxiv_2504_20363/Connections.lean` — Sections 4.1–4.2 and Appendix A.1.
- `Papers/arxiv_2504_20363/Octahedron.lean` — Section 3.5 combinatorial octahedron, orientation, and links.
- `Papers/arxiv_2504_20363/OctahedronSphere.lean` — Lemma 3.20 ($\mathbb{O}_2 \simeq S^2$).
- `Papers/arxiv_2504_20363/VectorFieldsTotals.lean` — Sections 5.1–5.2 and 6.1–6.2.
- `Papers/arxiv_2504_20363/OctahedronExample.lean` — Sections 4.3, 5.3, and 6.3.

## Formalization Notes

1. **Section 2.1, Definition 2.1, Lemma 2.3, and Corollary 2.4 (`discrete_gauge_theory_torsors.tex`, lines 8, 18, and 24; `arXiv:2504.20363`):**
   - **Note:** Definition 2.1 defines a right $G$-torsor as a right $G$-object $(X, \phi)$ whose shear map $(\mathrm{pr}_1, \phi) \colon X \times G \to X \times X$ is an equivalence, without explicitly stating mere inhabitation ($\|X\|_{-1}$ / `Nonempty X`). Without mere inhabitation, the empty type $X = \emptyset$ satisfies Definition 2.1 vacuously, which would contradict Lemma 2.3 (existence of a $G$-equivariant equivalence $\mathrm{reg}(G) \to_G X$) and Corollary 2.4 (connectedness of $BG$).
   - **Formal counterexample:** `Papers.arxiv_2504_20363.empty_shear_bijective_and_not_equiv_reg` in `Papers/arxiv_2504_20363/Torsors.lean` shows under standard Lean axioms that for every group $G$, the shear map of `emptyAction G` on `PEmpty` is bijective while `RightEquivMap (regAction G) (emptyAction G)` is empty.
   - **Formal repair:** `Papers.arxiv_2504_20363.IsRightTorsor` includes `Nonempty X` alongside bijectivity of `shearMap φ`. Under this repaired definition, `rightEquivMapEquivRightEquiv` (Lemma 2.2), `isRightTorsor_iff_nonempty_equiv_reg` (Lemma 2.3), and `rightTorsor_delooping` / `classifyingSpace_isEilenbergMacLaneSpaceOne` (Corollary 2.4) hold unconditionally under standard Lean axioms.

## Verification

All modules compile with zero `sorry`s and depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2504_20363'
```

## Source & Attribution

- **Title**: *Discrete differential geometry in homotopy type theory*
- **Author(s)**: Greg Langmead
- **Copyright**: Copyright © 2025 Greg Langmead (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.20363 (`arXiv:2504.20363v1`); arXiv math.CT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
