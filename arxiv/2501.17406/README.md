# An Analysis of Euclid's Geometrical Foundations (`arXiv:2501.17406`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peter Malcolm Johnson, *"An analysis of Euclid's geometrical foundations"* (`arXiv:2501.17406`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *An analysis of Euclid's geometrical foundations*
- **Author(s)**: Peter M Johnson
- **Copyright**: Copyright © 2025 Peter M Johnson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.17406 (`arXiv:2501.17406v3`); arXiv math.MG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, construction, theorem, corollary, and proposition in `Eucl.tex` (`arXiv:2501.17406`, Sections 2–8) is formalized on canonical incidence-geometry and synthetic Hilbert betweenness carriers (`BirkhoffGeometry.IsIncidenceGeometry`, `BirkhoffGeometry.AreCollinear`, `BirkhoffGeometry.lineThrough` from `PaperLib.Geometry.Incidence.NeutralGeometry.Defs`, and `HilbertBetweenness.BetweennessAxioms`, `HilbertBetweenness.HasPlaneSeparation`, segments, rays, and half-plane separation from `PaperLib.Geometry.Euclidean.HilbertBetweenness.SegmentRayOrdering`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.

All declarations live inside `namespace Papers.arxiv_2501_17406` across the modules in `Papers/arxiv_2501_17406/`.

## Module & Theorem Map

| Source item (`arXiv:2501.17406`, `Eucl.tex`) | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Sections 2–3, plane separation, segment congruence, midpoints, Axiom T (lines 127–276) | `Foundations.lean` | `BetweennessAxioms`, `HasPlaneSeparation`, `SegmentCongruenceAxioms`, `HasMidpoints`, `HasTriangleTransport`, `oppositeSide_line_iff_between` |
| Section 4, Theorem 1 (lines 331–334) | `LineTransport.lean` | `theorem1_line_transport`, `lineTransportEquiv_between_iff`, `lineTransportEquiv_mem_ray_iff` |
| Section 4, ordered lines, translation group $T$, segment magnitude (lines 344–358) | `LineTransport.lean` | `OrderedLine`, `lineLt_between_iff`, `LineTranslation`, `existsUnique_lineTranslation_apply`, `lineTranslationAddEquiv_strictMono`, `segMag` |
| Sections 5–6, right angles, Axioms R1 & R2 (lines 443–483) | `Foundations.lean` | `ArePairedRightAngles`, `IsRightAngle`, `HasRightAngleCong`, `HasAtMostOneRightAngle`, `EuclidFoundation` |
| Section 6, Theorem 2 (lines 488–489) | `RightAngles.lean` | `IsRhombus`, `ArePerpLines`, `theorem2_rhombus_diagonals` |
| Section 6, Corollary 1 (lines 500–501) | `RightAngles.lean` | `corollary1_existsUnique_perp_line` |
| Section 6, Corollary 2 (lines 510–511) | `RightAngles.lean` | `corollary2_circles_inter_at_most_two` |
| Sections 2–7, Euclidean plane instantiation on $\mathbb{R} \times \mathbb{R}$ | `EuclideanModel.lean` | `euclidFoundation_euclideanPlane`, `hasDropPerpendicular_euclideanPlane` |
| Section 7, Theorem 3 (lines 524–525) | `RigidityAndAngles.lean` | `theorem3_same_side_rigidity` |
| Section 7, Theorem 4 (lines 536–538) | `RigidityAndAngles.lean` | `theorem4_triangle_side_lines_cong` |
| Section 7, SAS (Prop. I.4), isosceles (Prop. I.5), angle classes & addition (lines 548–555) | `RigidityAndAngles.lean` | `AngleCong`, `euclid_I_4_sas`, `euclid_I_5_isosceles`, `existsUnique_angle_ray_on_side`, `AngleClass`, `AngleLt`, `IsAngleSum`, `supp` |
| Section 7, dyadic bisection, Dedekind-cut angle magnitude, infinitesimal angles (lines 560–571) | `AngleMagnitude.lean` | `exists_angleBisector`, `dyadicAngle`, `angleMagnitude`, `angleMagnitude_mem_Icc`, `angleMagnitude_mono`, `angleMagnitude_dyadicAngle`, `angleMagnitude_supplement`, `angleMagnitude_add`, `angleMagnitude_sub`, `IsInfinitesimalAngle`, `angleMagnitude_eq_iff_infinitesimal_diff` |
| Section 8, axis systems, rectilinear coordinates, rigid motions (lines 581–599) | `RigidMotions.lean` | `AxisSystem`, `perpFoot`, `rectilinearCoords`, `rectilinearCoords_injective`, `RigidMotion`, `RigidMotion.preserves_angleCong`, `RigidMotion.mapAxisSystem`, `IsAxisSystemMap` |
| Section 8, Theorem 5 (lines 600–601) | `CoordinateExtension.lean` | `axisExtensionEquiv`, `theorem5_existsUnique_rigidMotion_of_axisSystem` |
| Section 8, Proposition 1 (lines 616–617) | `CoordinateExtension.lean` | `proposition1_rectilinearCoords_range_independent` |
