# Formalization of *A Generalization of a Classical Geometric Extremum Problem*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Petar Kenderov, Oleg Mushkarov, and Nikolai Nikolov, *"A Generalization of a Classical Geometric Extremum Problem"* (`arXiv:2506.07252v1`, *J. Convex Anal.* 34 (2027), 43–66).

## Source & Attribution

- **Title**: *A Generalization of a Classical Geometric Extremum Problem*
- **Author(s)**: Petar Kenderov, Oleg Mushkarov, Nikolai Nikolov
- **Copyright**: Copyright © 2025 Petar Kenderov, Oleg Mushkarov, Nikolai Nikolov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.07252v1 (`arXiv:2506.07252v1`); *J. Convex Anal.* 34 (2027), 43–66
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: Covers the Concurrent Perpendiculars Property (`ConcurrentPerpendiculars`, Section 1) and every numbered definition, lemma, proposition, theorem, corollary, concrete polytope example (Examples 1–2), and mathematical remark across Sections 2–4 of `kmn.tex` (Lemma 1 through Proposition 32), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.
- **Expository background & appendix discussions**:
  - Section 1 historical attribution to earlier literature (Eves on Philo's property `(*)`, and Coxeter and van de Craats on Gregory of St. Vincent's hyperbola–circle construction) and the Section 2.1 GeoGebra numerical ellipse illustration (`PPicture1.png`, lines 374–386) are expository background and visualization.
  - Remark 26 in Section 3 noting a forthcoming Lagrange-multiplier extension to $C^1$-smooth hypersurfaces (`kmn.tex`, lines 1009–1011) and the Section 5 Appendix practice-oriented discussions (parking over a slope and estimating the distance to a broadcasting object, `kmn.tex`, lines 1289–1343) are illustrative prose outside the theorem sequence of Sections 2–4.
- **Notation & discrepancy notes**:
  - In Example 1 (`kmn.tex`, line 1131), the printed vertex chord length $4\sqrt{5}/5$ differs from the exact Euclidean length $4\sqrt{2}/3$; see [Formalization Notes](#formalization-notes) and `example1_tetrahedron_unique_global_max`.
  - Minor typographical slips in `kmn.tex` are read with their intended referents: $\mathcal C' := \mathcal C \cap \Pi$ at line 965 refers to $\mathcal D \cap \Pi$ (Lemma 23), $\angle Ol_1l_2$ at line 680 refers to $\angle El_1l_2$, and $\angle OEO$ at line 728 refers to $\angle OEO'$.

## Module Map (`Papers/arxiv_2506_07252/`)

| Module | Contents & Source Mapping |
| :--- | :--- |
| `PlanarGeometry.lean` | Euclidean plane `E2`, `ConcurrentPerpendiculars` (Section 1), polar line calculus (Lemma 1), CPP for interior angles & parallel strips (Propositions 2–3, Remark 4). |
| `PlanarInteriorConvex.lean` | Supporting lines & tangent curves in `E2` (Definition 8, Rockafellar's criterion), polar linearization (Lemma 9), interior-point chord minima & maxima (Propositions 5, 7, 10; Corollaries 6, 11; Remark 12(ii); Lemma 13). |
| `PlanarExterior.lean` | Exterior-point angle CPP (Proposition 14, Remark 15), tangent polar linearization, exterior chord minima & smooth extrema (Propositions 16–17, Lemma 18). |
| `HigherDimDefs.lean` | Non-convex smooth-curve remark (Remark 19), `E n`, supporting hyperplanes, normal/orthogonal hyperplanes, interior/exterior local chord extrema (Definition 20), `PlaneIso2D`, smooth plane cross-sections (Lemma 23). |
| `PlaneReductions.lean` | Ray-endpoint continuity, local extremizer pullbacks along `PlaneIso2D`, supporting-hyperplane projections, and lifting planar CPP back to `E n`. |
| `StripAndAngleReductions.lean` | Planar strip perpendicularity, parallel-segment local-maxima exclusions, and exterior angle acuteness & CPP reductions. |
| `HigherDimExtrema.lean` | Higher-dimensional CPP theorems for interior & exterior local minimizers and smooth local maximizers (Theorems 21, 22, 24, 25). |
| `FaceDimension.lean` | Point dimension `convexPointDim` (Definition 27), dimension bounds for exterior/interior local maximizers (Proposition 28), facet extreme-point & codimension-two remarks (Corollary 29). |
| `PolytopeExamples.lean` | Exterior angle bound (Lemma 31), concrete tetrahedron uniqueness/length computation (Example 1), and right-triangle exterior vertex non-maximality (Example 2). |
| `PolytopeBounds.lean` | Minimal-face equivalence for compact convex polytopes (`Convex.IsCompactPolyhedron`) and far-point dimension bounds for exterior local maximizers (Proposition 30 and $n = 2$ vertex corollary). |
| `PolytopeParallelFacets.lean` | Positive dihedral-sine bound, nonexistence of interior-meeting exterior local minimizers, and boundary containment (`cor_polytope_no_parallel_facets_exterior_far_subset_frontier`) for distant points on polytopes without parallel facets (Proposition 32). |
| `../arxiv_2506_07252.lean` | Top-level umbrella re-exporting all 11 modules in `Papers.arxiv_2506_07252`. |

## Formalization Notes

Discrepancies identified while formalizing Petar Kenderov, Oleg Mushkarov, and Nikolai Nikolov, *"A Generalization of a Classical Geometric Extremum Problem"* (`arXiv:2506.07252v1`, *J. Convex Anal.* 34 (2027), 43–66; source file `kmn.tex`).

### 1. Section 4, Example 1: Euclidean Length of Vertex Chords (`kmn.tex`, line 1131)

- **Compiled claim (`arXiv:2506.07252v1`, `kmn.tex`, lines 1120–1132)**: For the tetrahedron $\mathcal C = \mathrm{conv}\{A_1, A_2, A_3, A_4\} \subset \mathbb R^3$ with vertices $A_1 = (1, -1, 0)$, $A_2 = (1, 1, 0)$, $A_3 = (-1, 0, 1)$, $A_4 = (-1, 0, -1)$ and interior point $O = (0, 0, 0)$, the text states that the four chords cut from $\mathcal C$ by the lines $OA_i$ ($i = 1, 2, 3, 4$) have equal length $\frac{4\sqrt{5}}{5}$.
- **Discrepancy**: The ray from each vertex $A_i$ through $O = (0, 0, 0)$ meets the opposite facet of $\mathcal C$ at the centroid $B_i = -\frac{1}{3} A_i$ — explicitly $B_1 = (-1/3, 1/3, 0)$, $B_2 = (-1/3, -1/3, 0)$, $B_3 = (1/3, 0, -1/3)$, and $B_4 = (1/3, 0, 1/3)$ — so each difference $A_i - B_i = \frac{4}{3} A_i$ has Euclidean norm
  $$|A_i B_i| = \frac{4}{3} |A_i| = \frac{4\sqrt{2}}{3} \approx 1.8856 \neq \frac{4\sqrt{5}}{5} \approx 1.7889.$$
  The qualitative comparison $|A_i B_i| < 2 = |AB|$ used in Example 1 to rule out vertex endpoints for global maximizers remains valid.
- **Formalization & Counterexample**: `Papers.arxiv_2506_07252.example1_tetrahedron_unique_global_max` (`Papers/arxiv_2506_07252/PolytopeExamples.lean`) verifies all standing assumptions of Example 1 on the canonical `EuclideanSpace ℝ (Fin 3)` simplex (`O ∈ interior C` and `Convex.IsCompactPolyhedron C`), proves `Aᵢ ∈ frontier C`, `Bᵢ ∈ frontier C`, `O ∈ segment ℝ Aᵢ Bᵢ`, and `dist Aᵢ Bᵢ = 4 * Real.sqrt 2 / 3` for all $i = 1, 2, 3, 4$, certifies `4 * Real.sqrt 2 / 3 ≠ 4 * Real.sqrt 5 / 5`, and establishes the repaired bound `4 * Real.sqrt 2 / 3 < 2` alongside the unique global maximality of `[A*, B*]` (`A* = (1, 0, 0)`, `B* = (-1, 0, 0)`).
