# Pythagorean Conics and Homothetic Triangles

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *Pythagorean conics and homothetic triangles* (`arXiv:2511.00007v1`).

## Source & Attribution

- **Title**: *Pythagorean conics and homothetic triangles*
- **Author(s)**: Antonio Alfonso Arcos Álvarez, Emilio González Abril, María-Jesús Vázquez-Gallo
- **Copyright**: Copyright © 2025 Antonio Alfonso Arcos Álvarez, Emilio González Abril, María-Jesús Vázquez-Gallo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.00007 (`arXiv:2511.00007v1`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, geometric constructions, and theorems of `arXiv:2511.00007v1` (`Pythagorean_conics_MJVG.tex`) in `EuclideanSpace ℝ (Fin 2)` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external postulates or unproved axioms.

- **Non-degenerate geometric conventions made explicit**: chords have distinct endpoints (`l = dist A B > 0`), sagittae have positive length (`f > 0`) oriented along a chosen unit normal to the chord, and right triangles have nonzero side lengths.
- **Exact hypothesis refinements from `arXiv:2511.00007v1`**:
  - For ellipses (`0 < e < 1`), two distinct reflection-symmetric conic families share the same chord endpoints and sagitta vertex for all `k = l / f > 0`: the focal-axis family (`ellipseConic_mem_of_pos`, where the paper's `m > 0` condition `b / a < (l / 2) / f` is equivalent to `k > 2 * √(1 - e²)`) and the non-focal-axis family (`nonfocalEllipseConic_mem`). Both families are formalized completely; uniqueness holds within each fixed orientation family, and `ellipseConic_symm_unique` gives the exact axis-free two-branch classification.
  - For hyperbolas (`e > 1`), positivity of the semi-transverse axis `a = l * (k² - 4(e² - 1)) / (8k(e² - 1))` holds if and only if `k = l / f > 2 * √(e² - 1)` (equivalently `f < l / (2 * √(e² - 1))`), which is imposed in all hyperbolic existence, axis-free uniqueness (`hyperbolaConic_symm_unique`), angle, and arc-length theorems.
  - For parabolas (`e = 1`), the curve has no center of point symmetry; constancy of subtended angles holds at the focus for all `e ∈ [0, +∞)` and at the center for all central conics (`e ∈ [0, +∞) \ {1}`).
  - Concrete non-vacuity is verified on explicit chords and on the non-degenerate `(3, 4, 5)` right triangle across circular (`e = 0`), elliptic (`0 < e < 1`), parabolic (`e = 1`), and hyperbolic (`e > 1`) regimes.

## Formalization Notes

The formalization preserves all definitions, lemmas, and theorems of `arXiv:2511.00007v1` (`Pythagorean_conics_MJVG.tex`), with four minor source refinements proved alongside explicit Euclidean counterexamples and repaired statements:

1. **Non-uniqueness of symmetric ellipses across axis orientations (Lemma 2.1, `Pythagorean_conics_MJVG.tex:90-94, 154-156`, `arXiv:2511.00007v1`)**:
   In the elliptic case (`0 < e < 1`), after solving for the focal-axis semi-axes `(a₁, b₁)` when the vertex is `(a₁, 0)`, the proof remarks that the case `(0, b)` is similar and concludes uniqueness. In fact, for every `k = l / f > 0` (including whenever `k > 2 * √(1 - e²)`), both the focal-axis ellipse and the non-focal-axis ellipse through `A`, `B`, and `sagittaPoint A B n f` exist, are invariant under perpendicular-bisector reflection, and are distinct (`E₁ ≠ E₂`, since their focal axes are orthogonal and `a₁ > b₂`).
   - Counterexample: `Papers.arxiv_2511_00007.errata_nonunique_ellipse` in [EllipseClassification.lean](Papers/arxiv_2511_00007/EllipseClassification.lean) (`A = (-2, 0)`, `B = (2, 0)`, `f = 1 / 2`, `e = √3 / 2`).
   - Repaired statements: orientation-fixed uniqueness (`Papers.arxiv_2511_00007.ellipseConic_unique`, `Papers.arxiv_2511_00007.nonfocalEllipseConic_unique` in [EllipseChords.lean](Papers/arxiv_2511_00007/EllipseChords.lean)) and exact two-branch axis-free classification (`Papers.arxiv_2511_00007.ellipseConic_symm_unique` in [EllipseClassification.lean](Papers/arxiv_2511_00007/EllipseClassification.lean)); Theorem 2.1 holds for both families (`pythagorean_conic_theorem` and `pythagorean_nonfocal_ellipse_theorem`).

2. **Factor of `2` in the hyperbolic sagitta upper bound (Lemma 2.1, `Pythagorean_conics_MJVG.tex:171`, `arXiv:2511.00007v1`)**:
   For `e > 1`, line 171 writes `f < l / √(e² - 1) = l / b` for `a = l² / (8f(e² - 1)) - f / 2 > 0`, missing a factor of `2` in the denominator (solving `a > 0` yields `f < l / (2 * √(e² - 1))`, equivalently `k > 2 * √(e² - 1)`) and identifying `√(e² - 1) = b / a` with `b`.
   - Counterexample: `Papers.arxiv_2511_00007.errata_hyperbola_sagitta_bound` in [HyperbolaAndUnifiedChords.lean](Papers/arxiv_2511_00007/HyperbolaAndUnifiedChords.lean) (`e = √2`, `l = 2`, `f = 3 / 2`).
   - Repaired statements: `Papers.arxiv_2511_00007.hyperbolaConic_mem`, `Papers.arxiv_2511_00007.hyperbolaConic_unique`, and `Papers.arxiv_2511_00007.hyperbolaConic_symm_unique` in [HyperbolaAndUnifiedChords.lean](Papers/arxiv_2511_00007/HyperbolaAndUnifiedChords.lean) impose the sharp bound `2 * √(e² - 1) < l / f`.

3. **Non-existence of a center of symmetry for parabolas (Lemma 2.2, `Pythagorean_conics_MJVG.tex:177-181`, `arXiv:2511.00007v1`)**:
   Lemma 2.2 states subtended-angle constancy from the center or focus for all `e ∈ [0, +∞)`, whereas a non-degenerate parabola (`e = 1`) has no center of point symmetry in `ℝ²`.
   - Counterexample: `Papers.arxiv_2511_00007.errata_parabola_no_center` in [TriangleSubtendedAngles.lean](Papers/arxiv_2511_00007/TriangleSubtendedAngles.lean).
   - Repaired statements: focal angle constancy holds for all `e ∈ [0, +∞)` (`angle_unifiedChordFocus_const`, `rightTriangle_focal_angles_eq`), and central angle constancy holds for all central conics `e ∈ [0, +∞) \ {1}` (`angle_centralConicCenter_const`, `rightTriangle_central_angles_eq`).

4. **Polar arc-length speed square root and hyperbolic `j(x)` sign (Theorem 2.1, `Pythagorean_conics_MJVG.tex:278, 281, 289`, `arXiv:2511.00007v1`)**:
   Lines 278 and 281 write the polar speed integrand as `de(1 ± 2e cos θ + e²) / (1 ∓ e cos θ)⁴` instead of `de √(1 ∓ 2e cos θ + e²) / (1 ∓ e cos θ)²` (and write `α` instead of the focal half-angle `β`), and line 289 writes `j(x) = x / (8(1 - e²)) - 1 / (2x)` instead of `j(x) = x / (8(e² - 1)) - 1 / (2x)`.
   - Counterexamples: `Papers.arxiv_2511_00007.errata_polar_integrand_sqrt_omission` and `Papers.arxiv_2511_00007.errata_hyperbola_j_sign` in [PythagoreanTheorem.lean](Papers/arxiv_2511_00007/PythagoreanTheorem.lean).
   - Repaired statements: `EuclideanGeometry.norm_deriv_polarConicCurve_eq` and `EuclideanGeometry.curveArcLength_polarConicCurve` in `PaperLib.Geometry.Euclidean.FocusDirectrixConic`, `chordConicArcLength_eq_mul` in [PolarConicArcs.lean](Papers/arxiv_2511_00007/PolarConicArcs.lean), and `pythagorean_conic_theorem` in [PythagoreanTheorem.lean](Papers/arxiv_2511_00007/PythagoreanTheorem.lean).

## Module Overview

| Module | Source Reference (`arXiv:2511.00007v1`) | Key Declarations |
| :--- | :--- | :--- |
| [ChordGeometry.lean](Papers/arxiv_2511_00007/ChordGeometry.lean) | Section 2, Lemma 2.1 (`e = 0`), Figures 1–2 | `chordMidpoint`, `chordUnitDir`, `sagittaPoint`, `chordPerpReflect`, `circleConicRadius`, `circleConicCenter`, `circleConic_mem`, `circleConic_symm`, `circleConic_perpBisector`, `circleConic_unique` |
| [ParabolaChords.lean](Papers/arxiv_2511_00007/ParabolaChords.lean) | Section 2, Lemma 2.1 (`e = 1`), Figure 3 | `parabolaFocalParam`, `parabolaFocus`, `parabolaDirectrix`, `parabolaConic_mem`, `parabolaConic_symm`, `parabolaConic_unique`, `parabolaFocus_tangent_circle`, `parabolaFocus_of_tangent_circle`, `parabolaFocus_of_tangent_circle_axis`, `parabolaConic_symm_unique` |
| [EllipseChords.lean](Papers/arxiv_2511_00007/EllipseChords.lean) | Section 2, Lemma 2.1 (`0 < e < 1`), Figures 4–5 | `ellipseMajorAxis`, `ellipseMinorAxis`, `ellipseChordOffset`, `ellipseChordOffset_pos_iff`, `ellipseChordOffset_pos_iff_ratio`, `ellipseCenter`, `ellipseFocus`, `ellipseDirectrix`, `ellipseConic_mem_of_pos`, `ellipseConic_mem`, `ellipseConic_symm`, `ellipseConic_unique`, `nonfocalEllipseMinorAxis`, `nonfocalEllipseMajorAxis`, `nonfocalEllipseCenter`, `nonfocalEllipseFocus`, `nonfocalEllipseDirectrix`, `nonfocalEllipseConic_mem`, `nonfocalEllipseConic_symm`, `nonfocalEllipseConic_unique` |
| [EllipseClassification.lean](Papers/arxiv_2511_00007/EllipseClassification.lean) | Section 2, Lemma 2.1 (`0 < e < 1`), Figures 4–5 | `ellipseConic_symm_unique`, `errata_nonunique_ellipse`, `ellipseConic_witness` |
| [HyperbolaAndUnifiedChords.lean](Papers/arxiv_2511_00007/HyperbolaAndUnifiedChords.lean) | Section 2, Lemma 2.1 (`e > 1`) and Theorem 2.1 (`d * e`), Figure 6 | `hyperbolaTransAxis`, `hyperbolaConjAxis`, `hyperbolaChordOffset`, `hyperbolaCenter`, `hyperbolaFocus`, `hyperbolaDirectrix`, `hyperbolaConic_mem`, `hyperbolaConic_symm`, `hyperbolaConic_unique`, `hyperbolaConic_symm_unique`, `focalSymmetricFocusOffset`, `focalSymmetricDirectrixDist`, `ellipseDirectrixDist_eq`, `parabolaDirectrixDist_eq`, `hyperbolaDirectrixDist_eq`, `ellipseDirectrix_eq_unified`, `parabolaDirectrix_eq_unified`, `hyperbolaDirectrix_eq_unified`, `errata_hyperbola_sagitta_bound` |
| [PythagoreanCenter.lean](Papers/arxiv_2511_00007/PythagoreanCenter.lean) | Section 2 (right-triangle frame and altitude midpoint), Figure 7 | `sideLength1`–`3`, `pythagorean_rightTriangle`, `sagitta_pythagorean`, `outwardNormal1`–`3`, `altitudeFoot_zero_eq`, `height_zero_eq`, `pythagoreanCenter`, `pythagoreanCenter_eq`, `rightTriangle345` |
| [HomotheticTriangles.lean](Papers/arxiv_2511_00007/HomotheticTriangles.lean) | Section 2 (homothetic enveloping triangles), Figure 7 | `homothetyScale`, `envelopingVertex`, `envelopingTriangle`, `envelopingLine1`–`3`, `affineSpan_envelopingVertex_one_two`, `affineSpan_envelopingVertex_two_zero`, `affineSpan_envelopingVertex_zero_one`, `envelopingTriangle_rightAngle`, `envelopingTriangle_sideLengths`, `dist_envelopingVertex_zero_points_zero`, `infDist_pythagoreanCenter_envelopingLine1`, `pythagoreanCenter_envelopingTriangle`, `envelopingVertex_homothety`, `envelopingTriangle_homothety` |
| [ChordSubtendedAngles.lean](Papers/arxiv_2511_00007/ChordSubtendedAngles.lean) | Section 2, Lemma 2.2, Figures 4–5 | `focalHalfAngle`, `unifiedChordFocus`, `angle_chordEndpoints_unifiedChordFocus`, `angle_unifiedChordFocus_const`, `tan_focalHalfAngle_ellipse`, `ellipseCentralHalfAngle`, `tan_ellipseCentralHalfAngle`, `angle_ellipseCenter_half`, `centralConicCenter`, `angle_centralConicCenter_const`, `angle_nonfocalEllipseCenter_const`, `angle_nonfocalEllipseFocus_const` |
| [TriangleSubtendedAngles.lean](Papers/arxiv_2511_00007/TriangleSubtendedAngles.lean) | Section 2, Lemma 2.2 | `rightTriangle_focal_angles_eq`, `rightTriangle_central_angles_eq`, `rightTriangle_nonfocalEllipse_central_angles_eq`, `rightTriangle_nonfocalEllipse_focal_angles_eq`, `errata_parabola_no_center` |
| [PolarConicArcs.lean](Papers/arxiv_2511_00007/PolarConicArcs.lean) | Section 2, Theorem 2.1 (polar parameterization), Figure 8 | `polarSpanHalfAngle`, `polarSpanHalfAngle_eq_focalHalfAngle`, `one_add_e_mul_cos_polarSpanHalfAngle_pos`, `polarConicCurve_chord_mem`, `polarConicCurve_chord_mem_ellipse`, `polarConicCurve_chord_mem_parabola`, `polarConicCurve_chord_mem_hyperbola`, `polarConicCurve_chord_injOn`, `polarCircleCurve_chord_mem`, `polarCircleCurve_chord_injOn`, `chordConicArcLength`, `conicArcScaleFactor`, `chordConicArcLength_eq_mul`, `conicArcScaleFactor_pos` |
| [PythagoreanTheorem.lean](Papers/arxiv_2511_00007/PythagoreanTheorem.lean) | Section 2, Theorem 2.1 | `nonfocalHalfAngle`, `nonfocalEllipseCurve`, `nonfocalEllipseScaleFactor`, `nonfocalEllipseArcLength`, `nonfocalEllipseArcLength_eq_mul`, `pythagorean_conic_theorem`, `pythagorean_nonfocal_ellipse_theorem`, `errata_polar_integrand_sqrt_omission`, `errata_hyperbola_j_sign`, `witness_pythagorean_conic_theorem_345`, `witness_pythagorean_nonfocal_ellipse_theorem_345` |
