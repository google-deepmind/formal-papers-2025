# Outer Length Billiards on Polygons (`arXiv:2510.11869v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lael Edwards-Costa, *Outer length billiards on polygons*
(`arXiv:2510.11869v1`), in `namespace Papers.arxiv_2510_11869`.

## Source & Attribution

- **Title**: *Outer length billiards on polygons*
- **Author(s)**: Lael Edwards-Costa
- **Copyright**: Copyright © 2025 Lael Edwards-Costa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.11869 (`arXiv:2510.11869`, version `arXiv:2510.11869v1`);
  arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All mathematical definitions, constructions, lemmas, propositions, theorems, and
  corollaries compiled in `fourth_polygons.tex` (1,212 lines) are
  formalized on canonical `Mathlib` and `PaperLib` carriers (`EuclideanSpace ℝ (Fin 2)`,
  `Polygon`, `Affine.Triangle`, `Affine.Simplex.exsphere`, `EuclideanGeometry.Sphere`,
  `AffineSubspace.perpBisector`, `ConvexBody`, `Convex.radialFun`, `Metric.hausdorffDist`,
  `Metric.diam`, `dimH`, `MeasureTheory.volume`).
  - Minor statement discrepancies identified in `fourth_polygons.tex` are addressed with both
    verified genuine-carrier counterexamples/refutations and sharp repaired positive theorems (see `## Formalization Notes` below).
  - Open conjectures and problems in Section 5 (`fourth_polygons.tex:1074-1209`) are formalized as
    `Prop` definitions alongside proved implications and explicit witnesses.
  - Purely expository remarks (`fourth_polygons.tex:93, 367, 792`) and numerical portrait figures
    carry no formal theorem claims beyond the proved singularity measure-zero theorem and square
    piece classification.

## Module Inventory

- [`Papers/arxiv-2510.11869.lean`](Papers/arxiv_2510_11869/) — top-level module re-exporting all 25
  leaf modules below.
- [`SupportLines.lean`](Papers/arxiv_2510_11869/SupportLines.lean) — left/right planar support lines,
  `IsOneStepNonsingular`, `rightTouchPoint`, and scaling equivariance.
- [`Defs.lean`](Papers/arxiv_2510_11869/Defs.lean) — auxiliary circle, `thirdSupportLine`, `outerLengthBilliard`,
  `nonsingularDomain`, `WrapsAroundAt`, `onceAroundOrbit`, `lemma_uniform`, and scaling theorems.
- [`ExtouchTriangle.lean`](Papers/arxiv_2510_11869/ExtouchTriangle.lean) — triangle excircles, `extouchTriangle`,
  corrected `eq:sl`/`eq:Ryzxa` (`four_mul_volume_sq_eq_extouch_*`), and Theorem 1
  (`exists_extouchTriangle_eq`).
- [`TrianglePeriodic.lean`](Papers/arxiv_2510_11869/TrianglePeriodic.lean) — `extouchTriangle_iff_threePeriodicOrbit`,
  3-periodic orbit corollary for triangles/3-gons, and refutations `not_eq_sl_literal`,
  `not_eq_Ryzxa_literal`.
- [`FocalEllipses.lean`](Papers/arxiv_2510_11869/FocalEllipses.lean) — `symplecticPolarDual`, `symmetrizedBody`,
  `planarWidth`, `focalEllipse`, confocal/nested Hausdorff bounds (`lem:eccentricity`, `lem:foci`,
  `lem:confocal`).
- [`TwoGonMap.lean`](Papers/arxiv_2510_11869/TwoGonMap.lean), [`TwoGonEllipse.lean`](Papers/arxiv_2510_11869/TwoGonEllipse.lean),
  [`TwoGonAttraction.lean`](Papers/arxiv_2510_11869/TwoGonAttraction.lean) — Proposition 2.1 (`prop:2-gon`): 2-gon
  bijectivity (`bijOn_outerLengthBilliard_twoGon`), inner billiard identification
  (`isEllipseInnerBilliardStep_outerLengthBilliard_twoGon`), and major-axis attraction.
- [`PolygonalDefs.lean`](Papers/arxiv_2510_11869/PolygonalDefs.lean), [`PolygonalVertices.lean`](Papers/arxiv_2510_11869/PolygonalVertices.lean),
  [`PolygonalVirtual.lean`](Papers/arxiv_2510_11869/PolygonalVirtual.lean),
  [`PolygonalRegularity.lean`](Papers/arxiv_2510_11869/PolygonalRegularity.lean) — polygonal side extensions, `leftVertex`,
  `rightVertex`, `IsSteady`/`IsUnsteady`, `virtualEndpoint`, `lem:obtuse`, piecewise continuity, and
  clockwise side-ray discontinuity.
- [`SingularityMeasureZero.lean`](Papers/arxiv_2510_11869/SingularityMeasureZero.lean) — `volume_compl_sdiff_nonsingularDomain_eq_zero`
  (singularity set of `nonsingularDomain` has Lebesgue measure zero).
- [`OrbitCrossings.lean`](Papers/arxiv_2510_11869/OrbitCrossings.lean) — far-field two-step clockwise orientation,
  repaired `lem:crossings`, repaired `cor:unsteady_count`, jump-sum bound `≤ 4 * Q.perimeter`, and
  `perimeter_le_four_mul_diam`.
- [`OnceAroundOrbit.lean`](Papers/arxiv_2510_11869/OnceAroundOrbit.lean) — `virtualEllipse`, repaired `lem:unsteady`,
  finite-time once-around wrap existence, and Theorem 2 (`thm_circle`).
- [`CircleCenterMidpoint.lean`](Papers/arxiv_2510_11869/CircleCenterMidpoint.lean) — reverse non-singularity, preimage
  injectivity, and Proposition 4.1 (`prop:mid`, `midpoint_circleCenter_mem_perpBisector`).
- [`CenterAsymptotics.lean`](Papers/arxiv_2510_11869/CenterAsymptotics.lean) — `lem:phi`, `lem:radius`,
  `circleCenter_sub_symplecticPolarDual_bound`, and counterexamples to unscaled `|r - 1| ≤ C₁`.
- [`CircleCentersTheorem.lean`](Papers/arxiv_2510_11869/CircleCentersTheorem.lean) — positive orbit scaling covariance,
  `annulus_bound_smul`, and Theorem 3 (`thm_centers_of_annulus`, `thm_centers`).
- [`SquarePieces.lean`](Papers/arxiv_2510_11869/SquarePieces.lean) — `stdSquare`, 16 realized piece domains
  (`squarePiece_exhaustive`), and unboundedness of the 12 non-bounded pieces (`fig:square`).
- [`SquareAndConjectures.lean`](Papers/arxiv_2510_11869/SquareAndConjectures.lean) — Section 5.1 conjectures/question and
  implications, Section 5.2 piece words (`wordA4Repaired`, `wordTRightStrip`), literal itinerary
  refutations, `squareAsymptoticStepConjecture`, and 3-step witness
  `followsPieceItinerary_witness_T124_E4_E2`.
- [`OrbitErrataSetup.lean`](Papers/arxiv_2510_11869/OrbitErrataSetup.lean),
  [`AffineFormInterval.lean`](Papers/arxiv_2510_11869/AffineFormInterval.lean),
  [`AffineFormBilliard.lean`](Papers/arxiv_2510_11869/AffineFormBilliard.lean),
  [`OrbitErrataCounterexamples.lean`](Papers/arxiv_2510_11869/OrbitErrataCounterexamples.lean),
  [`OrbitErrataProofs.lean`](Papers/arxiv_2510_11869/OrbitErrataProofs.lean) — exact-integer affine-form stepper and
  verified genuine-carrier counterexamples/refutations for literal `lem:crossings`,
  `cor:unsteady_count`, `lem:unsteady`, and the Theorem 2 proof jump-sum inequalities.

## Source Correspondence

| Paper item (`fourth_polygons.tex`) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Def. 1.2 (§1.3 Construction, `fourth_polygons.tex:L143-154`) | `IsSupportLine`, `leftSupportLine`, `rightSupportLine`, `auxCircle`, `thirdSupportLine`, `outerLengthBilliard` | Formalized |
| §2.1 Singularities & continuity (`L188-211`) | `isOneStepNonsingular_hull_iff`, `continuousOn_outerLengthBilliard`, `not_tendsto_outerLengthBilliard_at_mem_clockwiseSideRay`, `volume_compl_sdiff_nonsingularDomain_eq_zero` | Formalized |
| Prop. 2.1 (`prop:2-gon`, `L229-253`) | `bijOn_outerLengthBilliard_twoGon`, `isEllipseInnerBilliardStep_outerLengthBilliard_twoGon`, `tendsto_infDist_focalMajorAxis_outerLengthBilliard_twoGon`, `tendsto_infDist_focalMajorAxis_twoGonInverse` | Formalized |
| §2.3 Extouch triangle def (`L279-299`) | `extouchCircle`, `extouchPoint`, `extouchTriangle`, `extouchTriangle_iff_threePeriodicOrbit` | Formalized |
| Eqs. (2)–(3) (`eq:sl`, `eq:Ryzxa`, `L320-333`) | `triSide_extouchTriangle_*_sq`, `four_mul_volume_sq_eq_extouch_*`; refutations `not_eq_sl_literal`, `not_eq_Ryzxa_literal`, `exists_triangle_not_eq_sl_literal` | Repaired (`## Formalization Notes`) |
| Theorem 1 (`thm:extouch`, `L300-304`) | `exists_extouchTriangle_eq` | Formalized |
| Corollary 2.3 (`L306-309`) | `exists_threePeriodicOrbit_triangle`, `exists_threePeriodicOrbit_polygon_three` | Formalized |
| Def. 3.1 (`defn:dual`, `L391-396`) | `symplecticPolarDual`, `symmetrizedBody`, `radialFun_symplecticPolarDual`, `radialFun_symplecticPolarDual_symmetrizedBody` | Formalized |
| Lemma 3.2 (`lem:uniform`, `L413-417`) | `lemma_uniform` | Formalized |
| Remark 3.3 (`L419-424`) | `abs_dist_sub_dist_le_diam` | Formalized |
| Def. 3.4 Once-around orbit (`L434-445`) | `nonsingularDomain`, `relPolarArg`, `WrapsAroundAt`, `onceAroundOrbit` | Formalized |
| Theorem 2 (`thm:circle`, `L447-454`) | `thm_circle` (proof jump-sum refutation: `exists_counterexample_L780_jump_sum`, `not_L780_jump_sum_literal`) | Formalized; proof constants repaired (`## Formalization Notes`) |
| §3.2 Virtual table & `L`, `R` (`L456-510`) | `leftVertex`, `rightVertex`, `IsSteady`, `IsUnsteady`, `virtualEndpoint`, `virtualEllipse`, `outerLengthBilliard_eq_virtualSegment` | Formalized |
| Lemma 3.5 (`lem:obtuse`, `L512-528`) | `two_mul_pi_div_three_le_angle_virtualEndpoint` | Formalized |
| Lemma 3.6 (`lem:crossings`, `L530-547`) | `isUnsteady_iff_segment_inter_ccw`, `isUnsteady_succ_iff_segment_inter_cw`, `segment_inter_allSideExtensions_iff`; refutation `exists_counterexample_lem_crossings`, `not_lem_crossings_literal` | Repaired (`## Formalization Notes`) |
| Corollary 3.7 (`cor:unsteady_count`, `L560-573`) | `card_isUnsteady_le_four_mul`, `card_maximalSteadyRuns_le_four_mul_add_one`; refutations `exists_counterexample_cor_unsteady_count`, `not_cor_unsteady_count_literal`, `exists_counterexample_cor_unsteady_runs`, `not_cor_unsteady_runs_literal` | Repaired (`## Formalization Notes`) |
| Lemma 3.8 (`lem:eccentricity`, `L589-607`) | `focalEllipse_max_norm_sub_min_norm_le` | Formalized |
| Lemma 3.9 (`lem:foci`, `L616-646`) | `focalEllipseThrough_tangent_and_subset_of_wbtw` | Formalized |
| Lemma 3.10 (`lem:confocal`, `L648-687`) | `hausdorffDist_confocal_focalEllipse_le` | Formalized |
| Lemma 3.11 (`lem:unsteady`, `L696-758`) | `hausdorffDist_virtualEllipse_le_of_isSteady_succ`, `hausdorffDist_virtualEllipse_le`; refutation `exists_counterexample_lem_unsteady`, `not_lem_unsteady_literal` | Repaired (`## Formalization Notes`) |
| Proposition 4.1 (`prop:mid`, `L823-871`) | `IsReverseNonsingular`, `outerLengthBilliard_hull_injOn`, `midpoint_circleCenter_mem_perpBisector`, `exists_ne_midpoint_circleCenter_mem_perpBisector` | Formalized |
| Theorem 3 (`thm:centers`, `L892-909`) | `thm_centers_of_annulus`, `thm_centers`, `annulus_bound_smul` | Formalized; uniform constants clarified (`## Formalization Notes`) |
| Lemma 4.2 (`lem:phi`, `L915-986`) | `lemma_phi`, `lemma_phi_mul`; unscaled refutation `not_unscaled_lemma_phi` | Repaired (`## Formalization Notes`) |
| Lemma 4.3 (`lem:radius`, `L988-1033`) | `lemma_radius`, `lemma_radius_mul`; unscaled refutation `not_unscaled_lemma_radius` | Repaired (`## Formalization Notes`) |
| §5.1 Conjectures & Question (`L1084-1117`) | `everyPolygonAdmitsThreePeriodicOrbit`, `existsPolygonWithUnboundedOrbit`, `singularitySet`, `polygonSingularityDimHGtOneAndDenseOrbit`, `polygonSingularityDimHGtOneAndDenseOrbit_imp_unboundedOrbit` | Formalized as `Prop` defs + implication |
| Conjecture 5.4 (`conj:square`, `L1135-1139`) | `squareOpenBallDivergingOrbitConjecture`, `squareOpenBallDivergingOrbitConjecture_imp_unboundedOrbit` | Formalized as `Prop` def + implication |
| §5.2 Square pieces (`fig:square`, `L1144-1189`) | `stdSquare`, `squarePieceDomain`, `realizedSquareTriples`, `boundedSquareTriples`, `squarePiece_exhaustive`, `nonempty_squarePieceDomain_of_mem_realized`, `not_isBounded_squarePieceDomain_of_mem_sdiff` | Formalized |
| §5.2 Piece itineraries (`L1191-1208`) | `FollowsPieceItinerary`, `ValidPieceWord`, `wordA4Repaired`, `wordTRightStrip`, `validPieceWord_wordTRightStrip_append`, `squareAsymptoticStepConjecture`, `followsPieceItinerary_witness_T124_E4_E2`; refutations `not_followsPieceItinerary_wordA4Literal`, `not_followsPieceItinerary_posX_wordTRepaired` | Repaired (`## Formalization Notes`) + witness |

## Formalization Notes

This file records mathematical statement discrepancies identified while formalizing Lael
Edwards-Costa, *Outer length billiards on polygons* (`arXiv:2510.11869v1`, source file
`fourth_polygons.tex`). All refutation theorems and repaired positive
theorems below live inside `namespace Papers.arxiv_2510_11869` and are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Equations (2)–(3): Missing Factor of `4` in Extouch Side Relations (`eq:sl`, `eq:Ryzxa`)

- **Source location**: `fourth_polygons.tex:320-333` (`arXiv:2510.11869v1`).
- **Discrepancy**: Equations (2)–(3) (`eq:sl` and `eq:Ryzxa`) write
  $$a^2 = x^2 - \frac{|R|^2}{yz}, \quad b^2 = y^2 - \frac{|R|^2}{zx}, \quad c^2 = z^2 - \frac{|R|^2}{xy},$$
  and $|R|^2 = yz(x^2 - a^2) = zx(y^2 - b^2) = xy(z^2 - c^2)$, omitting a factor of $4$ on
  $|R|^2$. Using $a = \frac{2|R|}{s_R}\dots$ / $s_R^2 = \dots$ gives $a^2 = x^2 - 4|R|^2/(yz)$
  (equivalently $4|R|^2 = yz(x^2 - a^2) = zx(y^2 - b^2) = xy(z^2 - c^2)$). (At
  `fourth_polygons.tex:347`, $f(a) = -|T|$ similarly omits scaling/squaring, though $f(a) < 0$
  still holds.)
- **Formal refutation (`TrianglePeriodic.lean`)**:
  - `not_eq_sl_literal`
  - `not_eq_Ryzxa_literal`
  - `exists_triangle_not_eq_sl_literal` (witnessed on `unitRightTriangle`)
- **Repaired formalization (`ExtouchTriangle.lean`, `TrianglePeriodic.lean`)**:
  - `four_mul_volume_sq_eq_extouch_zero`, `four_mul_volume_sq_eq_extouch_one`,
    `four_mul_volume_sq_eq_extouch_two`
  - `triSide_extouchTriangle_zero_sq`, `triSide_extouchTriangle_one_sq`,
    `triSide_extouchTriangle_two_sq`

### 2. Lemma 3.6 (`lem:crossings`): Orientation of Side-Extension Crossings

- **Source location**: `fourth_polygons.tex:530-534` (`arXiv:2510.11869v1`).
- **Discrepancy**: Literal Lemma 3.6 states that if $|x_i| \ge 8d$, then $x_i$ is unsteady if and
  only if the segment $x_i x_{i+2}$ intersects *a* side extension of $Q$. However, $x_i x_{i+2}$
  can cross a *clockwise* side extension even when $x_i$ is steady (which happens precisely when
  $x_{i+1} = T(x_i)$ is unsteady).
- **Formal refutation (`OrbitErrataProofs.lean`, `OrbitErrataCounterexamples.lean`)**:
  - `exists_counterexample_lem_crossings`, `not_lem_crossings_literal` (certified on `stdSquare`
    near `(-100, -4)` via `stdSquare_cross_cert`, where $\|x\| \ge 8d$ and $x$ is steady, yet
    `segment ℝ x (T (T x))` intersects `clockwiseSideRay stdSquare 2`).
- **Repaired formalization (`OrbitCrossings.lean`)**:
  - `isUnsteady_iff_segment_inter_ccw` (`IsUnsteady Q x ↔ ∃ j, (segment ℝ x (T (T x)) ∩ counterclockwiseSideRay Q j).Nonempty`)
  - `isUnsteady_succ_iff_segment_inter_cw` (`IsUnsteady Q (T x) ↔ ∃ j, (segment ℝ x (T (T x)) ∩ clockwiseSideRay Q j).Nonempty`)
  - `segment_inter_allSideExtensions_iff` (`(segment ℝ x (T (T x)) ∩ allSideExtensions Q).Nonempty ↔ IsUnsteady Q x ∨ IsUnsteady Q (T x)`)

### 3. Corollary 3.7 (`cor:unsteady_count`): Sharp Unsteady Point and Steady-Run Bounds

- **Source location**: `fourth_polygons.tex:560-564` (`arXiv:2510.11869v1`).
- **Discrepancy**: Literal Corollary 3.7 (`cor:unsteady_count`) states that there are at most $2n + 1$
  unsteady points in the once-around orbit $\mathcal{O}(x)$ and at most $2n$ steady phases. Because
  both counterclockwise and clockwise side extensions can be crossed by even steps and by odd steps
  (at most once per parity per ray), the sharp bounds along the once-around orbit are $4n$ unsteady
  points and $4n + 1$ maximal steady runs, and the literal bounds $2n + 1$ and $2n$ fail even when
  $|y| \ge 8d$ throughout the entire once-around orbit.
- **Formal refutations (`OrbitErrataProofs.lean`, `OrbitErrataCounterexamples.lean`)**:
  - `exists_counterexample_cor_unsteady_count`, `not_cor_unsteady_count_literal` (certified on
    `stdSquare`, $n = 4$, near `(-24, -3/2)` via `stdSquare_unsteady_count_cert`: $N = 31$,
    $\|y\| \ge 8d$ on all of $\mathcal{O}(x)$, with $10 > 2 \cdot 4 + 1$ distinct unsteady points).
  - `exists_counterexample_cor_unsteady_runs`, `not_cor_unsteady_runs_literal` (certified on
    `smallTri`, $n = 3$, near `(18, 1/5)` via `smallTri_steady_runs_cert`: $N = 30$,
    $\|T^k x\| \ge 8d$ for all $k \le 60$, with $7 > 2 \cdot 3$ maximal contiguous steady runs).
- **Repaired formalization (`OrbitCrossings.lean`)**:
  - `card_isUnsteady_even_le_two_mul`, `card_isUnsteady_odd_le_two_mul`,
    `card_isUnsteady_le_four_mul` ($\le 4n$ unsteady indices in $\{0, \dots, 2N - 1\}$)
  - `card_steadyRunStarts_le_four_mul_add_one`, `card_maximalSteadyRuns_le_four_mul_add_one`
    ($\le 4n + 1$ maximal steady runs in $\{0, \dots, 2N - 1\}$)

### 4. Lemma 3.11 (`lem:unsteady`): Hypothesis Needed on `x_{i+1}` and Two-Step Jump Bound

- **Source location**: `fourth_polygons.tex:696-701` (and proof line `754`) (`arXiv:2510.11869v1`).
- **Discrepancy**: Literal Lemma 3.11 (`lem:unsteady`) states that if $|x_i| \ge 6d$, then
  $d_H(E_i, E_{i+1}) \le 2|l_i r_{i+1}|$. Its proof uses $x_{i+2} \in E_{i+1}$ (`fourth_polygons.tex:754`),
  which holds when $x_{i+1}$ is steady, but fails when $x_i$ is steady ($|l_i r_{i+1}| = 0$) and
  $x_{i+1}$ is unsteady (`|l_{i+1} r_{i+2}| > 0`). In addition, `fourth_polygons.tex:724` repeats
  the vertex triple $(A, B, C) = (r_i, r_{i+1}, f_i)$ for the second application of Lemma 3.9
  (`lem:foci`) where $(f_i, r_{i+1}, r_i)$ / $(r_{i+1}, f_i, r_i)$ is intended.
- **Formal refutation (`OrbitErrataProofs.lean`, `OrbitErrataCounterexamples.lean`)**:
  - `exists_counterexample_lem_unsteady`, `not_lem_unsteady_literal` (certified on `smallTri` near
    `(-17, -10)` via `smallTri_unsteady_cert`: $\|x\| \ge 6d$ and $x$ is steady so
    $2|l_0 r_1| = 0$, while $T x$ is unsteady and $d_H(E_0, E_1) \ge 1/20$).
- **Repaired formalization (`OnceAroundOrbit.lean`)**:
  - `hausdorffDist_virtualEllipse_le_of_isSteady_succ` (`d_H(E_i, E_{i+1}) ≤ 2|l_i r_{i+1}|` when
    `|x_i| ≥ 6d` and `IsSteady Q (T x)`)
  - `hausdorffDist_virtualEllipse_le` (`d_H(E_i, E_{i+1}) ≤ 2|l_i r_{i+1}| + 2|l_{i+1} r_{i+2}|`
    unconditionally for `|x_i| ≥ 8d`)

### 5. Proof of Theorem 2 (`thm:circle`): Jump-Sum Bound and Annulus Constants

- **Source location**: `fourth_polygons.tex:780-789` (`arXiv:2510.11869v1`).
- **Discrepancy**: In the proof of Theorem 2 (`thm:circle`), `fourth_polygons.tex:780-786` bounds
  the once-around jump sum via
  $2 \sum_{i\text{ unst.}} |r_{i+1} l_i| \le 4p$ and takes $C_1 = 4p + 3d \le (4\pi + 3)d$ and
  $C_2 = (4\pi + 11)d$. Because both parities cross each side extension up to twice,
  $\sum_{i < 2N} |l_i r_{i+1}|$ can exceed $2p$ (up to $4p$), making $2\sum |l_i r_{i+1}|$ exceed
  $4p$ and $2\sum |l_i r_{i+1}| + 3d$ exceed $(4\pi + 3)d$, and the two-step bound in
  `hausdorffDist_virtualEllipse_le` doubles the cumulative Hausdorff sum bound to $16p$. The
  existence statement of Theorem 2 itself holds unconditionally.
- **Formal refutation (`OrbitErrataProofs.lean`, `OrbitErrataCounterexamples.lean`)**:
  - `exists_counterexample_L780_jump_sum`, `not_L780_jump_sum_literal` (certified on `stdSquare`,
    $p = 8$, $d = 2\sqrt{2}$, near `(-24, -3/2)` via `stdSquare_unsteady_count_cert`: $\|y\| \ge 8d$
    throughout $\mathcal{O}(x)$, while $2\sum |l_i r_{i+1}| \ge 40 > 4p = 32$ and
    $2\sum |l_i r_{i+1}| + 3d > (4\pi + 3)d$).
- **Repaired formalization (`OrbitCrossings.lean`, `OnceAroundOrbit.lean`)**:
  - `sum_range_dist_left_right_le_four_mul_perimeter` (`∑ i < 2N, dist (Q l_i) (Q r_{i+1}) ≤ 4 * p`)
  - `sum_dist_unsteady_le_four_mul_perimeter`, `perimeter_le_four_mul_diam`
  - `thm_circle` proved unconditionally with $C_1 = 16 p + 8 d$ and $C_2 = 16 p + 19 d$.

### 6. Section 4 (`thm:centers`, `lem:phi`, `lem:radius`): Scaled Annulus Condition and Uniform Constants

- **Source location**: `fourth_polygons.tex:892-994` (`arXiv:2510.11869v1`).
- **Discrepancy**:
  1. Lemmas 4.2 (`lem:phi`, `L917`) and 4.3 (`lem:radius`, `L990`) state the unscaled hypothesis
     $|r - 1| \le C_1$ instead of the scaled annulus hypothesis $|r - 1| \le d C_1$ obtained by
     rescaling Theorem 2 from $K$ to $Q = d K$ (as used in `L941`, $r = 1 + O(d)$). Without the
     factor of $d$, fixed points with $|r - 1| = 1$ (e.g., $x = (2, 0)$) violate both asymptotic
     estimates as $d \to 0^+$.
  2. In Theorem 3 (`thm:centers`, `L898`, `L902-903`), the annulus width for $Q = dK$ is $2d C_1$
     (printed as $2d C_2$), and $\varepsilon, C_3 > 0$ depend uniformly on the diameter-1 polygon
     $K$ across all $d \in (0, \min(1/C_2, \varepsilon)]$, rather than on $Q = d K$.
- **Formal refutations (`CenterAsymptotics.lean`)**:
  - `not_unscaled_lemma_phi`, `not_unscaled_lemma_radius` (counterexamples on `unitDiamSquareBody`
    at $x = (2, 0)$).
- **Repaired formalization (`CenterAsymptotics.lean`, `CircleCentersTheorem.lean`)**:
  - `lemma_phi`, `lemma_phi_mul`, `lemma_radius`, `lemma_radius_mul` under $|r - 1| \le d C_1$
  - `annulus_bound_smul`, `circleCenter_sub_symplecticPolarDual_bound`, `thm_centers_of_annulus`,
    and `thm_centers`.

### 7. Section 5.2 (`sec:square`): Square Block `A_{4,n}` and Strip Alignment for `T_n`

- **Source location**: `fourth_polygons.tex:1196-1205` (`arXiv:2510.11869v1`).
- **Discrepancy**:
  1. Line `1196` defines $A_{4,n} := T_{423} \circ (E_3 \circ E_1)^n \circ E_3 \circ T_{124}$.
     However, `T_{124}` (`(0, 1, 3)`) exits with `(L, R) = (1, 3)`, which transitions into
     `E_4 = T_{242}` (`(1, 3, 1)`), not `E_3 = T_{131}` (`(0, 2, 0)`), and the alternating block
     returning to `T_{423}` (`(3, 1, 2)`) uses `(E_4 ∘ E_2)^n ∘ E_4`.
  2. Lines `1200-1205` apply $T_n := B_{1,n} \circ B_{2,n} \circ B_{3,n} \circ A_{2,n} \circ
     A_{1,n} \circ A_{4,n}$ to $(C_x + n C_m, C_y)$ with $C_m > 0$ walking to $+\infty$ in the $+x$
     direction. Because $A_{4,n}$ begins in `T_{124}` (where $x_0 \le 1$ throughout), $(C_x + n C_m,
     C_y)$ leaves `T_{124}` for large $n$; the cyclic conjugate starting with $B_{3,n}$ on the $+x$
     strip `T_{413}` (`wordTRightStrip`) matches the $+x$-strip regime.
- **Formal refutations (`SquareAndConjectures.lean`)**:
  - `not_followsPieceItinerary_wordA4Literal`
  - `not_followsPieceItinerary_posX_wordTRepaired`
- **Repaired formalization (`SquareAndConjectures.lean`)**:
  - `wordA4Repaired`, `wordTRepaired`, `wordTRightStrip`
  - `validPieceWord_wordA4Repaired`, `validPieceWord_wordTRepaired`, `validPieceWord_wordTRightStrip`,
    `validPieceWord_wordTRightStrip_append`, `squareAsymptoticStepConjecture`, and the realized
    3-step orbit witness `followsPieceItinerary_witness_T124_E4_E2` at `(!₂[(1 / 2 : ℝ), 20])`.
