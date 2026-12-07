# Steffen's Flexible Polyhedron Is Embedded (`arXiv:2508.02392v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Victor Alexandrov and Evgenii Volokitin, *"Steffen's flexible polyhedron is embedded. A proof via symbolic computations"* (`arXiv:2508.02392v1`).

## Formalization Notes

All formal counterexamples and repairs below are proved in `Papers/arxiv_2508_02392/Errata.lean` with reference to `av_steffen.tex` (`arXiv:2508.02392v1`).

### 1. Ray Orientation for $v_9$ (`av_steffen.tex`, Section 2, lines 200–205 vs. equation (1) at line 239 and Section 4, line 925)

- **Compiled claim**: Lines 200–205 state that $v_9$ lies on the ray emanating from the midpoint of $\{v_3, v_4\}$ and passing through the midpoint of $\{v_1, v_2\}$. Lines 207–215 place the origin $0$ at the midpoint of $\{v_3, v_4\}$ and direct the positive $z$-semiaxis through the midpoint of $\{v_1, v_2\}$ (so that ray is $\{(0, 0, z) \mid z > 0\}$), whereas equation (1) at line 239 and line 925 set $v_9 = (0, 0, -3\sqrt{31}/2)$ with negative $z$-coordinate.
- **Counterexample**: `erratum1_steffenVertex_eight_notMem_posZRay` proves that `steffenVertex 8` does not lie on the ray from the midpoint of $\{v_3, v_4\}$ through the midpoint of $\{v_1, v_2\}$.
- **Formalization**: `erratum1_repair_steffenVertex_eight_mem_negZRay` proves that $v_9 = (0, 0, -3\sqrt{31}/2)$ lies on the opposite ray (the negative $z$-semiaxis, emanating from the midpoint of $\{v_3, v_4\}$ in the direction opposite to the midpoint of $\{v_1, v_2\}$).

### 2. Endpoint Selection in the Proof of Lemma 1 (`av_steffen.tex`, Section 3, lines 563–567)

- **Compiled claim**: In the case $\dim \widetilde{\sigma}_1 = \dim \widetilde{\sigma}_2 = 2$, after taking an endpoint $v$ of the maximal intersection segment $\tau \subset f(\widetilde{\sigma}_1) \cap f(\widetilde{\sigma}_2)$ not belonging to $f(\widetilde{\sigma}_{12})$ and arranging $v \in f(\sigma_1)$ with $\dim \sigma_1 < 2$, lines 563–567 set $u_1 = (f\vert_{\sigma_1})^{-1}(v) \in \sigma_1$, $u_2 = \widetilde{u}_2 \in \widetilde{\sigma}_2$, and $\sigma_2 = \widetilde{\sigma}_2$ to satisfy $f(u_1) = f(u_2)$.
- **Counterexample**: `erratum2_lemma1_proof_counterexample` constructs two triangles intersecting along a segment $\tau$ with interior collision point $f(\widetilde{u}_1) = f(\widetilde{u}_2)$ and boundary endpoint $v \in \partial f(\widetilde{\sigma}_1) \setminus f(\widetilde{\sigma}_{12})$, where $f(u_1) = v \neq f(\widetilde{u}_2)$.
- **Formalization**: `erratum2_lemma1_proof_repair` proves that taking $u_2 = (f\vert_{\widetilde{\sigma}_2})^{-1}(v) \in \widetilde{\sigma}_2$ (well-defined because $v \in \tau \subset f(\widetilde{\sigma}_2)$ and $f\vert_{\widetilde{\sigma}_2}$ is injective) yields $u_1 \neq u_2$ and $f(u_1) = f(u_2) = v$. The statement of Lemma 1 itself holds unconditionally (`lemma1_not_injective_iff`, `lemma1_not_embedded_iff`).

### 3. Displacement Range of $v_9(t)$ (`av_steffen.tex`, Section 5, lines 1090–1097)

- **Compiled claim**: After verifying embeddedness for $t \in [-\arcsin(9/40), \arcsin(9/40)]$ (approximately $\pm 13.0029^\circ$ around the circle $\gamma$ of radius $3\sqrt{31}/2$), lines 1090–1097 state that the range of displacements of $v_9(t)$ for which $S_t$ is embedded is at least $9\sqrt{2621}/100 \approx 4.60761$.
- **Counterexample**: `erratum3_chord_disp_lt_claimed` and `erratum3_two_sided_span_lt_claimed` prove that for $t = \arcsin(9/40)$, the one-sided chordal displacement $\|v_9(t) - v_9(0)\| < 1.9$, the two-sided chordal span $\|v_9(t) - v_9(-t)\| < 3.8$, and the two-sided circular arc length $3\sqrt{31}\arcsin(9/40) < 3.8$, all strictly below $9\sqrt{2621}/100 > 4.6$.
- **Formalization**: `erratum3_repair_exact_chord_and_span` establishes the exact values $\|v_9(t) - v_9(0)\| = \sqrt{279/2 - (48825/2000)\sqrt{31}} \approx 1.89128$ and $\|v_9(t) - v_9(-t)\| = 27\sqrt{31}/40 \approx 3.75824$ at $t = \arcsin(9/40)$.

## Source & Attribution

- **Title**: *Steffen's flexible polyhedron is embedded. A proof via symbolic computations*
- **Author(s)**: Victor Alexandrov, Evgenii Volokitin
- **Copyright**: Copyright © 2025 Victor Alexandrov, Evgenii Volokitin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.02392 (`arXiv:2508.02392v1`); J. Geom. Graph. 29, No. 1, 79-88 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Every definition, lemma, and theorem in `arXiv:2508.02392v1` is formalized and proved unconditionally in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

1. **General Polyhedral Realizations & Flexes** (`PaperLib/Geometry/Polyhedron/Basic.lean`): barycentric polyhedral maps `AbstractSimplicialComplex.polyhedralMap`, nondegeneracy (`IsPolyhedron`), embeddedness (`IsEmbeddedPolyhedron`), global congruence (`Set.AreCongruent`), continuous flexes (`IsFlexOf`), flexible polyhedra (`IsFlexiblePolyhedron`), and the vertex-pair metric diameter formula.
2. **Combinatorial Triangulation of Steffen's Polyhedron** (`Papers/arxiv_2508_02392/Complex.lean`): the $9$-vertex, $21$-edge, $14$-triangle complex `steffenComplex`, exact edge lengths from the development, coherent face orientation `steffenOrientedFaces`, Euler characteristic $\chi = 2$, and combinatorial $2$-sphere verification.
3. **Exact Radical Coordinates & Volume of $S_0$** (`Papers/arxiv_2508_02392/Coordinates.lean`): exact radical coordinates `(1)` and `(4)`–`(5)` for $v_1, \dots, v_9 \in \mathbb{R}^3$, uniqueness of the trilateration solution `(2)` under the fold orientation `(3)`, verification of all $21$ edge lengths, facewise affine independence, and the Section 4 enclosed volume $\mathrm{Vol}(S_0) = 187\sqrt{83}/(6\sqrt{2})$ coinciding with the volume of $\{v_1, v_2, v_3, v_4\}$.
4. **Intersection Reduction & Orientation Criteria** (`Papers/arxiv_2508_02392/IntersectionLemmas.lean`): tetrahedral determinant $g(x_0, x_1, x_2, x_3) = 6\mathrm{Vol}(x_0, x_1, x_2, x_3)$, cross-dot and $3\times 3$/$4\times 4$ determinant identities, five-point Plücker identities, Lemma 1 (reduction of non-embeddedness to low-dimensional simplex intersections), Lemma 2 ($(\alpha), (\beta), (\gamma)$), and the shared-vertex disjointness criterion.
5. **Self-Intersection Algorithm & Embeddedness of $S_0$** (`Papers/arxiv_2508_02392/AlgorithmAndMain.lean`): the Section 3 edge-triangle search algorithm (`evalAlgorithmPair`, `classifyEdgeTriExact`), soundness of empty output files `out1` and `out2`, verified integer-scaled interval certification (`classifyEdgeTriIv`), and the Section 4 Main Theorem `steffenPolyhedron_isEmbedded` proving that $S_0$ is embedded in $\mathbb{R}^3$.
6. **Continuous Flex & Bellows Volume Invariance** (`Papers/arxiv_2508_02392/Flex.lean`): explicit closed-form trajectory $\{S_t\}_{t \in (-1/2, 1/2)}$, exact preservation of all $21$ edge lengths, diameter-based proof that $S_t$ is not globally congruent to $S_0$ for $t \neq 0$ (`steffenFlex_isFlexOf`, `steffenPolyhedron_isFlexible`), and the Section 6 Bellows identity $\mathrm{Vol}(S_t) = 187\sqrt{83}/(6\sqrt{2})$ across the flex.
7. **Embeddedness & Self-Intersection Thresholds Along $\{S_t\}$** (`Papers/arxiv_2508_02392/FlexEmbeddedness.lean`): Section 5 continuity embeddedness on an open neighborhood $(-\varepsilon, \varepsilon)$ of $0$, $\pm t$ reflection symmetry, symbolic verification that $S_t$ is embedded at $t = \pm\arcsin(9/40)$ (exceeding $13^\circ$ in both directions), and symbolic certification that at $t = \arcsin(19/80)$ the edge $\{v_2(t), v_3(t)\}$ intersects $\{v_7(t), v_8(t), v_9(t)\}$ and the edge $\{v_7(t), v_8(t)\}$ intersects $\{v_1(t), v_2(t), v_3(t)\}$.
8. **Formalization notes & Adjusted formulations** (`Papers/arxiv_2508_02392/Errata.lean`): formal counterexamples and repairs for three minor discrepancies in `arXiv:2508.02392v1` (detailed in `## Formalization Notes`).

## Module Map

| File | Summary |
| --- | --- |
| `PaperLib/Geometry/Polyhedron/Basic.lean` | Polyhedral realizations, embeddedness, congruence, continuous flexes, and metric diameter |
| `Papers/arxiv_2508_02392.lean` | Root umbrella importing all modules of `Papers.arxiv_2508_02392` |
| `Papers/arxiv_2508_02392/Complex.lean` | Combinatorial complex `steffenComplex`, edge lengths, and sphere triangulation |
| `Papers/arxiv_2508_02392/Coordinates.lean` | Radical vertex coordinates, trilateration uniqueness, and Section 4 volume |
| `Papers/arxiv_2508_02392/IntersectionLemmas.lean` | Tetrahedral determinant $g$, Lemma 1, Lemma 2, and shared-vertex criterion |
| `Papers/arxiv_2508_02392/AlgorithmAndMain.lean` | Section 3 edge-triangle algorithm and Section 4 Main Theorem `steffenPolyhedron_isEmbedded` |
| `Papers/arxiv_2508_02392/Flex.lean` | Continuous flex $\{S_t\}$, non-congruence, flexibility of $S_0$, and Section 6 constant volume |
| `Papers/arxiv_2508_02392/FlexEmbeddedness.lean` | Section 5 continuity embeddedness, $t = \pm\arcsin(9/40)$ embeddedness, and $t = \arcsin(19/80)$ self-intersections |
| `Papers/arxiv_2508_02392/Errata.lean` | Formal counterexamples and adjusted formulations for `arXiv:2508.02392v1` |
| `## Formalization Notes` | Mathematical notes on discrepancies in `arXiv:2508.02392v1` |
