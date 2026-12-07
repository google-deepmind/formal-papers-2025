# Regularity Analysis and Verification of Coons Volume Mappings (`arXiv:2512.21656v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to `manuscript_elsevier.tex` (`arXiv:2512.21656v1`). Each discrepancy is accompanied by a compiling Lean 4 counterexample and the repaired formalization in `Papers/arxiv_2512_21656/`.

### 1. Transposed Indices for Boundary Faces $\bm{\mathcal{S}}_5$ and $\bm{\mathcal{S}}_6$ in Eq. (1) and Eq. (9)

- **Location**: Section 2.1, Eq. (1) and Eq. (9).
- **Note**: Eq. (1) writes the edge-compatibility conditions $\bm{\mathcal{S}}_1(0,v) = \bm{\mathcal{S}}_5(v,0)$, $\bm{\mathcal{S}}_1(1,v) = \bm{\mathcal{S}}_6(v,1)$, etc., placing $\bm{\mathcal{S}}_5$ at $u = 0$ and $\bm{\mathcal{S}}_6$ at $u = 1$, reversing the convention used throughout the rest of the paper: Eq. (4) ($\bm{\mathcal{S}}_5(v,w) = \bm{\mathcal{T}}(1,v,w)$ and $\bm{\mathcal{S}}_6(v,w) = \bm{\mathcal{T}}(0,v,w)$), Eq. (8) ($\bm{\lambda}_1$), Eqs. (21)–(22) ($\bm{\mathcal{A}}, \bm{\mathcal{B}}$ and $\Delta_\delta, \Delta\beta$), Eq. (30) (bilinear boundary patches), and Figure 2 all place $\bm{\mathcal{S}}_5$ on $u = 1$ and $\bm{\mathcal{S}}_6$ on $u = 0$. Similarly, Eq. (9) writes $F_0(u)\partial_v \bm{\mathcal{S}}_5(v,w) + F_1(u)\partial_v \bm{\mathcal{S}}_6(v,w)$ in $\bm{\phi}_2$ and $F_0(u)\partial_w \bm{\mathcal{S}}_5(v,w) + F_1(u)\partial_w \bm{\mathcal{S}}_6(v,w)$ in $\bm{\phi}_3$, where differentiation of Eq. (2) under Eq. (4) requires $F_0(u)\partial_v \bm{\mathcal{S}}_6(v,w) + F_1(u)\partial_v \bm{\mathcal{S}}_5(v,w)$ and $F_0(u)\partial_w \bm{\mathcal{S}}_6(v,w) + F_1(u)\partial_w \bm{\mathcal{S}}_5(v,w)$.
- **Formalization**:
  - Counterexamples: `Papers.arxiv_2512_21656.boundary_compatibility_index_mismatch_witness` (`Defs.lean`) and `Papers.arxiv_2512_21656.phi2_phi3_eq9_erratum_witness` (`Derivatives.lean`).
  - Repair: `BoundarySurfaces` (`Defs.lean`) assigns $\bm{\mathcal{S}}_5$ to $u = 1$ and $\bm{\mathcal{S}}_6$ to $u = 0$, and `phi2`, `phi3` (`Defs.lean`) pair $F_0(u)$ with $\partial_v \bm{\mathcal{S}}_6, \partial_w \bm{\mathcal{S}}_6$ and $F_1(u)$ with $\partial_v \bm{\mathcal{S}}_5, \partial_w \bm{\mathcal{S}}_5$, matching `hasDerivAt_coonsMap_{u,v,w}` (`Derivatives.lean`).

### 2. Swapped Linear Blending Functions in Eq. (5)

- **Location**: Section 2.1, Eq. (5) (unlabelled display equation after Eq. (4)).
- **Note**: Eq. (5) prints $F_0(t) = t$ and $F_1(t) = 1 - t$, reversing the boundary conditions $F_0(0) = 1$, $F_0(1) = 0$, $F_1(0) = 0$, $F_1(1) = 1$ in Eq. (3) and mapping $u = 0$ to $\bm{\mathcal{S}}_5$ instead of $\bm{\mathcal{S}}_6$.
- **Formalization**:
  - Counterexample: `Papers.arxiv_2512_21656.linear_blending_typo_counterexample` (`Defs.lean`).
  - Repair: `Papers.arxiv_2512_21656.linearBlending` (`Defs.lean`) sets $F_0(t) = 1 - t$ and $F_1(t) = t$.

### 3. Stray `= 0` in Eq. (15) and Omitted Orientation/Parallelepiped Hypotheses in Corollary 3

- **Location**: Section 2.2, Eq. (15) and Corollary 3.
- **Note**: Eq. (15) prints $F^3 + 3MF^2 + 3FM^2 = 0 < \tau$ instead of $F^3 + 3MF^2 + 3FM^2 < \tau$ (matching the paper's proof). More substantively, Corollary 3 states that whenever the blending functions are linear, all six boundary surfaces are bilinearly parameterized Coons patches, one boundary face is a parallelogram, and the two boundary edges incident to any adjacent vertex are parallel and equal in length, the Coons volume mapping is regular everywhere on $[0, 1]^3$. Without requiring the eight corner vertices to form a positively oriented non-degenerate parallelepiped, the Jacobian determinant can vanish (degenerate), be identically negative (reversed orientation), or change sign across $[0, 1]^3$ for a general bilinear hexahedron.
- **Formalization**:
  - Counterexample: `Papers.arxiv_2512_21656.corollary2_literal_counterexample` (`GeneralRegularity.lean`).
  - Repair: `Papers.arxiv_2512_21656.jacobianDet_pos_of_parallelepiped` (`GeneralRegularity.lean`) assumes $\det[\bm{e}_1, \bm{e}_2, \bm{e}_3] > 0$ for the three edge vectors spanning the parallelepiped and proves $\det J \equiv \det[\bm{e}_1, \bm{e}_2, \bm{e}_3] > 0$ on $[0, 1]^3$.

### 4. Two Omitted Control-Point Terms in Eq. (43)

- **Location**: Section 2.3, Eq. (43).
- **Note**: In the discrete Coons control-point formula for $\bm{P}_{ijk}$, the printed expression omits $+\bm{P}_{i00}$ inside the $\alpha_j[\cdots]$ bracket and $-\bm{P}_{i0n}$ inside the $\alpha_k(\cdots)$ bracket. As a result, the trivariate Bézier volume fails to match the Coons volume on the boundary faces $v = 1$ and $w = 1$.
- **Formalization**:
  - Counterexample: `Papers.arxiv_2512_21656.printed_eq30_missing_terms_counterexample` (`BezierVolume.lean`).
  - Repair: `Papers.arxiv_2512_21656.coonsBezierControl` and `Papers.arxiv_2512_21656.coonsMap_bezier_eq_evalBezierVol` (`BezierVolume.lean`).

### 5. Denominator Index Typo in Eq. (44) (Theorem 4)

- **Location**: Section 2.3, Theorem 4, Eq. (44).
- **Note**: Eq. (44) prints the denominator $\binom{3n-1}{i_1+j_1+k_1}\binom{3n-1}{i_2+j_2+k_2}\binom{3n-1}{i_3+j_3+k_3}$ (summing indices across the three coordinate directions) instead of $\binom{3n-1}{p}\binom{3n-1}{q}\binom{3n-1}{r}$ (where $p = i_1+i_2+i_3$, $q = j_1+j_2+j_3$, $r = k_1+k_2+k_3$, as required by the Bernstein product identity in Eq. (49)). For the unit cube ($n = 1$), the printed formula gives $13/4$ at $(p, q, r) = (1, 1, 1)$ rather than the true Jacobian determinant $1$.
- **Formalization**:
  - Counterexample: `Papers.arxiv_2512_21656.eq31_denominator_typo_counterexample` (`BezierRegularity.lean`).
  - Repair: `Papers.arxiv_2512_21656.jacobianBezierCoeff` and `Papers.arxiv_2512_21656.jacobianDet_evalBezierVol_eq_evalVol` (`BezierRegularity.lean`).

## Source & Attribution

- **Title**: *Regularity analysis and verification of Coons volume mappings*
- **Author(s)**: Yingying Yu, Yashu Liu, Jiaxuan Li, Xin Li, Ye Ji, Chungang Zhu
- **Copyright**: Copyright © 2025 Yingying Yu, Yashu Liu, Jiaxuan Li, Xin Li, Ye Ji, Chungang Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.21656 (`arXiv:2512.21656v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This formalization covers all mathematical definitions, constructions, lemmas, theorems, and corollaries in `arXiv:2512.21656v1` (`manuscript_elsevier.tex`), proved in `namespace Papers.arxiv_2512_21656` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2.1 (Coons volume construction & partial derivatives)**: Trilinearly blended Coons volume mapping (`coonsMap`), blending function pairs (`linearBlending`, `cubicBezierBlending`), compatibility conditions across the twelve boundary edges, exact boundary face interpolation (`coonsMap_boundary_{w0,w1,v0,v1,u1,u0}`), auxiliary difference and linear-interpolation fields (`lambda1`, `lambda2`, `lambda3`, `phi1`, `phi2`, `phi3`), partial derivatives (`hasDerivAt_coonsMap_{u,v,w}`), and the Jacobian determinant (`jacobianDet`).
- **Section 2.2 (General regularity conditions)**: Maximum-norm bounds `ρ, h¹, h², h³, F, M`, **Theorem 1** (`jacobianDet_pos_of_norm_bound`, `jacobianDet_pos_of_sup_bounds`), **Corollary 2** for opposite-face translations (`jacobianDet_pos_of_face_shifts`, together with a curved-face witness `curved_translation_coons_witness`), and **Corollary 3 (repaired)** for positively oriented parallelepiped Coons volumes (`jacobianDet_pos_of_parallelepiped`).
- **Section 2.3 (Bézier-form Coons volumes & subdivision)**: Trivariate Bézier volume evaluation (`evalBezierVol`), discrete Coons control-point assembly (`coonsBezierControl`), equivalence between Bézier-form Coons volumes and trivariate Bézier volumes (`coonsMap_bezier_eq_evalBezierVol`), directional-difference partial derivatives (`hasDerivAt_evalBezierVol_{u,v,w}`), exact Bernstein–Bézier coefficients of the Jacobian determinant (`jacobianBezierCoeff`, `jacobianDet_evalBezierVol_eq_evalVol`), **Theorem 4** (`jacobianDet_evalBezierVol_pos_of_coeff_pos`, `coonsMap_bezier_jacobianDet_pos_of_coeff_pos`), and **Theorem 5** (`exists_subdivJacobianCoeff_pos_of_regular`, `exists_coonsMap_bezier_subdivJacobianCoeff_pos_of_regular`) via uniform subdivision and trivariate blossoming.
- **Section 3.3 (Generalization to B-spline volumes)**: Exact element-wise Bézier extraction for equal-degree (`bsplineVol`, `extractedBezierControl`, `bsplineVol_eq_evalBezierVol_on_meshElement`) and general mixed-degree arbitrary-knot-multiplicity (`bsplineVolMixed`, `extractedBezierControlSpan`, `bsplineVolMixed_eq_evalBezierVolMixed_on_spanOpen`) B-spline volumes, open- and closed-element Jacobian positivity verification (`jacobianDet_bsplineVol_pos_of_extracted_coeff_pos`, `jacobianDet_bsplineVolMixed_pos_of_extracted_coeff_pos`, `jacobianDet_extractedBezierSpan_pos_on_closedElement`), arbitrary-interior-multiplicity open-knot-vector patches (`BSplinePatch`), arbitrary-topology multi-patch B-spline volumes (`MultiPatchBSplineVol`, `jacobianDet_multiPatchBSpline_pos_of_extracted_coeff_pos`), and concrete witnesses (`unitCube_bspline_regular_witness`, `multiPatch_mixedDegree_repeatedKnot_witness`). Sections 3.1–3.2 consist of empirical timing benchmarks and floating-point plots rather than mathematical theorems.

## Module Map

### Paper Modules (`Papers/arxiv_2512_21656/`)

- [`Defs.lean`](Papers/arxiv_2512_21656/Defs.lean): Coons volume mapping `coonsMap`, blending pairs, boundary compatibility, boundary interpolation theorems, and `λᵢ, φᵢ`.
- [`Derivatives.lean`](Papers/arxiv_2512_21656/Derivatives.lean): Partial derivatives `hasDerivAt_coonsMap_{u,v,w}` and `jacobianDet`.
- [`GeneralRegularity.lean`](Papers/arxiv_2512_21656/GeneralRegularity.lean): Theorem 1, Corollary 2, Corollary 3 (repaired), curved-face witness, and Corollary 3 counterexample.
- [`BezierVolume.lean`](Papers/arxiv_2512_21656/BezierVolume.lean): Bézier volume evaluation (`evalBezierVol`, `evalBezierVolMixed`), `coonsBezierControl` (repaired Eq. (43)), equivalence with `coonsMap`, and partial derivatives.
- [`BezierRegularity.lean`](Papers/arxiv_2512_21656/BezierRegularity.lean): Exact Jacobian Bézier coefficients (repaired Eq. (44), equal- and mixed-degree), Theorem 4, Theorem 5, and unit-cube joint witness.
- [`BSplineExtraction.lean`](Papers/arxiv_2512_21656/BSplineExtraction.lean): Exact Bézier extraction for equal- and mixed-degree B-spline volumes over arbitrary monotone knot sequences and open/closed-element regularity verification.
- [`BSplineMultiPatch.lean`](Papers/arxiv_2512_21656/BSplineMultiPatch.lean): Arbitrary-multiplicity `BSplinePatch`, arbitrary-topology `MultiPatchBSplineVol`, global multi-patch regularity verification, and `multiPatch_mixedDegree_repeatedKnot_witness`.
- `## Formalization Notes`: Mathematical discrepancies identified in `arXiv:2512.21656v1`, formal counterexamples, and amended statements.

### Supporting `PaperLib` Modules

- [`PaperLib/NumericalAnalysis/Approximation/BezierBlossom/Univariate.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/Approximation/BezierBlossom/Univariate.lean): Univariate Bernstein–Bézier evaluation, derivatives, blossoms, and subdivision.
- [`PaperLib/NumericalAnalysis/Approximation/BezierBlossom/Trivariate.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/Approximation/BezierBlossom/Trivariate.lean): Trivariate tensor-product Bernstein–Bézier evaluation, blossoms, subdivision, and polynomial identity.
- [`PaperLib/NumericalAnalysis/Approximation/BezierBlossom/SubdivisionConvergence.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/Approximation/BezierBlossom/SubdivisionConvergence.lean): Quadratic $O(h^2)$ Greville-point convergence of trivariate Bézier subdivision and strict-positivity threshold theorem.
- [`PaperLib/NumericalAnalysis/Approximation/CoonsPatch.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/Approximation/CoonsPatch.lean): Bilinear Coons patch interpolation (`CoonsPatch.bilinear`).
- [`PaperLib/NumericalAnalysis/Approximation/BSplineRefinement/BezierProj.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/Approximation/BSplineRefinement/BezierProj.lean): Tensor-product B-spline basis functions, open knot vectors, and inverse Bézier extraction matrices.
