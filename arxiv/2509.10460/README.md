# `arxiv-2509.10460` — Cycling along Euler road

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, under standard Lean axioms) formalization of:

> Dylan Wyrzykowski, *Cycling along Euler road*, *Journal of Geometry* (2025), DOI: https://doi.org/10.1007/s00022-025-00782-5 (`arXiv:2509.10460v2`).

## Source & Attribution

- **Title**: *Cycling along Euler road*
- **Author(s)**: Dylan Wyrzykowski
- **Copyright**: Copyright © 2025 Dylan Wyrzykowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.10460 (`arXiv:2509.10460v2`); DOI: https://doi.org/10.1007/s00022-025-00782-5; arXiv math.MG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

All declarations reside in namespace `Papers.arxiv_2509_10460` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using canonical Mathlib and PaperLib Euclidean and affine carriers (`EuclideanSpace ℝ (Fin d)`, `Metric.sphere 0 1`, `AffineMap.homothety`, `line[ℝ, p, q]`, `Finset.univ.centroid ℝ`, `Affine.Simplex.circumcenter`, `Affine.Simplex.mongePoint`, `Affine.Simplex.ninePointCircle`, `Affine.Triangle.orthocenter`, `EuclideanGeometry.innerFactorA/B/C`, `EuclideanGeometry.HasHomogeneousBarycentric`).

The formalization covers all definitions, lemmas, propositions, theorems, and corollaries in `CyclingAlongEulerRoad_ArXiv.tex` (`arXiv:2509.10460v2`, Sections 1–3):

1. **$P_\lambda$ points and the inductive Euler line (Sections 1–2)**: Defines $p_\lambda = \lambda \sum_{j=1}^n a_j$ for vertices on the unit hypersphere $\mathbb{S}^{d-1}(O, 1) \subset \mathbb{R}^d$, identifies classical triangle and $d$-simplex centers ($P_0 = O$, $P_{1/n} = G$, Monge point $P_{1/(d-1)}$, triangle orthocenter $P_1 = H$, and nine-point circle/center $P_{1/2} = E$ via Mathlib's `Affine.Simplex.ninePointCircle`), defines the Euler line $\ell = \{P_\lambda : \lambda \in \mathbb{R}\}$ (including the single-point sprouting case $n = 1$), and proves all four assertions of Theorem 2.2, with the sharp hypothesis $\lambda \neq -1$ on parts 3 and 4 (see `## Formalization Notes`, Note 1) and the sharp Monge-point parameter $\lambda = 1/(d - 1)$ for $d$-simplices (see `## Formalization Notes`, Note 2).
2. **Cyclic quadrilateral specializations and lower-dimensional shadows (Sections 1–2)**: Derives the nine-point circle and Poncelet/Euler point corollary ($(\lambda, n, d) = (1/2, 4, 2)$, showing the genuine nine-point circles `(subTriangle hA hS i).ninePointCircle` all pass through $E = P_{1/2}^4$), the centroid corollary ($(\lambda, n, d) = (1/3, 4, 2)$), and the orthocenter corollary ($(\lambda, n, d) = (1, 4, 2)$, including Eq. (1.2)), and proves equivariance of $P_\lambda$ points, homothety centers, and Euler lines under isometric equatorial embeddings $\mathbb{R}^{d_1} \hookrightarrow \mathbb{R}^{d_2}$ ($d_1 \le d_2$).
3. **Shinagawa coefficients and triangle centers (Section 3)**: Formalizes Conway's triangle symbols $S_A, S_B, S_C, S^2, S$ via `PaperLib.Geometry.Euclidean.Barycentric`, general cyclic Shinagawa coefficients $(\psi, \delta)$ and constant coefficients $(u, v)$ via `EuclideanGeometry.HasHomogeneousBarycentric`, Lemma 3.2 (proved first for arbitrary non-degenerate triangles and specialized to $\mathbb{S}^1(O, 1)$), Proposition 3.3 (including the conversion formula in Eq. (3.3), derived from Lemma 3.2, with $\tau(u, v) = \frac{u+v}{3u+v}$, projective invariance, and $\tau(u, v) = \infty$ iff $3u + v = 0$), and the seven notable Encyclopedia of Triangle Centers points ($X_2, X_3, X_4, X_5, X_{20}, X_{30}, X_{140}$) using their genuine geometric definitions on arbitrary triangles.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2509_10460/PLambdaPoints.lean` | `IsInscribedUnitSphere`, `pLambdaPoint`, classical triangle and $d$-simplex center identifications (`simplex_circumcenter_eq_zero`, `pLambdaPoint_inv_nat_eq_centroid`, `simplex_mongePoint_eq_pLambdaPoint`, `simplex_ninePointCircle_eq_sphere`, `pLambdaPoint_one_eq_triangle_orthocenter`, `pLambdaPoint_half_eq_triangle_ninePointCenter`), `eulerLine`, `affineIndependent_of_isInscribedUnitSphere`, `subPolygonPLambdaPoint`, `homothetyCenter`, and Theorem 2.2. |
| `Papers/arxiv_2509_10460/CyclicQuadrilateralAndShadows.lean` | Cyclic quadrilateral corollaries ($(\lambda, n, d) = (1/2, 4, 2)$, $(1/3, 4, 2)$, and $(1, 4, 2)$ via Mathlib's `Affine.Simplex.ninePointCircle`), isometric equatorial embeddings `equatorialEmbed`, the $\lambda = -1$ counterexample `cexVertices`, the orthocentric tetrahedron counterexample `orthocentricTetrahedron` (Section 2, Footnote 2), and the non-degenerate pentagon witness `sampleInscribedPentagon`. |
| `Papers/arxiv_2509_10460/ShinagawaCoefficients.lean` | Conway symbols (`conwaySA`, `conwaySB`, `conwaySC`, `conwaySSq`, `conwayDoubleArea` via `EuclideanGeometry.innerFactorA/B/C`), `shinagawaCoord`, `HasShinagawaCoeffs`, `HasConstantShinagawaCoeffs` (via `EuclideanGeometry.HasHomogeneousBarycentric`), Lemma 3.2 (`shinagawa_vector_GX_general`, `shinagawa_vector_GX`), Proposition 3.3 and Eq. (3.3) (`shinagawaLambda`, `shinagawaTau`, `shinagawa_eq_pLambdaPoint`, converse `hasConstantShinagawaCoeffs_pLambdaPoint`), genuine geometric ETC centers $X_2, X_3, X_4, X_5, X_{20}, X_{30}, X_{140}$, and `sampleInscribedTriangle`. |

## Source Correspondence Table

| Source item (`CyclingAlongEulerRoad_ArXiv.tex`, `arXiv:2509.10460v2`) | Lean declaration(s) (`Papers.arxiv_2509_10460.*`) | Notes |
|:--- |:--- |:--- |
| Section 1, Eq. (1.1) | `pLambdaPoint_one_eq_triangle_orthocenter` | Orthocenter $H = \sum_{i=1}^3 a_i = P_1$ for cyclic triangles. |
| Section 1, Eq. (1.2) | `cyclicQuad_orthocenters_on_unit_circle` | Sub-triangle orthocenters of a cyclic quadrilateral lie on the unit circle centered at $P_1^4$. |
| Section 2, Definition 2.1 ($P_\lambda$ points, Eq. (2.1)) | `IsInscribedUnitSphere`, `pLambdaPoint` | Position vector $p_\lambda = \lambda \sum_{j=1}^n a_j$. |
| Section 2, classical centers, Footnote 2 & Euler line | `simplex_circumcenter_eq_zero`, `pLambdaPoint_inv_nat_eq_centroid`, `centroid_mem_eulerLine`, `simplex_mongePoint_eq_pLambdaPoint`, `simplex_ninePointCircle_eq_sphere`, `pLambdaPoint_one_eq_triangle_orthocenter`, `pLambdaPoint_half_eq_triangle_ninePointCenter`, `eulerLine`, `eulerLine_eq_lineSpan` | $P_0 = O$, $P_{1/n} = G$, Monge point $P_{1/(d-1)}$ (see `## Formalization Notes`, Note 2), $P_1 = H$ ($d = 2$), $P_{1/2} = E$ ($d = 2$), and $\ell = \{P_\lambda : \lambda \in \mathbb{R}\}$. |
| Section 2, Theorem 2.2 (Eqs. (2.2)–(2.4)) | `subPolygonPLambdaPoint_mem_sphere`, `pLambdaPoint_mem_subPolygon_sphere`, `homothety_maps_vertices_to_subPolygonPLambda`, `homothetyCenter_unique`, `lines_concur_on_eulerLine`, `theorem_2_2_inductive_euler_line` | Parts 1–2 hold for all $\lambda \in \mathbb{R}$; parts 3–4 hold for $\lambda \neq -1$ (see `## Formalization Notes`, Note 1). |
| Section 2, Remark 2.3 | `pLambdaPoint_single`, `eulerLine_single_eq` | Single-point sprouting Euler line $\{\lambda a : \lambda \in \mathbb{R}\}$ for $n = 1$. |
| Section 2, cyclic quadrilateral corollaries & Footnote 4 | `cyclicQuad_ninePointCenters_on_circle`, `cyclicQuad_centroids_on_circle`, `cyclicQuad_orthocenters_on_unit_circle` | Specializations $(\lambda, n, d) = (1/2, 4, 2)$ (genuine sub-triangle nine-point circles pass through $E = P_{1/2}^4$), $(1/3, 4, 2)$ (centroids), and $(1, 4, 2)$ (orthocenters). |
| Section 2, lower-dimensional shadows | `equatorialEmbed`, `isInscribedUnitSphere_equatorialEmbed`, `pLambdaPoint_equatorialEmbed`, `subPolygonPLambdaPoint_equatorialEmbed`, `homothetyCenter_equatorialEmbed`, `eulerLine_equatorialEmbed` | Equatorial embedding $\mathbb{R}^{d_1} \hookrightarrow \mathbb{R}^{d_2}$ ($d_1 \le d_2$). |
| Section 3, Definition 3.1 (Shinagawa Coefficients, Eq. (3.1)) | `sideLengthA`, `sideLengthB`, `sideLengthC`, `conwaySA`, `conwaySB`, `conwaySC`, `conwaySSq`, `conwayDoubleArea`, `shinagawaCoord`, `HasShinagawaCoeffs`, `HasConstantShinagawaCoeffs` | Conway symbols and general/constant cyclic Shinagawa barycentric coordinates. |
| Section 3, notable ETC centers | `etcX2_centroid_shinagawa`, `etcX3_circumcenter_shinagawa`, `etcX4_orthocenter_shinagawa`, `etcX5_ninePointCenter_shinagawa`, `etcX20_deLongchamps_shinagawa`, `etcX30_eulerInfinity_shinagawa`, `etcX140_midpointX3X5_shinagawa` | Constant Shinagawa coefficients and $\tau(u, v)$ values for $X_2, X_3, X_4, X_5, X_{20}, X_{30}, X_{140}$ on arbitrary triangles and unit-circle specializations. |
| Section 3, Lemma 3.2 (Eq. (3.2)) | `shinagawa_vector_GX_general`, `shinagawa_vector_GX` | Vector identity $\overrightarrow{GX} = \frac{2v}{3u + v} \overrightarrow{OG}$ proved conceptually for arbitrary triangles and specialized to $O = (0, 0)$. |
| Section 3, Proposition 3.3 (Conversion of Shinagawa coefficients; Eq. (3.3) and Eqs. (3.4)–(3.6)) | `shinagawaLambda`, `shinagawaTau`, `shinagawaTau_smul`, `shinagawaTau_eq_top_iff`, `shinagawa_eq_pLambdaPoint`, `hasConstantShinagawaCoeffs_pLambdaPoint` | Conversion formula Eq. (3.3), $\tau(u, v) = \frac{u + v}{3u + v}$, derived from Lemma 3.2, with $\tau(u, v) = \infty$ at $3u + v = 0$ and converse for all $P_\lambda$ points. |

## Formalization Notes

This section records mathematical discrepancies between the compiled LaTeX source (`CyclingAlongEulerRoad_ArXiv.tex`, `arXiv:2509.10460v2`) and the formalized statements, together with compiling Lean counterexamples on genuine carriers and sharp amended theorems.

### Note 1: Exclusion of $\lambda = -1$ in Theorem 2.2, Parts 3 and 4

1. **Source location (`CyclingAlongEulerRoad_ArXiv.tex`, Section 2, Theorem 2.2 and Eq. (2.3), `arXiv:2509.10460v2`)**:
   - Theorem 2.2:
     > Let $A_1, A_2, \ldots, A_n \in \mathbb{S}^{d-1}(O,1)$, with $n > 2, d > 1$. For each $i \in \{1,2,\ldots,n\}$, let $P_{\lambda, i}^{n-1}$ denote the $P_{\lambda}$ point of the sub-polygon $A_1A_2\ldots A_n \setminus A_i$, and let $P_{\lambda}^n$ be the $P_{\lambda}$ point of $A_1A_2\ldots A_n$. Then, the following holds:
     > 1. the multidimensional polygon $P_{\lambda,1}^{n-1}P_{\lambda,2}^{n-1}\ldots P_{\lambda,n}^{n-1}$ is inscribed in the hypersphere $\mathbb{S}^{d-1}(P_{\lambda}^n, |\lambda|)$,
     > 2. each hypersphere $\mathbb{S}^{d-1}(P_{\lambda, i}^{n-1},|\lambda|)$ passes through $P_{\lambda}^{n}$,
     > 3. there exists a homothety $\Phi_{\mathbf{T}}^{-\lambda}$ that maps the multidimensional polygon $A_1A_2\ldots A_n$ to the multidimensional polygon $P_{\lambda,1}^{n-1}P_{\lambda,2}^{n-1}\ldots P_{\lambda,n}^{n-1}$,
     > 4. the lines $A_iP_{\lambda,i}^{n-1}$ concur at a point on the Euler line of $A_1A_2\ldots A_n$.
   - Eq. (2.3):
     > $\Phi_{\mathbf{T}}^{-\lambda}: x \mapsto -\lambda(x - \mathbf{t}) + \mathbf{t}, \quad \text{where} \quad \mathbf{t} = \frac{\lambda}{\lambda + 1} \sum_{j=1}^{n} a_j.$

2. **Mathematical explanation of the discrepancy**:
   - In Definition 2.1, $\lambda$ ranges over all of $\mathbb{R}$ (indeed, $\lambda = -1$ corresponds to the de Longchamps point $X_{20}$ discussed in Section 3).
   - Parts 1 and 2 of Theorem 2.2 hold for every $\lambda \in \mathbb{R}$, including $\lambda = -1$.
   - However, parts 3 and 4 fail at $\lambda = -1$ whenever $\sum_{j=1}^n a_j \neq 0$:
     - In Eq. (2.3), the denominator $\lambda + 1$ of $\mathbf{t} = \frac{\lambda}{\lambda + 1} \sum_{j=1}^n a_j$ vanishes at $\lambda = -1$.
     - Geometrically, any homothety $\Phi_{\mathbf{T}}^{-\lambda} = \Phi_{\mathbf{T}}^1$ of ratio $-\lambda = 1$ is the identity map $x \mapsto x$, whereas $p_{-1, i}^{n-1} = -\sum_{j \neq i} a_j = a_i - \sum_{j=1}^n a_j \neq a_i$ whenever $\sum_{j=1}^n a_j \neq 0$. Thus no homothety of ratio $-\lambda$ maps $A_i$ to $P_{-1, i}^{n-1}$.
     - Similarly, each displacement $p_{-1, i}^{n-1} - a_i = -\sum_{j=1}^n a_j$ is the same nonzero translation vector, so the lines $A_i P_{-1, i}^{n-1}$ are parallel rather than concurrent. For example, for $d = 2$, $n = 3$, and $A_0 = (1, 0)$, $A_1 = (0, 1)$, $A_2 = (-1, 0) \in \mathbb{S}^1(O, 1)$, we have $P_{-1, 0}^2 = (1, -1)$ and $P_{-1, 2}^2 = (-1, -1)$; the lines $A_0 P_{-1, 0}^2$ ($x = 1$) and $A_2 P_{-1, 2}^2$ ($x = -1$) are disjoint parallel lines.

3. **Compiling Lean counterexamples (`Papers/arxiv_2509_10460/CyclicQuadrilateralAndShadows.lean`)**:
   - `Papers.arxiv_2509_10460.cexVertices_inscribed` and `Papers.arxiv_2509_10460.cexVertices_injective`: verify that `cexVertices : Fin 3 → EuclideanSpace ℝ (Fin 2)` ($n = 3 > 2, d = 2 > 1$) lies on `Metric.sphere 0 1` with pairwise distinct vertices.
   - `Papers.arxiv_2509_10460.cexVertices_no_homothety_neg_one`: proves `∀ T : EuclideanSpace ℝ (Fin 2), AffineMap.homothety T (-(-1 : ℝ)) (cexVertices 0) ≠ subPolygonPLambdaPoint cexVertices (-1) 0`.
   - `Papers.arxiv_2509_10460.cexVertices_lines_disjoint_neg_one`: proves `Disjoint (line[ℝ, cexVertices 0, subPolygonPLambdaPoint cexVertices (-1) 0] : Set _) (line[ℝ, cexVertices 2, subPolygonPLambdaPoint cexVertices (-1) 2] : Set _)`.
   - `Papers.arxiv_2509_10460.cexVertices_not_theorem_2_2_parts_3_4`: directly negates the unguarded existential assertions of parts 3 and 4 at $\lambda = -1$.

4. **Sharp amended statements (`Papers/arxiv_2509_10460/PLambdaPoints.lean`)**:
   - `Papers.arxiv_2509_10460.subPolygonPLambdaPoint_mem_sphere` and `Papers.arxiv_2509_10460.pLambdaPoint_mem_subPolygon_sphere`: prove parts 1 and 2 unconditionally for all $\lambda \in \mathbb{R}$.
   - `Papers.arxiv_2509_10460.homothety_maps_vertices_to_subPolygonPLambda`, `Papers.arxiv_2509_10460.lines_concur_on_eulerLine`, and `Papers.arxiv_2509_10460.theorem_2_2_inductive_euler_line`: prove parts 3, 4, and the bundled theorem under the sharp hypothesis `lam ≠ -1`.

### Note 2: Monge Point / Orthocenter Parameter of an Orthocentric $d$-Simplex ($d \ge 3$)

1. **Source location (`CyclingAlongEulerRoad_ArXiv.tex`, Section 2, paragraph after Definition 2.1 and Footnote 2, `arXiv:2509.10460v2`)**:
   - Section 2, Footnote 2:
     > $P_{1}=H$ is the quasi-orthocenter or orthocenter [Footnote 2: If $\sigma$ is not orthocentric, one can define the notion of a "Monge Point" (see [Buba]) in the simplex. This point coincides with $P_1$ when $\sigma$ is orthocentric; the extension of this notion beyond the simplex has not been studied, hence we call $P_1$ the quasi-orthocenter.] if $\sigma$ is orthocentric

2. **Mathematical explanation of the discrepancy**:
   - For a non-degenerate $d$-simplex $\sigma$ ($d + 1$ vertices) inscribed in the unit hypersphere $\mathbb{S}^{d-1}(O, 1) \subset \mathbb{R}^d$ ($d \ge 2$), the circumcenter is $O = 0$ and the Monge point $M$ satisfies $(d - 1)(M - O) = \sum_{j=1}^{d+1} (a_j - O)$, so
     $$M = \frac{1}{d - 1} \sum_{j=1}^{d+1} a_j = P_{\frac{1}{d - 1}}.$$
   - When $\sigma$ is orthocentric, its altitudes concur at its Monge point $M = P_{1/(d - 1)}$. For $d = 2$ (a planar triangle), $1/(d - 1) = 1$, so $M = H = P_1$. For $d \ge 3$ (e.g. a tetrahedron in $\mathbb{R}^3$, where $M = P_{1/2}$), $M$ does **not** coincide with $P_1$ whenever $\sum_{j=1}^{d+1} a_j \neq 0$.
   - For example, the regular-base right pyramid $A_0 = (0, 0, 1)$, $A_1 = (1, 0, 0)$, $A_2 = (-1/2, \sqrt{3}/2, 0)$, $A_3 = (-1/2, -\sqrt{3}/2, 0)$ is an orthocentric 3-simplex inscribed in $\mathbb{S}^2(O, 1)$ whose four altitudes concur at $M = (0, 0, 1/2) = P_{1/2}$, whereas $P_1 = (0, 0, 1) = A_0 \neq M$.

3. **Compiling Lean counterexample and sharp general formula**:
   - `Papers.arxiv_2509_10460.simplex_mongePoint_eq_pLambdaPoint` (`Papers/arxiv_2509_10460/PLambdaPoints.lean`): proves `s.mongePoint = pLambdaPoint s.points (1 / (d + 1 : ℝ))` for every $(d + 2)$-simplex inscribed in $\mathbb{S}^{d+1}(O, 1)$.
   - `Papers.arxiv_2509_10460.orthocentricTetrahedron_inscribed`, `orthocentricTetrahedron_mongePoint_mem_altitude`, and `orthocentricTetrahedron_mongePoint_eq_half_ne_one` (`Papers/arxiv_2509_10460/CyclicQuadrilateralAndShadows.lean`): verify that `orthocentricTetrahedron` is an orthocentric 3-simplex inscribed in $\mathbb{S}^2(O, 1)$ whose Monge point / orthocenter equals $P_{1/2} \neq P_1$.
