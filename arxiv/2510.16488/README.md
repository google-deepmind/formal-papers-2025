# Parallelepipeds of Maximal Facet Area and Total Edge Length in Ellipsoids, Through Prescribed Boundary Points

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tomasz Kania, *"Parallelepipeds of maximal facet area and total edge length in ellipsoids, through prescribed boundary points"* (`arXiv:2510.16488v4`).

## Source & Attribution

- **Title**: *Parallelepipeds of maximal facet area and total edge length in ellipsoids, through prescribed boundary points*
- **Author(s)**: Tomasz Kania
- **Copyright**: Copyright © 2026 Tomasz Kania (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.16488 (`arXiv:2510.16488v4`, submitted `2026-09-25`, updated `2026-09-28`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Overview and Scope

Let $A \in \mathbb{R}^{n \times n}$ be symmetric positive definite and let
$$\mathcal{E}_A = \{x \in \mathbb{R}^n : x^\top A^{-1} x \le 1\}, \qquad \partial\mathcal{E}_A = \{x \in \mathbb{R}^n : x^\top A^{-1} x = 1\} = A^{1/2}(S^{n-1})$$
be the associated centred ellipsoid and its boundary. For a centred parallelepiped $P = \{\frac{1}{2}\sum_{i=1}^n t_i v_i : |t_i| \le 1\}$ inscribed in $\mathcal{E}_A$ (meaning all $2^n$ vertices $\frac{1}{2}\sum_{i=1}^n \varepsilon_i v_i$, $\varepsilon \in \{\pm 1\}^n$, lie on $\partial\mathcal{E}_A$), the paper studies the global and prescribed-vertex maxima of:

1. **Total edge length** ($1$-dimensional Hausdorff measure of the $1$-skeleton):
   $$L(P) = 2^{n-1} \sum_{i=1}^n \|v_i\| \le L_{\max}(\mathcal{E}_A) := 2^n \sqrt{\operatorname{tr}(A)}.$$
   Using the trace-zero Schur–Horn theorem applied to $A - \operatorname{tr}(A)\, y_0 y_0^\top$ ($y_0 = A^{-1/2} x_0$), an inscribed parallelepiped through $x_0$ attaining $L_{\max}(\mathcal{E}_A)$ exists for every $x_0 \in \partial\mathcal{E}_A$ and every $n \ge 2$ (and in fact $n \ge 1$).
2. **Total facet area** ($(n-1)$-dimensional Hausdorff measure of $\partial P$):
   $$S(P) = 2 \sum_{i=1}^n \sqrt{\det G_{-i,-i}} \le S_{\max}(\mathcal{E}_A) := 2^n n^{-(n-2)/2} \sqrt{\det A}\,\sqrt{\operatorname{tr}(A^{-1})},$$
   where $G = V^\top V$ is the Gram matrix of the edge vectors. For $n \ge 3$, global maximisers require $\lambda_1 = \dots = \lambda_n = 2/\sqrt{n}$ and $\operatorname{diag}(U^\top A^{-1} U) = \frac{\operatorname{tr}(A^{-1})}{n}\mathbf{1}$, while for $n = 2$ facet area reduces to perimeter (recovering the Connes–Zagier property). For ellipsoids of revolution $A = a\,y_0 y_0^\top + b\,(\mathrm{I} - y_0 y_0^\top)$ (including balls), a single inscribed parallelepiped through $x_0$ simultaneously attains both $L_{\max}(\mathcal{E}_A)$ and $S_{\max}(\mathcal{E}_A)$. In dimension $n = 3$, at a principal-axis endpoint $x_0 = A^{1/2} y_0$ where $y_0 \in S^2$ is an eigenvector of $C = A^{-1}$, an $S$-maximiser through $x_0$ exists if and only if the two eigenvalues $\gamma_2, \gamma_3$ of $C$ on $y_0^\perp$ coincide; in particular, no such maximiser exists for a triaxial ellipsoid.

All definitions, lemmas, propositions, theorems, corollaries, and remarks of `main.tex` (`arXiv:2510.16488v4`) are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2510_16488`, stated directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin n)`, `Matrix.PosDef`, `Matrix.orthogonalGroup`, `CFC.sqrt`, `parallelepiped`, `Measure.euclideanHausdorffMeasure`, `Finset.esymmSum`, and the Schur–Horn theorem).

---

## Formalization Notes

None. Every compiled definition, lemma, proposition, theorem, corollary, and remark in `main.tex` (`arXiv:2510.16488v4`) is formalized faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In addition to covering all statements of Sections 1–6 (including the restricted Schur–Horn set $\mathcal{B}(C, y)$ and its orthogonal-stabiliser formulation in Problem 6.1), `StabiliserAndAttainment.lean` and `Refutations.lean` formalize complementary mathematical results concerning Problem 6.1: parity obstructions showing that unrestricted stabiliser equalisation (`V ∈ O(n)`, `V 1 = 1`) and general eigenvector vertex-constrained facet-area attainment fail in every odd dimension $n \ge 3$, positive attainment theorems for all Hadamard / power-of-two orders $n = 2^k$ (via Sylvester–Hadamard matrices) and whenever $A^{-1}$ acts as a scalar on $y_0^\perp$, and unconditional non-degenerate standing-hypothesis non-vacuity witnesses (`standing_hypotheses_nonvacuous_*`).

---

## Section-to-Module Map

| Source section / label | Lean module (`Papers/arxiv_2510_16488/`) | Key declarations |
| :--- | :--- | :--- |
| Section 1 & Section 2 (Ellipsoid & $A^{1/2}$ geometry) | `Ellipsoid.lean` | `ellipsoid`, `solidEllipsoid`, `posDef_cfcSqrt`, `ellipsoid_eq_image_sphere`, `frontier_solidEllipsoid`, `flipCols_mem_orthogonalGroup` |
| Section 2 (`\label{lem:parametrisation}` centring & vertices) | `Parallelepiped.lean` | `CentredParallelepiped`, `toSet_eq_vadd_parallelepiped`, `vertex`, `IsInscribed`, `HasVertex`, `eq_zero_of_vadd_inscribed`, `mapLinearEquiv` |
| Section 2 (`\label{lem:parametrisation}` spherical reduction) | `SphericalReduction.lean` | `CentredParallelepiped.ofOrthotope`, `gramMatrix`, `totalEdgeLength`, `totalFacetArea`, `isInscribed_ellipsoid_iff_exists_ofOrthotope` |
| Sections 3–4 (Geometric Hausdorff measures) | `ParallelepipedMeasure.lean` | `oneSkeleton`, `euclideanHausdorffMeasure_oneSkeleton`, `facet`, `euclideanHausdorffMeasure_frontier`, `euclideanHausdorffMeasure_sub_one_frontier` |
| Section 2 | `SchurHorn.lean` | `exists_mem_orthogonalGroup_diag_eq_convexHull_iff`, `exists_mem_orthogonalGroup_diag_eq_iff`, `exists_mem_orthogonalGroup_diag_eq_iff_of_eigenbasis`, `exists_mem_orthogonalGroup_diag_eq_const_of_isHermitian`, `exists_mem_orthogonalGroup_diag_eq_zero` |
| Section 4 (`\label{lem:lambda-phi}`, planar identity) | `SymmetricInequalities.lean` | `prod_mul_sqrt_sum_inv_sq_le_four`, `prod_mul_sqrt_sum_inv_sq_four_fin_two`, `prod_mul_sqrt_sum_inv_sq_four_eq_iff`, `det_mul_trace_inv_eq_trace_fin_two` |
| Section 3 | `TotalEdgeLength.lean` | `maxTotalEdgeLength`, `totalEdgeLength_le_maxTotalEdgeLength`, `totalEdgeLength_eq_maxTotalEdgeLength_iff`, `exists_inscribed_hasVertex_totalEdgeLength_eq_iff`, `diag_sub_trace_mul_vecMulVec_eq_zero_iff`, `exists_inscribed_hasVertex_totalEdgeLength_eq`, `exists_inscribed_hasVertex_totalEdgeLength_eq_fin_two` |
| Section 4 | `FacetAreaGlobal.lean` | `totalFacetArea_eq_sqrt_det_sum_inv`, `totalFacetArea_map_ofOrthotope`, `exists_mem_orthogonalGroup_diag_eq_const`, `totalFacetArea_le_maxTotalFacetArea`, `totalFacetArea_eq_maxTotalFacetArea_iff`, `totalFacetArea_eq_maxTotalFacetArea_iff_fin_two`, `exists_fin_two_inscribed_totalFacetArea_eq_max_toSet_ne` |
| Section 5 (`\label{def:barycentric}`, orthoptic property) | `FacetAreaVertex.lean` | `totalFacetArea_le_maxTotalFacetArea_of_hasVertex`, `exists_inscribed_hasVertex_totalFacetArea_eq_iff_barycentric`, `exists_inscribed_hasVertex_totalFacetArea_eq_fin_two`, `inner_inv_vertex_eq_zero_of_totalFacetArea_eq_max_fin_two`, `exists_mem_orthogonalGroup_barycentric`, `exists_inscribed_hasVertex_totalFacetArea_eq_of_scalar` |
| Section 6 (`\label{sec:restricted}`, `\label{prob:characterise-B}` obstructions & $n = 2^k$ / scalar-perp cases) | `StabiliserAndAttainment.lean` | `not_exists_stabiliser_equalise_of_odd`, `exists_mem_orthogonalGroup_stabiliser_diag_eq_const_pow_two`, `not_exists_inscribed_hasVertex_totalFacetArea_eq_of_odd`, `exists_inscribed_hasVertex_totalFacetArea_eq_of_eigenvector_pow_two`, `exists_inscribed_hasVertex_totalFacetArea_eq_of_eigenvector_scalar_perp` |
| Section 5 & Section 6 | `RevolutionAndObstruction.lean` | `posDef_ellipsoidOfRevolution`, `exists_inscribed_hasVertex_simultaneous_max_of_revolution`, `exists_inscribed_hasVertex_simultaneous_max_of_scalar`, `barycentricEqualDiagSet`, `mem_barycentricEqualDiagSet_iff_stabiliser` |
| Section 5 | `ThreeDimObstruction.lean` | `exists_inscribed_hasVertex_totalFacetArea_eq_fin_three_iff`, `not_exists_inscribed_hasVertex_totalFacetArea_eq_of_triaxial`, `not_exists_inscribed_hasVertex_totalFacetArea_eq_of_diagonal_triaxial`, `standing_hypotheses_nonvacuous_triaxial`, `standing_hypotheses_nonvacuous_prescribed_L_non_eigenvector` |
| Geometric bridges, planar stabiliser & non-vacuity witnesses | `Refutations.lean` | `CentredParallelepiped.toSet_subset_solidEllipsoid_of_isInscribed`, `barycentric_iff_transpose_mulVec`, `stabiliser_fin_two_eq_one_or_swap`, `not_lem_stabiliser_equalise`, `not_prop_special_b`, `not_thm_attain_eigenvector`, `standing_hypotheses_nonvacuous_planar` |
| Umbrella re-export | `Papers/arxiv_2510_16488.lean` | Re-exports all 13 modules above |
