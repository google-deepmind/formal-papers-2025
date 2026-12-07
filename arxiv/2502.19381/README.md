# Formalization of *On a geometric extremum problem for convex cones* (`arXiv:2502.19381v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) of Oleg Mushkarov and Nikolai Nikolov, *On a geometric extremum problem for convex cones* (`arXiv:2502.19381v2`, `cone.tex`, *Results Math.* 81 (2026), 122), including a formal counterexample and sharp equivalence for the Section 3 circumcenter coincidence remark (`cone.tex`, lines 415–416; see `## Formalization Notes`).

## Source & Attribution

- **Title**: *On a geometric extremum problem for convex cones*
- **Author(s)**: Oleg Mushkarov, Nikolai Nikolov
- **Copyright**: Copyright © 2025 Oleg Mushkarov, Nikolai Nikolov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.19381 (`arXiv:2502.19381v2`); Results Math. 81 (2026), 122
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Compiled Source Coverage

All definitions, constructions, Propositions 1–8, Corollary 7, Remarks, Footnotes, and explicit examples in `cone.tex` (`arXiv:2502.19381v2`, lines 1–492) are formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`ProperCone ℝ E`, `ProperCone.nonnegOrthant (Fin n)`, `EuclideanSpace ℝ (Fin n)`, `Affine.Simplex ℝ E n`, `μHE[d]`, `InnerProductGeometry.angle`, `Submodule.starProjection`), with zero extra axioms and zero external axiomatized megatheorems.

## Formalization Notes

### 1. Section 3, Remark after Proposition 6 (`cone.tex`, lines 415–416): Circumcenter Coincidence $C = A$

Immediately following the proof of Proposition 6, `cone.tex` (`arXiv:2502.19381v2`, lines 415–416) states for $K = (\mathbb{R}_0^+)^n$ ($n \ge 2$) and $A \in K^\circ$:

> Let us note that the circumcenter $C$ of the simplex $\mathcal{A}$ coincides with $A$ if only if $n = 3$.

Let $\mathcal{H} = \mathcal{H}(b_0)$ be the unique stationary hyperplane through $A = (a_1, \dots, a_n) \in K^\circ = (\mathbb{R}^+)^n$, let $H$ be the orthogonal projection of $O$ onto $\mathcal{H}$, and let $C$ be the circumcenter of the section $(n - 1)$-simplex $\mathcal{A} = A_1 \dots A_n$. By Eq. (3) in the proof of Proposition 1 and Remark (ii), the orthogonal projection $A''$ of $A' = \frac{n - 1}{2} A$ onto $\mathcal{H}$ coincides with $C$ and satisfies

$$\overrightarrow{CA} = \frac{n - 3}{2} \overrightarrow{AH}.$$

Consequently, $C = A$ holds if and only if $n = 3$ **or** $H = A$. Since $H$ has coordinates $\lambda_A / c_i$ and $c_i^2 - (n - 1) c_i a_i = \lambda_A$, one has $H = A$ if and only if $a_1 = a_2 = \dots = a_n$ (on the main diagonal of $K^\circ$, where $\lambda_A = n a^2$, $c_i = n a$, and $\mathcal{A}$ is a regular $(n - 1)$-simplex centered at $A = H = G = C$). Thus, in every dimension $n \neq 3$ (for example $n = 2$ or $n = 4$), any interior diagonal point $A = (a, \dots, a)$ ($a > 0$) satisfies $C = A$ despite $n \neq 3$; the equivalence $\bigl(\forall A \in K^\circ,\; C = A\bigr) \iff n = 3$ holds universally over $K^\circ$, whereas pointwise for a fixed $A \in K^\circ$ the sharp condition is $n = 3 \lor (a_1 = \dots = a_n)$.

- **Counterexample (`Papers/arxiv-2502.19381/NonnegOrthant.lean`)**:
  - `Papers.arxiv_2502_19381.erratum_circumcenter_eq_dim_four` exhibits $A = (1, 1, 1, 1) \in \mathrm{int}((\mathbb{R}_0^+)^4)$ on `ProperCone.nonnegOrthant (Fin 4)`, proving $\lambda_A = 4$, $c_i = 4$ for all $i \in \mathrm{Fin}\; 4$, and $C = A$ while $4 \neq 3$ (refuting `∀ A' ∈ interior K, (C(A') = A' ↔ 4 = 3)`).
- **Repaired statements (`Papers/arxiv-2502.19381/NonnegOrthant.lean`)**:
  - `Papers.arxiv_2502_19381.sub_circumcenter_nonnegOrthant_eq` proves $A - C = \frac{n - 3}{2} (H - A)$ for all $n \ge 2$ and $A \in \mathrm{int}(K)$.
  - `Papers.arxiv_2502_19381.orthProjOriginHyperplane_orthantStationaryNormal_eq_iff` proves $H = A \iff \forall i\, j,\; a_i = a_j$.
  - `Papers.arxiv_2502_19381.circumcenter_nonnegOrthant_eq_iff` proves the sharp pointwise equivalence $C = A \iff n = 3 \lor \forall i\, j,\; a_i = a_j$ for all $n \ge 2$ and $A \in \mathrm{int}(K)$, and `Papers.arxiv_2502_19381.circumcenter_eq_of_finrank_three` specializes to $C = A$ for all $A \in \mathrm{int}((\mathbb{R}_0^+)^3)$ when $n = 3$.

### 2. Minor Typographical Notes in Compiled Proof Displays (`cone.tex`)

- In the proof of Proposition 8 (`cone.tex` lines 458 and 461–462), line 458 writes $L_k = \mathbb{R}^{k-1} \times \mathbb{R}_0^+ \times \mathbb{R}_0^{n-k}$ with an extra subscript $0$ on $\mathbb{R}^{n-k}$, and lines 461–462 write $(a_i^{1/3} + a_j^{1/3})^{3/2} \ge (a_1^{1/3} + a_2^{1/3})^{3/2}$ with exponent $1/3$ in place of $2/3$, whereas the statement of Proposition 8 on line 438 and Corollary 7 on line 423 both state the exact exponent $(a_1^{2/3} + a_2^{2/3})^{3/2}$.
- In Section 3 lines 466–469, the minimal-segment line counts $k - 1$ and $\binom{k}{2}$ are written with $a_k < a_{k+1}$ for $2 \le k < n$ and extend identically to $k = n$ when $a_2 = \dots = a_n$.

## Module Map

### Paper Modules (`Papers/arxiv-2502.19381`)

- [../arxiv-2502.19381.lean](Papers/arxiv_2502_19381/): top-level entry module importing all paper leaves.
- [Stationarity.lean](Papers/arxiv_2502_19381/Stationarity.lean): admissible normals (`admissibleVectors`), Lagrange stationarity (`IsStationaryHyperplane`), stationary point set `stationaryPointSet`, infimal volume `infSectionVolume`, centroid–projection stationarity equivalence (Eq. (1)), existence/interior inclusion $\mathrm{int}(K) \subseteq S \subseteq (-K)^c$, and vanishing/nonexistence outside $K \cup (-K)$.
- [Hyperangle.lean](Papers/arxiv_2502_19381/Hyperangle.lean): hyperangle cones, Euler-line identities, Proposition 1 (`prop_geom1`), Remarks (i)–(ii) (`remark_finrank_two_iff`, `remark_isOrthocentric_cap`), Proposition 2 (`stationaryPointSet_eq_interior_of_innerDual_le`, `exists_frontier_unique_min_of_acute_ray`), duality/angle criteria, trihedral law of cosines (`innerDual_hyperangleCone_le_iff_trihedral_ordered`), and Proposition 3 (`innerDual_hyperangleCone_le_of_pi_div_two_le_angle`, `stationaryPointSet_eq_interior_of_pi_div_two_le_angle`).
- [PlanarCone.lean](Papers/arxiv_2502_19381/PlanarCone.lean): bisector frame `(planarBisector, planarOrthBisector)`, enlarged acute sector `planarEnlargedCone`, ratio function `planarRatioFn`, unit-ray form `planarUnitRayCoord`, admissible curve `planarAdmissibleVec`, 2D stationarity reduction, and squared-length derivative identity.
- [PlanarMobiusRatio.lean](Papers/arxiv_2502_19381/PlanarMobiusRatio.lean): Möbius reparameterization `planarMobiusRatio`, monotonicity in non-acute and acute regimes, critical point `planarCritU`, and root-counting lemmas.
- [PlanarVolumeTransfer.lean](Papers/arxiv_2502_19381/PlanarVolumeTransfer.lean): coordinate transfer between `admissibleVectors` and the ratio parameter, and local/global extremum transfer criteria.
- [PlanarClassification.lean](Papers/arxiv_2502_19381/PlanarClassification.lean): Proposition 4 in both non-acute (`prop_geom4_nonacute`) and acute (`stationaryPointSet_eq_planarEnlargedCone_sdiff_zero`, `prop_geom4_acute_mem_cone`, `prop_geom4_acute_mem_interior_sdiff`, `prop_geom4_acute_mem_frontier`, `prop_geom4_acute`) regimes plus concrete $\mathbb{R}^2$ witnesses.
- [TrihedralExample.lean](Papers/arxiv_2502_19381/TrihedralExample.lean): explicit $\mathbb{R}^3$ acute trihedral cone example at $A = (1, 0, 0)$ with three stationary planes `trihedralExample_three_stationary_planes` (two strict local minima and one saddle).
- [BoundarySegment.lean](Papers/arxiv_2502_19381/BoundarySegment.lean): positive origin-to-hyperplane distance lower bound on cone interiors (Section 2 footnote), boundary restriction cone `boundarySectionCone`, truncated segment extremum problem, and degenerate centroid relation.
- [BoundaryZero.lean](Papers/arxiv_2502_19381/BoundaryZero.lean): shared boundary-normal/determinant helpers and Proposition 5(i) (`infSectionVolume_eq_zero_of_not_exists_boundaryHyperplane`).
- [BoundaryInfimum.lean](Papers/arxiv_2502_19381/BoundaryInfimum.lean): Proposition 5(ii) (`boundaryInfimum_of_mem_interior_preimage_frontier`) and concrete $\mathbb{R}^3$ boundary witnesses.
- [NonnegOrthant.lean](Papers/arxiv_2502_19381/NonnegOrthant.lean): Section 3 irrational root equation `orthantRootFn` and unique root `orthantLambda`, Proposition 6 (`nonnegOrthant_existsUnique_stationaryHyperplane`), circumcenter identity, sharp coincidence characterization, dimension-4 counterexample (`erratum_circumcenter_eq_dim_four`), and Corollary 7 (`min_segment_nonnegOrthant_finTwo`).
- [OrthantWedgeProjection.lean](Papers/arxiv_2502_19381/OrthantWedgeProjection.lean): two-coordinate wedge $Q_{i,j}$, orthogonal coordinate-2-plane projection `orthantCoordProj`, and 2-plane reduction (`min_segment_orthantTwoCoordWedge`).
- [OrthantMinimumSegment.lean](Papers/arxiv_2502_19381/OrthantMinimumSegment.lean): Proposition 8 (`min_segment_nonnegOrthant` / `prop_dfl`) and exact counting/uniqueness (`ncard_orthantMinSegmentLines_of_lt`, `ncard_orthantMinSegmentLines_of_eq`, `ncard_orthantMinSegmentLines_eq_one_iff`, `existsUnique_orthantMinSegmentLine_iff`).
- [OrthantSegmentNonexistence.lean](Papers/arxiv_2502_19381/OrthantSegmentNonexistence.lean): nonexistence of minimal segments outside `interior K` (`not_exists_min_segment_nonnegOrthant_of_notMem_interior`) and $\mathbb{R}^3$ concrete witnesses (`(1, 2, 3)`, `(1, 2, 2)`, `(1, 1, 1)`, `(1, 1, 0)`).

### Supporting `PaperLib/` Modules

- `PaperLib/Geometry/Euclidean/OrthocentricSimplex/Basic.lean`: $n$-simplex orthocentricity `Affine.Simplex.IsOrthocentric`, opposite-edge orthogonality, Monge-point concurrence, facet inheritance, and altitude-foot coincidence.
- `PaperLib/Geometry/Euclidean/OrthocentricSimplex/HausdorffCentroid.lean`: $d$-dimensional Hausdorff centroid `EuclideanGeometry.hausdorffCentroid` and simplex vertex-centroid coincidence `Affine.Simplex.hausdorffCentroid_closedInterior_eq_centroid`.
- `PaperLib/Geometry/Convex/ConeSectionVolume/Basic.lean`: `ProperCone.strictDualCone`, `Convex.coneHyperplane`, `Convex.orthProjOriginHyperplane`, `Convex.properConeSection`, `Convex.coneTruncated`, `Convex.coneSectionVolume`, `Convex.coneSectionCentroid`, duality, compactness, centroid, and cone-volume identities.
- `PaperLib/Geometry/Convex/ConeSectionVolume/Wetterling.lean`: Wetterling's integral formula, Fréchet derivative and gradient of `Convex.coneSectionVolume`, strict convexity of truncated cone volume, and sphere-minimization characterization.

## Paper-to-Lean Correspondence

| Paper Reference (`cone.tex`) | Formalized Lean Declarations |
| :--- | :--- |
| Section 1 (Eq. (1), $K^\circ \subseteq S \subseteq (-K)^c$, $A \notin K \cup -K$) | `isStationaryHyperplane_iff_orthProj_vsub_eq_nsmul_centroid`, `existsUnique_stationaryPoint_of_mem_strictDualCone`, `interior_subset_stationaryPointSet`, `stationaryPointSet_subset_compl_neg`, `infSectionVolume_eq_zero_of_notMem_union_neg`, `not_exists_isMinOn_coneSectionVolume_of_notMem_union_neg` |
| Section 2, Proposition 1 & Remarks (i)–(ii) | `prop_geom1`, `sub_pointA''_eq_orth_smul_sub`, `centroid_sub_circumcenter_eq_smul_mongePoint_sub_circumcenter`, `remark_finrank_two_iff`, `remark_isOrthocentric_cap` |
| Section 2, Proposition 2 | `barycentric_stationarity_rel`, `stationaryPointSet_eq_interior_of_innerDual_le`, `exists_frontier_unique_min_of_acute_ray` |
| Section 2, Duality Remarks, Trihedral Law of Cosines & Proposition 3 | `hyperangleCone_subset_innerDual_iff_angle`, `innerDual_hyperangleCone_le_iff_dualVec_angle`, `innerDual_hyperangleCone_le_iff_trihedral_ordered`, `innerDual_hyperangleCone_le_of_pi_div_two_le_angle`, `stationaryPointSet_eq_interior_of_pi_div_two_le_angle` |
| Section 2, Proposition 4 | `prop_geom4_nonacute`, `stationaryPointSet_eq_planarEnlargedCone_sdiff_zero`, `prop_geom4_acute_mem_cone`, `prop_geom4_acute_mem_interior_sdiff`, `prop_geom4_acute_mem_frontier`, `prop_geom4_acute` |
| Section 2, Trihedral Example (`cone.tex`, lines 289–293) | `trihedralExample_three_stationary_planes` |
| Section 2, Distance Footnote & Proposition 5 | `exists_pos_le_infDist_coneHyperplane_of_mem_interior`, `infSectionVolume_eq_zero_of_not_exists_boundaryHyperplane`, `not_exists_isMinOn_of_not_exists_boundaryHyperplane`, `boundaryInfimum_of_mem_interior_preimage_frontier`, `degenerate_centroid_relation_of_isMinOn_boundarySectionCone` |
| Section 3, Root Equation & Proposition 6 | `existsUnique_pos_orthantLambda`, `nonnegOrthant_existsUnique_stationaryHyperplane`, `coneSectionVolume_orthantStationaryNormal` |
| Section 3, Circumcenter Remark (lines 415–416; see `## Formalization Notes`) | `sub_circumcenter_nonnegOrthant_eq`, `circumcenter_nonnegOrthant_eq_iff`, `circumcenter_eq_of_finrank_three`, `erratum_circumcenter_eq_dim_four` |
| Section 3, Corollary 7 | `orthantLambda_finTwo`, `coneSectionVolume_orthantStationaryNormal_finTwo`, `min_segment_nonnegOrthant_finTwo` |
| Section 3, Proposition 8, Counting/Uniqueness & Non-Interior Remarks | `min_segment_orthantTwoCoordWedge`, `min_segment_nonnegOrthant`, `prop_dfl`, `ncard_orthantMinSegmentLines_of_lt`, `ncard_orthantMinSegmentLines_of_eq`, `ncard_orthantMinSegmentLines_eq_one_iff`, `existsUnique_orthantMinSegmentLine_iff`, `not_exists_min_segment_nonnegOrthant_of_notMem_interior` |
