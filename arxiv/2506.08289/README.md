# Stereographic Projections on Some Quadric Surfaces (`arXiv:2506.08289v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of W. F. C. Barboza, T. F. Cruz, and R. B. Leal, *Stereographic Projections on Some Quadric Surfaces* (`arXiv:2506.08289v1`, version `v1`, submitted 2025-06-09).

## Source & Attribution

- **Title**: *Stereographic Projections on Some Quadric Surfaces*
- **Author(s)**: W. F. C. Barboza, T. F. Cruz, R. B. Leal
- **Copyright**: Copyright © 2025 W. F. C. Barboza, T. F. Cruz, R. B. Leal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.08289 (`arXiv:2506.08289v1`, `v1`); arXiv math.DG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable mathematical definition, construction, intermediate calculation, theorem, and remark in Sections 1–5 of `projections.tex` (`Definitions 1–5`, `Theorems 1–8`, and `Remark 1`) is formalized inside `namespace Papers.arxiv_2506_08289` on canonical `Mathlib` and `PaperLib` carriers (`EuclideanSpace ℝ (Fin 2)`, `EuclideanSpace ℝ (Fin 3)`, `EuclideanSpace.cross3`, `ParametricSurface`, `EuclideanGeometry.planarSignedCurvature`, `EuclideanGeometry.curveArcLength`, `EuclideanGeometry.axisEllipseBoundary`, `EuclideanGeometry.axisEllipse`, `EuclideanGeometry.focusDirectrixConic`, `intervalIntegral`, and `MeasureTheory.volume`). The raster illustrations (`foto01.png`–`foto05.png`) referenced in `projections.tex` are not included as image files in `arXiv:2506.08289v1`; the geometric line-quadric intersections and planar projections they illustrate are formalized directly in `Ellipsoid.lean`, `Paraboloid.lean`, and `HorizontalSections.lean`.

## Formalization Notes

None.

## Module Overview

| Source Section | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 1 (Introduction: spherical stereographic projection, Eqs. 1.1–1.2) | [`Preliminaries.lean`](Papers/arxiv_2506_08289/Preliminaries.lean) | `sphereSet`, `sphereNorthPole`, `northPoleLine`, `sphereProj`, `sphereParam`, `sphereProj_sphereParam`, `sphereParam_sphereProj`, `sphereSet_one_eq_metricSphere` |
| Section 2 (Initial Settings: regular planar curves, arc length, signed curvature, regular surfaces in `ℝ³`, Definitions 1–5, Eqs. 2.1–2.3) & planar ellipse geometry | [`Preliminaries.lean`](Papers/arxiv_2506_08289/Preliminaries.lean) | `IsRegularPlaneCurve`, `planarSignedCurvature_eq_coord`, `curveArcLength_scale_of_norm_deriv`, `IsRegularParametrization`, `isRegularParametrization_iff_injective_fderiv`, `isRegularParametrization_iff_firstFundForm_posDef`, `IsRegularSurface`, `ellipseEccentricity`, `axisEllipseBoundary_zero_eq_focusDirectrixConic`, `ellipseCurve`, `planarSignedCurvature_ellipseCurve`, `curveArcLength_ellipseCurve_scale`, `ellipseArea`, `volume_axisEllipse_zero` |
| Section 3 (Stereographic Projection of the Ellipsoid, Eqs. 3.1–3.10) | [`Ellipsoid.lean`](Papers/arxiv_2506_08289/Ellipsoid.lean) | `ellipsoidSet`, `ellipsoidNorthPole`, `ellipsoidSouthPole`, `northPoleLine_mem_ellipsoidSet_iff`, `ellipsoidParam`, `ellipsoidProj`, `ellipsoidParam_eq_sphereParam`, `ellipsoidProj_ellipsoidParam`, `ellipsoidParam_ellipsoidProj`, `ellipsoidHomeomorph`, `partialU_ellipsoidParam`, `partialV_ellipsoidParam`, `cross3_partial_ellipsoidParam`, `cross3_partial_ellipsoidParam_ne_zero`, `normalCross_ellipsoidParam`, `firstFundForm_posDef_ellipsoidParam`, `isRegularParametrization_ellipsoidParam`, `isRegularParametrization_ellipsoidSouthParam`, `isRegularSurface_ellipsoidSet` |
| Section 4 (Stereographic Projection of the Elliptical Paraboloid, Eqs. 4.1–4.9) | [`Paraboloid.lean`](Papers/arxiv_2506_08289/Paraboloid.lean) | `paraboloidSet`, `paraboloidVertex`, `northPoleLine_mem_paraboloidSet_iff`, `paraboloidParam`, `paraboloidProj`, `paraboloidProj_paraboloidParam`, `paraboloidParam_paraboloidProj`, `paraboloidHomeomorph`, `partialU_paraboloidParam`, `partialV_paraboloidParam`, `cross3_partial_paraboloidParam_two`, `cross3_partial_paraboloidParam_two_neg`, `cross3_partial_paraboloidParam_ne_zero`, `normalCross_paraboloidParam`, `firstFundForm_posDef_paraboloidParam`, `isRegularParametrization_paraboloidParam`, `paraboloidGraphChart`, `isRegularSurface_paraboloidSet` |
| Section 5 (Results and Applications: Subsections 5.1–5.4, Theorems 1–8) | [`HorizontalSections.lean`](Papers/arxiv_2506_08289/HorizontalSections.lean) | `ellipsoidSection`, `image_xy_ellipsoidSection`, `image_ellipsoidProj_section`, `ellipsoidSectionCurve_mem`, `image_ellipsoidSectionCurve_Icc`, `paraboloidSection`, `image_xy_paraboloidSection`, `image_paraboloidProj_section`, `paraboloidSectionCurve_mem`, `image_paraboloidSectionCurve_Icc`, `ellipsoid_proj_eccentricity` (Thm 1), `paraboloid_proj_eccentricity` (Thm 2), `ellipsoid_proj_curvature` (Thm 3), `paraboloid_proj_curvature` (Thm 4), `ellipsoid_proj_arcLength` & `ellipsoid_proj_perimeter` (Thm 5), `paraboloid_proj_arcLength` & `paraboloid_proj_perimeter` (Thm 6), `ellipsoid_proj_area` & `ellipsoid_proj_volume` (Thm 7), `paraboloid_proj_area` & `paraboloid_proj_volume` (Thm 8) |
| Section 5 (Remark 1: inverse growth duality, asymptotic limits, and non-degenerate witness) | [`HorizontalLimits.lean`](Papers/arxiv_2506_08289/HorizontalLimits.lean) | `ellipsoid_curvature_arcLength_product`, `ellipsoid_curvature_area_product`, `paraboloid_curvature_arcLength_product`, `paraboloid_curvature_area_product`, `ellipsoid_proj_curvature_mul_arcLength`, `ellipsoid_proj_curvature_sq_mul_area`, `paraboloid_proj_curvature_mul_arcLength`, `paraboloid_proj_curvature_sq_mul_area`, `tendsto_ellipsoid_proj_arcLength_of_curvature_zero`, `tendsto_ellipsoid_proj_curvature_of_area_zero`, `tendsto_ellipsoid_proj_curvature_nhdsLT`, `tendsto_ellipsoid_proj_area_nhdsLT`, `tendsto_paraboloid_proj_curvature_nhdsLT`, `tendsto_paraboloid_proj_area_nhdsLT`, `circle_curvature_eq_inv_radius`, `circle_curvature_sq_mul_area`, `quadric_sections_nondegenerate_witness` |
| Root re-export | [`../arxiv-2506.08289.lean`](Papers/arxiv_2506_08289/) | Public imports of `Preliminaries`, `Ellipsoid`, `Paraboloid`, `HorizontalSections`, and `HorizontalLimits` |
