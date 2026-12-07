# A Polynomial Formula for the Perspective Four Points Problem

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, lemmas, propositions,
theorem, corollary, algebraic-geometric remarks, and worked numerical example from David Lehavi
and Brian Osserman, *"A polynomial formula for the perspective four points problem"*
(`arXiv:2501.13058v2`).

All formalized results hold unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) using canonical shared carriers from `Mathlib`, `TauCeti`, and
`PaperLib`. All declarations live in `namespace Papers.arxiv_2501_13058`.

## Source & Attribution

- **Title**: *A polynomial formula for the perspective four points problem*
- **Author(s)**: David Lehavi, Brian Osserman
- **Copyright**: Copyright © 2025 David Lehavi, Brian Osserman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.13058 (`arXiv:2501.13058v2`);
  DOI: https://doi.org/10.1007/s11263-025-02660-8; International Journal of Computer Vision,
  Volume 134, article number 133, (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion `README.md`
  file are an AI-generated mathematical formalization adapted from the source paper. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Boundary

- **In scope (100% formalized under standard Lean axioms)**: Sections 3, 4, and 5, Remark 6.3
  of Section 6, and Appendices A and B of `four_point_correspondence.tex` (`arXiv:2501.13058v2`),
  covering every compiled definition, lemma, proposition, theorem, corollary, worked example,
  and mathematical remark across 11 Lean modules.
- **Outside mathematical theorem scope**: Section 6's heuristic PnP RANSAC / seed-union / Horn /
  Fletcher Levenberg–Marquardt implementation pipeline, Horner evaluation-graph node-count remarks
  (Remarks 6.1, 6.2, and 6.4), and Section 7's C++/OpenCV empirical benchmarks (`anc/*.cc`,
  `anc/*.h`) contain no mathematical theorems and are excluded.

## Formalization Notes

- **Proof of Lemma 5.2 (`four_point_correspondence.tex:615`, `arXiv:2501.13058v2`)**:
  The lemma statement itself holds as written, and the formalization proves all downstream
  consequences unconditionally. In the proof text (`four_point_correspondence.tex:615`), the
  transposition $\tau_{1,2}$ is written when forming $\ell_3$ from $Q_3$ by cancelling leading
  $z_3^4$ terms. Because all three coefficient polynomials $X_{3,0}, X_{3,1}, X_{3,2}$ of $Q_3$ are
  skew-symmetric under $\tau_{1,2} = \mathrm{swap}(1, 2)$ ($\tau_{1,2}(Q_3) = -Q_3$), cancelling
  the leading terms between $Q_3$ and $\tau_{1,2}(Q_3)$ yields the zero polynomial in
  $\mathbb{Z}[a_\bullet, b_\bullet, c_\bullet, d_\bullet, z_0, z_1, z_2, z_3]$ (proved in
  `Papers.arxiv_2501_13058.permCoordAlgEquiv_coeffPoly_three_swap_one_two`,
  `Papers.arxiv_2501_13058.permFullAlgEquiv_quadPolyAtDepthSq_three_swap_one_two`, and
  `Papers.arxiv_2501_13058.quadPolyAtDepthSq_three_cancel_swap_one_two_eq_zero` in
  [`Elimination.lean`](Papers/arxiv_2501_13058/Elimination.lean), and illustrated on the front-of-camera configuration of
  Example 5.3 by
  `Papers.arxiv_2501_13058.errata_tau12_Q3_vanishes_on_example` in
  [`Genericity.lean`](Papers/arxiv_2501_13058/Genericity.lean)). Replacing $\tau_{1,2}$ with $\tau_{0,1}$ (`linearSwap 3 =
  Equiv.swap 0 1`, `linearElim_mem_ideal` in [`Elimination.lean`](Papers/arxiv_2501_13058/Elimination.lean)) or
  $\tau_{0,2}$ (`quadPolyAtDepthSq_three_cancel_swap_zero_two_mem_ideal` and
  `evalLinearSlope_three_swap_zero_two_ex_ne_zero` in
  [`VarietyConstraints.lean`](Papers/arxiv_2501_13058/VarietyConstraints.lean)) produces a nonzero linear equation
  $\ell_3 \in I$ satisfying all generic nonvanishing theorems (`lma_linear_nonvanishing`,
  `generic_nonvanishing_config_space`, `generic_nonvanishing_solvable_params`,
  `generic_nonvanishing_perspectiveCoordSet`, and `generic_nonvanishing_perspectiveCanvasCoordSet`).
- **Front-of-camera positivity convention in Proposition 4.3 and Corollary 5.4**:
  The paper's standing perspective assumption that the transformed 3D points lie in front of the
  camera ($z > 0$) is omitted from the displayed statements of Proposition 4.3 and Corollary 5.4
  but explicitly invoked in their proofs to fix signs and ensure positive depths. The formalization
  states this hypothesis explicitly as `0 < (T (P 3)) 2` in `prp_z_transform`
  ([`EuclideanCayleyMenger.lean`](Papers/arxiv_2501_13058/EuclideanCayleyMenger.lean)) and `∀ i, 0 < (T (P i)) 2` in
  `algorithm_recovers_depths` ([`Algorithm.lean`](Papers/arxiv_2501_13058/Algorithm.lean)) and `fourPointAlgorithm_spec`
  ([`VarietyConstraints.lean`](Papers/arxiv_2501_13058/VarietyConstraints.lean)), and additionally records the
  behind-camera and mixed-sign behaviors in `algorithm_recovers_depths_of_neg` and
  `algorithm_sign_obstruction_of_mixed_signs`.

## Module Map

| Module | Source Coverage | Key Contents |
| :--- | :--- | :--- |
| [`Geometry.lean`](Papers/arxiv_2501_13058/Geometry.lean) | Section 4 | Invariants `(a, c)` and `(b, d)`, `E(3)`/`O(3)` invariance, `SatisfiesIncidence`, Proposition 4.1, Proposition 4.2, Proposition 4.3, Remark 4.4, Remark 4.5 |
| [`EuclideanCayleyMenger.lean`](Papers/arxiv_2501_13058/EuclideanCayleyMenger.lean) | Section 4 (completions) | Openness of `U₀` (`isOpen_isNonOrthogonalLines`), continuity of `linesDists`, `SO(3)` rotation (`det R = 1`), edge-only & `affineSpan` uniqueness (Proposition 4.1), direct `prp_z_transform`, degenerate-inclusive `cayleyMengerDet_eq_288_mul_volume_sq`, semialgebraic range `mem_range_ptsDists_iff_semialgebraic` (Remark 4.4), upstairs & open-domain non-algebraicity `not_algebraic_ray_eq`, `not_algebraic_ray_eq_on_nonzero`, `not_algebraic_upstairs_ray_system`, `not_algebraic_upstairs_ray_system_on_open` (Remark 4.5) |
| [`Coefficients.lean`](Papers/arxiv_2501_13058/Coefficients.lean) | Appendix B & Section 5 | Indeterminates `CoordVar`/`FullVar`, `S₃` actions, `polyX00`–`polyX32`, `coeffPoly`, `evalCoeff`, `q0_resultant_identity`, `q3_resultant_identity` |
| [`Elimination.lean`](Papers/arxiv_2501_13058/Elimination.lean) | Section 5 (Theorem 5.1, Lemma 5.2, Appendix A) | Incidence ideal `incidenceIdeal`, `quadPolyAtDepthSq_mem_ideal`, skew-symmetry of `Q₃` under `τ₁₂`, `linearSwap`, `linearElim_mem_ideal` |
| [`Algorithm.lean`](Papers/arxiv_2501_13058/Algorithm.lean) | Section 3, Corollary 5.4, Remark 6.3 | Quadratic solvers `quadPoly`, `candidateDepthSqFinset` (`card ≤ 2`), `candidateDepthTuplesFinset` (`card ≤ 16`), `incidenceError`, `algorithm_recovers_depths`, error equivalence & early rejection |
| [`VarietyConstraints.lean`](Papers/arxiv_2501_13058/VarietyConstraints.lean) | Sections 3 & 5 (`fourPointAlgorithm`, Proposition 5.6, Example 5.3) | Explicit `fourPointAlgorithm` & `fourPointAlgorithm_spec`, behind-camera & mixed-sign obstructions (Corollary 5.4), early-rejection witness, `elimQuadPoly`/`elimLinearPoly` degree theorems, `τ₀₂` repair on `Q₃`, minimal-LCM minor constraints `reducedVarMinor1Poly`/`reducedVarMinor2Poly`, `affineIndependent_exampleP3D`, `exampleZ_rotated_dist_sq_eq` |
| [`Example.lean`](Papers/arxiv_2501_13058/Example.lean) | Section 5 (Example 5.3, Lemma 5.2, Remark 5.8) | Exact `ℚ`/`ℝ` coordinates for Example 5.3, `exampleQuad_gcd_eq_X_sub`, `example_exists_rigid_transform`, `lma_linear_nonvanishing`, `remark_coplanar_nonvanishing` |
| [`Variety.lean`](Papers/arxiv_2501_13058/Variety.lean) | Section 5 (Definition 5.5, Proposition 5.6, joint Example 5.3) | Rational invariants `evalGDiag`/`evalGMat`, minor polynomials `varMinor1Poly`/`varMinor2Poly`, `SatisfiesVarietyConstraints`, `prp_var_eqs_lines`, `prp_var_eqs_canvas`, `example_algorithm_recovers_depths` |
| [`Dimension.lean`](Papers/arxiv_2501_13058/Dimension.lean) | Section 5 (Remark 5.7) | Varieties `wSet`/`vSet`, `wSetZariskiHomeomorph` (`W ≃ 𝔸¹⁰`), irreducibility, Chevalley constructibility over `ℂ`, finite fibers (`≤ 16`), `dim W = dim V = 10` |
| [`Genericity.lean`](Papers/arxiv_2501_13058/Genericity.lean) | Section 5 (Remarks 5.7–5.9 & Lemma 5.2) | `ptsDists_eq_iff`, `rotOpticalAxis`, `normalized_canvasBD_eq_iff`, `nonrealizable_vSet_witness`, `perspectiveCoordSet_ssubset_vSet`, `not_all_varMinor_vanish_of_codim_two`, `generic_nonvanishing_config_space`, `generic_nonvanishing_solvable_params`, `τ₁₂` cancellation witness on `Q₃` |
| [`PerspectiveGenericity.lean`](Papers/arxiv_2501_13058/PerspectiveGenericity.lean) | Section 5 (Lemma 5.2, Proposition 5.6, Remarks 5.7–5.9) | `coordSpaceEquiv`, `fullSpaceEquiv`, `wSet_eq_graph`, `dense_open_finite_fibers_wSet` (Zariski & Euclidean), `dense_open_nonvanishing_vSet`, `generic_nonvanishing_perspectiveCoordSet`, `generic_nonvanishing_perspectiveCanvasCoordSet`, `not_dvd_planarCayleyMengerPoly`, `so2_eq_range_rotOpticalAxis`, `exists_rigid_slice_3D` |

## Source Correspondence

| Compiled Source Item (`four_point_correspondence.tex`) | Primary Lean Declarations (`Papers.arxiv_2501_13058`) |
| :--- | :--- |
| Section 3, Steps 1–6 | `ptsA`, `ptsC`, `canvasB`, `canvasD`, `quadPoly`, `candidateDepthSqFinset`, `signedDepth`, `candidateDepthTuplesFinset`, `incidenceError`, `originalCanvasDepth`, `fourPointAlgorithm`, `fourPointAlgorithm_spec` |
| Proposition 4.1 | `tetrahedron_determined_up_to_rigid`, `tetrahedron_determined_up_to_rigid_of_dist_sq_eq`, `tetrahedron_determined_up_to_rigid_of_lt`, `tetrahedron_rigid_unique_on_affineSpan`, `tetrahedron_rigid_unique_of_affineIndependent` |
| Maps (1), (2) (Section 4) | `ptsDists`, `ptsDists_map_affineIsometryEquiv`, `IsNonOrthogonalLines`, `isOpen_isNonOrthogonalLines`, `linesDists`, `continuousOn_linesDists`, `linesDists_mapLine`, `linesB_of_canvas_normalized`, `linesD_of_canvas_normalized` |
| Proposition 4.2, Equation (3) | `SatisfiesIncidence`, `rotated_depths_satisfiesIncidence`, `exists_depths_satisfiesIncidence`, `satisfiesIncidence_iff_dist_sq_eq`, `satisfiesIncidence_iff_rotated_dist_sq_eq` |
| Proposition 4.3 | `originalCanvasDepth`, `originalCanvasDepth_spec`, `prp_z_transform`, `rotated_depth_sign_eq`, `rotated_depth_three_pos_of_front`, `exists_oriented_rotation_opticalAxis`, `exists_rotation_mapLine_eq_opticalAxis` |
| Remark 4.4, Equation (4) | `cayleyMengerMatrix`, `planarCayleyMengerMatrix`, `cayleyMengerMatrix_simplex_eq`, `cayleyMengerDet_nonneg`, `cayleyMengerDet_eq_288_mul_volume_sq`, `cayleyMengerDet_eq_zero_of_isOnCanvas`, `planarCayleyMengerDet_eq_zero`, `mem_range_ptsDists_iff`, `mem_range_ptsDists_iff_semialgebraic` |
| Remark 4.5 | `invariant_rotated_ray_eq`, `invariant_rotated_ray_cleared`, `not_algebraic_ray_eq`, `not_algebraic_ray_eq_on_nonzero`, `not_poly_zero_locus_ray_eq`, `not_algebraic_upstairs_ray_system`, `not_algebraic_upstairs_ray_system_on_open` |
| Theorem 5.1 & Appendix B | `polyX00`–`polyX32`, `coeffPoly`, `evalCoeff`, `q0_resultant_identity`, `q3_resultant_identity`, `quadPolyAtDepthSq`, `quadPolyAtDepthSq_mem_ideal`, `eval_quadPoly_eq_zero`, `elimQuadPoly`, `elimQuadPoly_natDegree_eq_two` |
| Lemma 5.2 | `linearSwap`, `linearElim`, `linearElim_mem_ideal`, `eval_linearElim_eq_zero`, `elimLinearPoly`, `elimLinearPoly_natDegree_eq_one`, `linearPoly`, `linearPoly_natDegree_eq_one`, `lma_linear_nonvanishing`, `lma_linear_nonvanishing_lines`, `generic_nonvanishing_config_space`, `generic_nonvanishing_solvable_params`, `generic_nonvanishing_perspectiveCoordSet`, `generic_nonvanishing_perspectiveCanvasCoordSet` |
| Example 5.3 | `exA`–`exD`, `exampleP3D`, `affineIndependent_exampleP3D`, `examplePCanvas`, `exampleZ`, `exampleZOrig`, `exampleZ_satisfiesIncidence`, `exampleZ_rotated_dist_sq_eq`, `exampleLinear_iff`, `exampleQuad_gcd_eq_X_sub`, `example_exists_rigid_transform`, `example_algorithm_recovers_depths` |
| Corollary 5.4 | `algorithm_recovers_depths`, `fourPointAlgorithm_spec`, `algorithm_recovers_depths_of_neg`, `algorithm_sign_obstruction_of_mixed_signs`, `generic_nonvanishing_solvable_params`, `example_algorithm_recovers_depths` |
| Definition 5.5 & Proposition 5.6 | `evalGDiag`, `evalGMat`, `varMinor1Poly`, `varMinor2Poly`, `SatisfiesVarietyConstraints`, `prp_var_eqs_lines`, `prp_var_eqs_canvas`, `reducedVarMinor1Poly`, `reducedVarMinor2Poly`, `ReducedSatisfiesVarietyConstraints`, `prp_var_eqs_reduced`, `example_satisfiesVarietyConstraints` |
| Remark 5.7 (`W`, `V`, fibers, dimension) | `wSet`, `vSet`, `coordSpaceEquiv`, `fullSpaceEquiv`, `wSet_eq_graph`, `wSetZariskiHomeomorph`, `wSetRealHomeomorph`, `isIrreducible_affineZariski_wSet`, `isIrreducible_affineZariski_vSet`, `isConstructible_affineZariski_vSet_complex`, `fiber_vSet_finite_of_linearSlope_ne_zero`, `dense_open_finite_fibers_wSet`, `dense_open_finite_fibers_wSet_real`, `example_fiber_vSet`, `topologicalKrullDim_wSet_eq`, `topologicalKrullDim_vSet_eq`, `nonrealizable_vSet_witness`, `perspectiveCoordSet_ssubset_vSet` |
| Remark 5.8 (codimension-2 nontriviality & coplanar nonvanishing) | `exists_depths_of_varietyConstraints_algClosed`, `not_all_varMinor_vanish_of_codim_two`, `planarCayleyMengerPoly`, `aeval_planarCayleyMengerPoly_eq_zero_of_isOnCanvas`, `not_dvd_planarCayleyMengerPoly`, `remark_coplanar_nonvanishing` |
| Remark 5.9 | `ptsDists_eq_iff`, `rotOpticalAxis`, `canvasBD_rotOpticalAxis`, `normalized_canvasBD_eq_iff`, `so2_eq_range_rotOpticalAxis`, `exists_rigid_slice_3D` |
| Remark 6.3 | `incidenceError_eq_abs_dist_sq_diff`, `incidenceError_eq_abs_dist_sq_diff_normalized`, `exists_rigid_of_incidenceError_eq_zero`, `not_exists_rigid_pos_of_forall_incidenceError_pos`, `example_early_rejection_witness` |
| Appendix A | `quadPolyAtDepthSq`, `q0_resultant_identity`, `q3_resultant_identity`, `evalCoeff_zero_ac`, `evalLinearSlope_zero_ac` |
