# General M-estimators of Location on Riemannian Manifolds: Existence and Uniqueness

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Jongmin Lee and Sungkyu Jung, *General M-estimators of location on Riemannian manifolds: existence and uniqueness* (`arXiv:2508.16149v2`, DOI `10.1016/j.spl.2026.110670`).

## Source & Attribution

- **Title**: *General M-estimators of location on Riemannian manifolds: existence and uniqueness*
- **Author(s)**: Jongmin Lee, Sungkyu Jung
- **Copyright**: Copyright © 2026 Jongmin Lee, Sungkyu Jung (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.16149v2 (`arXiv:2508.16149v2`); DOI: https://doi.org/10.1016/j.spl.2026.110670
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, intermediate results, propositions, lemmas, theorems, and corollaries in `main.tex` (`arXiv:2508.16149v2`) are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms:

- **Compiled mathematical scope**: Covers 100% of compiled mathematical definitions and results in `main.tex`: Definition 1 (`populationObjective`, `populationMEstimatorSet`, `sampleObjective`, `sampleMEstimatorSet`), conditions `(C1)`–`(C3)`, assumptions `(A1)`–`(A2)` and support radii in Equation (1), Proposition 1, Theorem 1, Corollary 1 (sample existence), Lemma 1 (Appendix C, ball containment), Lemma 2 (Appendix C, derivative inequality), Theorem 2 (parts (a) and (b)), and Corollary 2 (parts (a) and (b)).
- **Standing manifold hypotheses**: While Section 2 of the paper states that `M` is connected and separable, the Lean existence and uniqueness theorems hold without explicit `[ConnectedSpace M]` or `[SeparableSpace M]` assumptions for any complete, boundaryless smooth Riemannian manifold `(M, g)` (for which `ProperSpace M` follows via Hopf–Rinow).
- **Concrete non-degenerate witnesses**: `SampleUniqueness.lean` instantiates the joint theorem hypotheses on both the non-compact flat plane `EuclideanSpace ℝ (Fin 2)` (with `huberLoss 1` and `lpLoss 3`) and the compact positively curved round unit 2-sphere `S²` (with `lpLoss 3` and `Δ = 1 > 0`).

## Formalization Notes

- **Lemma 1 (Appendix C, ball containment) radius and strong convexity**: In `arXiv:2508.16149v2`, Lemma 1 states that there exist `p₀ ∈ M` and a finite `r ∈ (0, r₀)` such that `E ⊂ B_r(p₀)` and `B_r(p₀)` is strongly convex. In `Papers/arxiv_2508_16149/BallContainment.lean`, `exists_ball_superset_populationMEstimatorSet` (and `populationMEstimatorSet_subset_ball_of_finite`) establishes the `r = r₀.toReal` formulation whenever `r₀ < ∞` (i.e., `0 < r`, `ENNReal.ofReal r ≤ r₀`, and `populationMEstimatorSet ρ μ ⊆ Metric.ball p₀ r`, matching the v1 statement of the lemma rather than shrinking to a strict sub-radius `r < r₀.toReal`). Strong geodesic convexity of balls of radius `r` satisfying `ENNReal.ofReal r ≤ supportRadiusC3 I M` is proved separately in `Papers/arxiv_2508_16149/RiemannianComparison.lean` (`existsUnique_minimizing_geodesic_mem_ball`) and used directly in the proofs of Theorem 2 (`GeodesicConvexityUniqueness.lean` and `Uniqueness.lean`), so Theorem 2 and Corollary 2 hold in full generality without loss of strength.
- **Generalized support-radius hypothesis in Theorem 2 and Corollary 2**: Assumption `(A2)` in Equation (1) fixes `r₀ = supportRadiusC2 I M` under `(C2)` and `r₀ = supportRadiusC3 I M` under `(C3)`. The Lean theorems slightly generalize this to any `r₀ ≤ supportRadiusC2 I M` (under `(C2)`) or `r₀ ≤ supportRadiusC3 I M` (under `(C3)`).
- **Connectedness and separability**: As noted above, `ProperSpace M` follows from `[CompleteSpace M]` via Hopf–Rinow in our Riemannian geometry library, so `[ConnectedSpace M]` and `[SeparableSpace M]` are not required as explicit hypotheses in Proposition 1, Theorem 1, Corollary 1, Theorem 2, or Corollary 2.

## Module Map

| Module | Summary & Key Declarations |
|:--- |:--- |
| `Papers/arxiv_2508_16149.lean` | Root re-export module for all 12 paper submodules |
| `Papers/arxiv_2508_16149/LossCalculus.lean` | Conditions `(C1)`–`(C3)` (`IsLossC1`, `IsLossC2`, `IsLossC3`), Lemma 2 (`derivWithin_le_mul_iteratedDerivWithin`, `strictMonoOn_derivWithin`, `strictMonoOn_and_derivWithin_le_of_isLossC3`), `(C3) → (C2)`, `C^2` regularity of `v ↦ ρ ‖v‖`, `huberLoss`, `lpLoss` |
| `Papers/arxiv_2508_16149/Defs.lean` | `IsSectionalCurvatureLe`, `sectionalCurvatureSup`, `supportRadiusC2`, `supportRadiusC3`, `populationObjective`, `populationMEstimatorSet`, `sampleObjective`, `sampleMEstimatorSet`, `IsIntegrableLoss`, `IsSupportedInBall`, `IsSupportedOnGeodesic`, and `TauCeti.Probability.empiricalFiniteMeasure` bridges |
| `Papers/arxiv_2508_16149/Existence.lean` | `exists_escaping_geodesicRay`, `exists_compact_coercive` (Prop 1), `lowerSemicontinuous_populationObjective`, `nonempty_populationMEstimatorSet` (Thm 1), `nonempty_sampleMEstimatorSet` (Cor 1) |
| `Papers/arxiv_2508_16149/SturmComparison.lean` | 1D Sturm–Liouville comparison (`sturm_comparison_nonneg`, `sturm_two_point_nonneg`) and radial distance potential identities |
| `Papers/arxiv_2508_16149/ToponogovHinge.lean` | `radialDistancePotential_comp_geodesic_ode`, `toponogov_hinge_upper`, `mgradient_dist_eq_neg_inv_dist_smul_riemannianLog` |
| `Papers/arxiv_2508_16149/RiemannianComparison.lean` | `existsUnique_minimizing_geodesic_mem_ball`, `dist_reflection_lt_of_mem_ball`, `inner_mgradient_dist_curveVelocity_neg_at_sphere`, `cot_mul_sqrt_gt_neg_tan_mul_cos` |
| `Papers/arxiv_2508_16149/BallContainment.lean` | `populationMEstimatorSet_subset_ball_of_finite`, `exists_ball_superset_populationMEstimatorSet` (Lemma 1) |
| `Papers/arxiv_2508_16149/DegreeUniqueness.lean` | `det_pos_of_inner_pos`, `existsUnique_zero_ball_of_inner_pos`, `existsUnique_criticalPoint_ball_of_fderiv_pos`, `existsUnique_criticalPoint_ball_of_contDiffOn` |
| `Papers/arxiv_2508_16149/NormalCoordinates.lean` | `isGeodesicCurve_reverse`, `contMDiffAt_loss_dist_riemannianExp_prod`, `contDiffOn_integral_loss_dist_riemannianExp`, `secondDeriv_comp_eq` |
| `Papers/arxiv_2508_16149/GeodesicConvexityUniqueness.lean` | Geodesic convexity of `t ↦ ρ (dist x (γ t))`, `unique_populationMEstimator_of_isLossC2` (Thm 2(a)), `unique_populationMEstimator_of_isLossC3_of_nonpos` (Thm 2(b), `Δ ≤ 0`) |
| `Papers/arxiv_2508_16149/Uniqueness.lean` | `unique_populationMEstimator_of_isLossC3_of_pos` (Thm 2(b), `Δ > 0`), `unique_populationMEstimator_of_isLossC3`, `unique_populationMEstimator` (Thm 2) |
| `Papers/arxiv_2508_16149/SampleUniqueness.lean` | `unique_sampleMEstimator_of_isLossC2`, `unique_sampleMEstimator_of_isLossC3`, `unique_sampleMEstimator` (Cor 2), `unique_sampleMEstimator_euclideanSpace_huberLoss_and_lpLoss`, `unique_sampleMEstimator_sphereTwo_lpLoss` |

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`, `arXiv:2508.16149v2`) | Lean Declaration(s) (`Papers.arxiv_2508_16149.*`) |
|:--- |:--- |
| Definition 1 (`F`, `E`, `F_n`, `E_n`) | `populationObjective`, `populationMEstimatorSet`, `sampleObjective`, `sampleMEstimatorSet` |
| Conditions `(C1)`, `(C2)`, `(C3)` | `IsLossC1`, `IsLossC2`, `IsLossC3`, `IsLossC3.toIsLossC2` |
| Assumptions `(A1)`, `(A2)` & Equation (1) | `IsIntegrableLoss`, `IsSupportedInBall`, `supportRadiusC2`, `supportRadiusC3` |
| Proposition 1 | `exists_compact_coercive`, `populationMEstimatorSet_subset_of_coercive` |
| Theorem 1 | `nonempty_populationMEstimatorSet` |
| Corollary 1 (sample existence) | `nonempty_sampleMEstimatorSet` |
| Lemma 1 (Appendix C, ball containment) | `populationMEstimatorSet_subset_ball_of_finite`, `exists_ball_superset_populationMEstimatorSet` |
| Lemma 2 (Appendix C, derivative inequality) | `IsLossC3.strictMonoOn_derivWithin`, `IsLossC3.derivWithin_le_mul_iteratedDerivWithin`, `strictMonoOn_and_derivWithin_le_of_isLossC3` |
| Theorem 2(a) | `unique_populationMEstimator_of_isLossC2` |
| Theorem 2(b) | `unique_populationMEstimator_of_isLossC3_of_nonpos`, `unique_populationMEstimator_of_isLossC3_of_pos`, `unique_populationMEstimator_of_isLossC3` |
| Theorem 2 | `unique_populationMEstimator` |
| Corollary 2 | `unique_sampleMEstimator_of_isLossC2`, `unique_sampleMEstimator_of_isLossC3`, `unique_sampleMEstimator` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2508_16149
lake exe axioms --module Papers.arxiv_2508_16149
```
