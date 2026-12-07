# Online Subspace Learning on Flag Manifolds for System Identification (`arXiv:2511.06416v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Dian Jin and Jeremy Coulson, *Online Subspace Learning on Flag Manifolds for System Identification*, pinned to `arXiv:2511.06416v2` (`l4dc2026-sample.tex` -> `v2/paper_v2.tex`, dated 2026-04-10).

## Formalization Notes

Source: Dian Jin and Jeremy Coulson, *Online Subspace Learning on Flag Manifolds for System Identification*, `arXiv:2511.06416v2` (`l4dc2026-sample.tex` -> `v2/paper_v2.tex`, dated 2026-04-10).

None.

## Source & Attribution

- **Title**: *Online Subspace Learning on Flag Manifolds for System Identification*
- **Author(s)**: Dian Jin, Jeremy Coulson
- **Copyright**: Copyright © 2026 Dian Jin, Jeremy Coulson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.06416 (`arXiv:2511.06416`, formalization pinned to `arXiv:2511.06416v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalized definitions, structural identities, variational optimality theorems, Riemannian gradient descent constructions (`FRONT` and `GREAT`), Proposition 1 algorithm equivalence, subspace predictor properties, and switched ARX system results are proved inside `namespace Papers.arxiv_2511_06416` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external theorem assumptions.

- **Smooth manifold foundations**: Reusable smooth manifold charts, embedded projector models, induced Riemannian metrics, and the Grassmannian–singleton-flag Riemannian isometry are established in `PaperLib/Geometry/Riemannian/{Grassmannian,FlagChart,FlagManifold}.lean` on `TauCeti.finiteGrassmannian` and `Module.PartialFlag`.
- **Empirical plots vs. mathematical theorems in Section 5**: Figures 1–4 in Section 5 of `v2/paper_v2.tex` present Monte Carlo numerical experiments (100 random trials generated via Python/Pymanopt and plotted from CSV logs, comparing `FRONT` against `GREAT`, `PAST`, `N4SID`, and a non-learning baseline). All mathematical formulations, switched tracking instances, offline Hankel and thin-SVD constructions, predictor invariance/optimality/exact-recovery guarantees, the ensemble cumulative prediction error bound, and the switched SISO ARX observability-rank and restricted-behavior dimension jump theorems are proved in Lean 4; only the empirical simulation plot data itself is non-theorem empirical output.
- **Formalization notes**: None (see `## Formalization Notes`).

## Module Map

### Paper Modules (`Papers/arxiv-2511.06416/`)

- [`Papers/arxiv-2511.06416.lean`](Papers/arxiv_2511_06416/): Top-level re-export module for the entire formalization.
- [`SubspaceGeometry.lean`](Papers/arxiv_2511_06416/SubspaceGeometry.lean) *(Section 2 & Example 1)*: Rectangular identity matrices, trajectory windows, `Matrix.IsOrthonormalCols` Stiefel bridges (`isOrthonormalCols_iff_mem_stiefel`, `stiefelProjector_eq_grassmannProjector`), `Matrix.pinv` right-orthogonal equivariance (`pinv_mul_orthogonal`), partial flag signatures, Stiefel flag representatives (`IsStiefelFlagRep`, `stiefelSlice`, `stiefelFlagBlock`), unequal-dimension chordal distance (`subspaceChordalDist`, `grassmannChordalDist`, Ye–Lim Theorem 12 zero-distance characterization `subspaceChordalDist_eq_zero_iff`), and Example 1 (`exampleFlagU`, `exampleFlagV`, `exampleFlagV_ne_exampleFlagU`).
- [`SystemSetup.lean`](Papers/arxiv_2511_06416/SystemSetup.lean) *(Section 3)*: Time-varying subspace tracking problem (`SubspaceTrackingProblem`, `IsToleranceTracking`, `IsFlagToleranceTracking`), discrete-time LTV systems (`LTVSystem`, `IsLTVTrajectory`, `ltvObsMatrix`, `ltvMarkovMatrix`, `ltvBehaviorMatrix`), behavioral trajectory factorization (`ltv_traj_eq_behaviorMatrix_mulVec_of_end`), restricted behavior subspace and rank formula (`ltvRestrictedBehavior`, `finrank_ltvRestrictedBehavior`), and a concrete time-varying rank system witness (`timeVaryingRankSystem`, `timeVaryingTrackingProblem`).
- [`FlagTracking.lean`](Papers/arxiv_2511_06416/FlagTracking.lean) *(Section 4)*: Sliding data windows (`dataWindowMatrix`), Grassmannian PCA and Flag Trick objectives (`grassmannCost`, `flagTrickMatrix`, `flagCost`), closed-form global optimality via singular values and Abel summation (`pcaSubspace`, `grassmannCost_ge_sum_tail_singularValues`, `exists_grassmannCost_minimizer`, `pcaFlag`, `flagCost_ge_canonicalSVD`, `exists_flagCost_minimizer`), `C^∞` smoothness on the manifolds (`contMDiff_grassmannCost`, `contMDiff_flagCost`), `FRONT` and `GREAT` Riemannian gradient descent algorithms (`frontRun`, `greatRun`), autonomous and streaming algorithm equivalence (`AlgorithmsEquivalent`, `TimeAlgorithmsEquivalent`), Proposition 1 equivalence under `singletonRiemannianIsometry` (`frontStep_singletonRiemannianIsometry`, `frontRun_singletonRiemannianIsometry`, `chordalDist_frontRun_singleton_eq_greatRun`), and a `(3, ![1])` concrete witness.
- [`SubspacePredictor.lean`](Papers/arxiv_2511_06416/SubspacePredictor.lean) *(Section 2 Gaussian notation & Section 5)*: Isotropic Gaussian noise (`isotropicGaussianMeasure` matching `multivariateGaussian 0 (σ² • 1)`), geodesic tracking sequences (`geodesicFlagStep`, `geodesicFlagTrack`, `geodesicSwitchedTrackingProblem`), Proposition 1 tolerance-transfer (`isFlagToleranceTracking_frontRun_singleton_iff_greatRun`), offline block Hankel matrices (`offlineHankelMatrix`, bridge to `ioHankelMatrix`, LTI behavioral containment), thin-SVD initial flags (`svdInitialFlag`, `svdInitialFlag_last_eq_range`), orthonormal subspace and uniform ensemble predictors via `Matrix.pinv` (`subspacePredictorHorizon`, `flagSubspacePredictor`, `ensembleSubspacePredictor`), right-orthogonal and basis invariance (`subspacePredictorHorizon_mul_orthogonal`, `subspacePredictorHorizon_eq_of_span_eq`), least-squares optimality (`subspacePredictor_isLeastSquaresSol`), exact LTV recovery (`subspacePredictorHorizon_exact_ltv_of_lag`), ensemble Jensen bound (`cumulativePredictionError_ensemble_le`), and switched SISO ARX realization (`switchedARXSystem`, observability rank jump from `2` to `3`, horizon-8 behavioral dimension jump from `10` to `11`, exact pre-/post-switch prediction, and `switchedARXTrackingProblem_witness`).

### Reusable Manifold Modules (`PaperLib/Geometry/Riemannian/`)

- [`PaperLib/Geometry/Riemannian/GrassmannianExt.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Riemannian/Grassmannian.lean): Smooth `IsManifold` atlas and `O(p)`-invariant induced Riemannian metric on `Manifold.RealGrassmannian p r` via projector immersion.
- [`PaperLib/Geometry/Riemannian/FlagChart.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Riemannian/FlagChart.lean): Smooth manifold atlas on partial flags `Manifold.RealFlagManifold p q` parameterized by `FlagModel p q` graph charts and `projectorMatrix`.
- [`PaperLib/Geometry/Riemannian/FlagManifold.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Riemannian/FlagManifold.lean): Orthogonal slice projector immersion, induced `ContMDiff` Riemannian metric on `Manifold.RealFlagManifold p q`, and Riemannian isometry `singletonRiemannianIsometry p r` between `Manifold.RealGrassmannian p r` and `Manifold.RealFlagManifold p ![r]`.
