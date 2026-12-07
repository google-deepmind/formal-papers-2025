# Determination of Range Conditions for General Projection Pair Operators (`arxiv-2510.07480`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Richard Huber, Rolf Clackdoyle, Laurent Desbat
- **Source**: `Determination_Range_conditions.tex` (`arXiv:2510.07480v1`)
- **Umbrella module**: `Papers.arxiv_2510_07480` (`Papers/arxiv-2510.07480.lean`)

## Source & Attribution

- **Title**: *Determination of Range Conditions for General Projection Pair Operators*
- **Author(s)**: Richard Huber, Rolf Clackdoyle, Laurent Desbat
- **Copyright**: Copyright © 2025 Richard Huber, Rolf Clackdoyle, Laurent Desbat (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.07480 (`arXiv:2510.07480v1`); DOI: https://doi.org/10.1088/1361-6420/ae4c03
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

No theorem, proposition, lemma, or corollary statement in `Determination_Range_conditions.tex` required modification; every compiled mathematical claim holds under standard Lean axioms under its exact stated assumptions. Two minor calculation and orientation slips in proof and numerical-illustration prose were observed and faithfully handled:

1. **Missing factor of $1/2$ in proof calculation (Proof of Theorem 24, `Determination_Range_conditions.tex:1719`)**:
   Evaluating $G(r_1^*, \tilde{r}_1^*, r_2^*, \tilde{r}_2^*)$ at the counterexample quadruple $(\theta_0 + \frac{5\pi}{4}, \theta_0 + \frac{7\pi}{6}, \theta_0 + \pi, \theta_0 + \frac{5\pi}{6})$, the term $\frac{\cos(5\pi/6) - \cos(5\pi/4)}{\sin(-5\pi/12)} = \frac{-\sqrt{3}/2 + \sqrt{2}/2}{-(\sqrt{6} + \sqrt{2})/4}$ equals $\frac{2 + 3\sqrt{2} - 2\sqrt{3} - \sqrt{6}}{2}$, giving the exact closed form $\frac{-8 - \sqrt{2} + 4\sqrt{3} + \sqrt{6}}{2}\,\omega\,\|\Delta_\lambda\| \approx -0.01825\,\omega\,\|\Delta_\lambda\|$ (`Papers.arxiv_2510_07480.expFanbeamCrossDiff_counterexample` in `FanbeamAnalytic.lean`) rather than the unhalved $(-8 - \sqrt{2} + 4\sqrt{3} + \sqrt{6})\,\omega\,\|\Delta_\lambda\|$ printed on line 1719. Since $-8 - \sqrt{2} + 4\sqrt{3} + \sqrt{6} < 0$, strict nonvanishing (`Papers.arxiv_2510_07480.expFanbeamCrossDiff_counterexample_ne_zero`) and Theorem 24 (`Papers.arxiv_2510_07480.not_exists_projKernelPair_expFanbeamPair`) hold unchanged.

2. **Source-pair ordering vs. right half-plane orientation in numerical-experiment prose (Section 4.2, `Determination_Range_conditions.tex:1768`)**:
   For $\Omega = \{(x_0, x_1) \in (-35, 35)^2 \mid |x_1| < \frac{5}{12}(x_0 + 80),\ |x_0| < \frac{5}{12}(80 - x_1)\}$, listing the sources in the order $\lambda_1 = (0, 80)^T$, $\lambda_2 = (-80, 0)^T$ yields $\langle (x - \lambda_1)^\perp, \lambda_2 - \lambda_1 \rangle = -80\,(80 + x_0 - x_1) < 0$ across $\Omega$ (`Papers.arxiv_2510_07480.not_isFanbeamGeometry_spectExperimentOpens_swapped` in `SpectContrast.lean`), placing $\overline{\Omega}$ in the opposite open half-plane $H((-80, 0), (0, 80))$ so that `Papers.arxiv_2510_07480.isFanbeamGeometry_spectExperimentOpens` holds for $(\lambda_2, \lambda_1) = ((-80, 0), (0, 80))$. Because swapping the two single projections (`Papers.arxiv_2510_07480.ProjPairOperator.swap`) preserves curve independence, nonexistence of projection kernels, dense $L^2$ range, and uniform positive $L^2$ distance for one-sided nonnegative data, both $(\mathcal{F}_{(0, 80)}, \mathcal{F}_{(-80, 0)})$ and $(\mathcal{E}_{(0, 80), \omega}, \mathcal{E}_{(-80, 0), \omega})$ at $\omega = -0.154$ satisfy the full inconceivable-data separation (`Papers.arxiv_2510_07480.spect_inconceivable_data_contrast`). Furthermore, relative to the canonical branch cut $\theta_0 = 3\pi/4$ (`Papers.arxiv_2510_07480.fanbeamBaseAngle_spectSources`), the angle centered at $0$ for `spectSourceLeft = (-80, 0)` takes value $2\pi$ (`Papers.arxiv_2510_07480.two_pi_mem_spectFanbeamPair_second_rayDomain`), matching the profile `Papers.arxiv_2510_07480.spectSignalG2` on $|r - 2\pi| < \arctan(1/6)$ modulo $2\pi$.

## Module Overview

| Module | Scope & Key Results |
| :--- | :--- |
| `Defs.lean` | Core planar Jacobian determinants `planarJacDet` and `planarInvJacDet`, `MemLInfCompact`, `SingleProjectionOperator` (Definition 2), `ProjPairOperator`, `ProjPairLp2`, `IsProjKernelPair` (Definition 6), and `IsCurveIndependent` (Assumption 8). |
| `PlanarJacobian.lean` | $2 \times 2$ planar Jacobian determinant identities, null-set preservation, planar change-of-variables formulas, and ray-domain / ray-slice / inverse-map API. |
| `SingleProjection.lean` | $L^\infty_c(R)$ and $L^2(R)$ continuity bounds (Lemma 3), bundled `evalLinearMap` and `toLp2`, Fubini–Jacobian master identity `integral_eval_mul_eq`, and $L^1_{\mathrm{loc}}$ annihilator vanishing. |
| `ProjPairOperator.lean` | Bundled `ProjPairOperator.evalLinearMap` and `toLp2`, product Hilbert norm and inner-product identities, `IsProjKernelPair` API, isometric `swapLp2`, and range-condition necessity. |
| `IntersectionDiffeomorph.lean` | $\mathcal{C}^1$ ray-intersection diffeomorphism equivalence (Lemma 9), measure and a.e. transfer between $\Omega$ and $\Upsilon$, swap invariance, and connected separation (Lemma 11). |
| `KernelCondition.lean` | Main kernel condition characterization, common strict sign, and scalar uniqueness (Theorem 13), nonexistence of truncated projection kernels (Corollary 17), dense $L^2$ range (Theorem 18), and abstract inconceivable-data exclusion / positive $L^2$ distance bounds. |
| `FanbeamGeometry.lean` | Planar unit-circle and counterclockwise $\pi/2$-rotation calculus, shifted polar angle `shiftedArg`, `fanbeamSlitPlane`, and `fanbeamPartialHomeomorph`. |
| `FanbeamHalfPlane.lean` | Two-source half-plane geometry `fanbeamHalfPlane` and `IsFanbeamGeometry`, `fanbeamBaseAngle`, compactness margins, and ray-intersection map `fanbeamIntersectionMap`. |
| `FanbeamAnalytic.lean` | Quadruple ray-angle domain `fanbeamQuadDomain`, real-analytic cross-difference `expFanbeamCrossDiff`, exact counterexample `expFanbeamCrossDiff_counterexample`, and a.e. non-separability `not_ae_eq_zero_expFanbeamCrossDiff`. |
| `ClassicalParallel.lean` | Global `fanbeamTransform` and `expFanbeamTransform`, `parallelSingleProj`, agreement with `MeasureTheory.realRadonTransform`, and the unit-disk benchmark `unitBallOpens`. |
| `ClassicalGeometries.lean` | `fanbeamSingleProj` and `expFanbeamSingleProj` (Section 3.1 fanbeam Jacobian determinant) together with the right half-annulus benchmark `rightHalfAnnulusOpens`. |
| `MixedParallel.lean` | Two-angle parallel-beam zero-order Helgason–Ludwig consistency (`parallelPair`) and four-way mixed non-coincidence equivalence (Section 3.2). |
| `MixedParallelFanbeam.lean` | Mixed parallel–fanbeam operator `mixedParallelFanbeamPair`, curve independence, Hilbert-type kernel classification (Section 3.2), and positive/negative `unitBallOpens` witnesses. |
| `ExponentialFanbeam.lean` | Two-source `expFanbeamPair` and `fanbeamPair` (Assumption 23), nonexistence of projection kernels for $\omega \ne 0$ (Theorem 24), and dense $L^2$ range / $\delta$-approximation (Theorem 25). |
| `SpectContrast.lean` | Conventional fanbeam kernels, inconceivable-data separation (Section 4.2), right-half-plane disk witness `fanbeamBallOpens`, and SPECT numerical-experiment separation (Section 4.2). |
