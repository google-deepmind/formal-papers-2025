# Rough Isometry Between Gromov Hyperbolic Spaces and Unbounded Uniformization (`arXiv:2510.11114v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Vasudevarao Allu and Alan P Jose, *Rough isometry between Gromov
hyperbolic spaces and unbounded uniformization* (`arXiv:2510.11114v1`, `math.MG`), exported under
`namespace Papers.arxiv_2510_11114` via [`Papers/arxiv_2510_11114.lean`](Papers/arxiv_2510_11114/)
using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.

## Formalization Notes

The notes below record minor mathematical and typographical adjustments made when formalizing
Vasudevarao Allu and Alan P Jose, *Rough isometry between Gromov hyperbolic spaces and unbounded
uniformization* (`arXiv:2510.11114v1`), together with the corresponding machine-checked
counterexamples and repairs in `Papers.arxiv_2510_11114`.

### 1. Section 3, Lemmas 3.3(1) and 3.5(b) (`lines 452–457, 566–572`): Omitted non-completeness / $|\partial_\infty Y| \ge 2$ hypothesis

- **Location**: `Rough_isometry_between_Gromov_hyperbolic_spaces_and_unbounded_uniformizations.tex`,
  Section 3, Lemma 3.3 (lines 452–457) and Lemma 3.5(b) (lines 566–572); cf. Lemma 3.4
  (lines 518–524).
- **Printed statement**: Lemma 3.3(1) asserts that for every proper geodesic $\delta$-hyperbolic
  space $X$, basepoint $o \in X$, $\omega \in \partial_\infty X$, $\epsilon > 0$, and $x \in X$,
  $$\delta_\epsilon(x) \ge \frac{\rho_\epsilon(x)}{2\epsilon e^{10\epsilon\delta}},$$
  and Lemma 3.5(b) asserts that every geodesic segment $[x, y]$ in $Y$ with $d_Y(x, y) \le 4 + \lambda$
  is a uniform curve in $Y_\epsilon = (Y, d_\epsilon)$ without assuming $X_\epsilon$ (resp.
  $Y_\epsilon$) is non-complete (or $|\partial_\infty Y| \ge 2$).
- **Issue**: Both proofs pick a boundary point $\zeta \in \partial X_\epsilon = \overline{X}_\epsilon \setminus X_\epsilon$
  realizing $\delta_\epsilon(x) = d_\epsilon(x, \partial X_\epsilon)$. When $|\partial_\infty Y| = 1$,
  $Y_\epsilon$ can be complete, so $\partial Y_\epsilon = \emptyset$ and `Metric.infDist _ ∅ = 0`
  makes $\delta_\epsilon \equiv 0$, violating both Lemma 3.3(1) (since $\rho_\epsilon > 0$) and the
  double-cone inequality in Lemma 3.5(b) for any non-trivial segment $x \ne y$. Specifically, on the
  proper geodesic $0$-hyperbolic half-line $Y = [0, \infty)$ with $o = 0$, $\omega = +\infty$, and
  $\epsilon = 1$, we have $b_{+\infty, 0}(y) = -y$, $\rho_1(y) = e^y$, and
  $d_1(x, y) = |e^y - e^x|$, so $Y_1 \cong [1, \infty) \subset \mathbb{R}$ is complete.
- **Machine-checked counterexamples & repair**:
  - [`ConformalDistEstimates.lean`](Papers/arxiv_2510_11114/ConformalDistEstimates.lean) constructs the proper geodesic
    $0$-hyperbolic half-line `Papers.arxiv_2510_11114.HalfLine` (`isDeltaHyperbolic_halfLine`,
    `busemannFn_halfLineInfty`, `busemannDensity_halfLineInfty`), proves that its $\epsilon = 1$
    Busemann conformal deformation is complete
    (`Papers.arxiv_2510_11114.completeSpace_conformalDeformation_halfLine`) with vanishing
    completion boundary distance
    (`Papers.arxiv_2510_11114.boundaryDistCompletion_conformalDeformation_halfLine_eq_zero`), and
    refutes the literal Lemma 3.3(1) bound
    (`Papers.arxiv_2510_11114.not_le_boundaryDistCompletion_busemannDensity_halfLine`) and
    Lemma 3.5(b) (`Papers.arxiv_2510_11114.not_isUniformCurveInSpace_conformalDeformation_halfLine`).
  - [`KeyLemmas.lean`](Papers/arxiv_2510_11114/KeyLemmas.lean) and [`ConformalDistEstimates.lean`](Papers/arxiv_2510_11114/ConformalDistEstimates.lean)
    prove Lemma 3.3(1) (`Papers.arxiv_2510_11114.le_boundaryDistCompletion_busemannDensity`) and
    Lemma 3.5 (`Papers.arxiv_2510_11114.geodesicSegment_conformal_estimates`) under the sharp
    hypothesis `¬ CompleteSpace (ConformalDeformation (busemannDensity ...))` (which holds
    automatically whenever $|\partial_\infty X| \ge 2$ by
    `Papers.arxiv_2510_11114.not_completeSpace_conformalDeformation_of_ne_boundary`, and in
    Theorem 4.1 because uniformity of $X_\epsilon$ entails non-completeness by Definition 2.1 and
    transfers to $Y_\epsilon$ via
    `Papers.arxiv_2510_11114.not_completeSpace_conformalDeformation_of_quasiIsometry`).
  - Lemma 3.4 (`Papers.arxiv_2510_11114.boundaryDistCompletion_busemannDensity_roughIsometry`) is
    proved **unconditionally** at full paper strength without any non-completeness hypothesis: when
    $Y_\epsilon$ is complete, $X_\epsilon$ is also complete, so both boundary distances vanish
    identically (`Papers.arxiv_2510_11114.boundaryDistCompletion_eq_zero_of_completeSpace`).

### 2. Section 4, Theorem 4.1 proof (`lines 736, 748–756`): Step size $q = L / N \le 2$ vs. $q \le 1$ ($2 + 2\lambda$ vs. $1 + 2\lambda$)

- **Location**: `Rough_isometry_between_Gromov_hyperbolic_spaces_and_unbounded_uniformizations.tex`,
  Section 4, lines 736 and 748–756.
- **Printed statement**: With $L = l(\gamma) \ge 1$, $N \in \mathbb{N}$ satisfying $N \le L < N + 1$,
  and $q = L / N$, the proof writes $d_X(b_i, b_{i+1}) \le q \le 1$,
  $d_Y(\phi^{-1}(b_i), \phi^{-1}(b_{i+1})) \le 1 + \lambda$, and
  $$d_Y(x, \phi^{-1}(b_1)) \le 1 + 2\lambda, \qquad d_Y(y, \phi^{-1}(b_{N-1})) \le 2\lambda + 1.$$
- **Issue**: When $N = \lfloor L \rfloor \ge 1$ and $L \notin \mathbb{N}$ (for instance $L = 3/2$,
  $N = 1$), the ratio $q = L / N$ satisfies $1 < q < 1 + 1/N \le 2$, not $q \le 1$. Consequently,
  $d_X(b_i, b_{i+1}) \le q < 2$, $d_Y(\phi^{-1}(b_i), \phi^{-1}(b_{i+1})) \le 2 + \lambda$, and the
  endpoint distances satisfy $d_Y(x, \phi^{-1}(b_1)) \le 2 + 2\lambda$ and
  $d_Y(y, \phi^{-1}(b_{N-1})) \le 2 + 2\lambda$ (still bounded by $4 + \lambda'$ for Lemma 3.5).
- **Repair in Lean**: In [`MainTheorem.lean`](Papers/arxiv_2510_11114/MainTheorem.lean)
  (`Papers.arxiv_2510_11114.roughIsometry_preserves_isUniformMetricSpace` and
  `Papers.arxiv_2510_11114.roughIsometry_isUniformMetricSpace_iff`), we bound $q \le 2$ and use
  the uniform step threshold $2 + 2\lambda'$ across all steps $0 \le i \le N - 1$, proving Theorem 4.1
  and the Abstract's bidirectional simultaneous-uniformity equivalence at full strength.

### 3. Section 5 (`lines 825, 832–834`): Rough-similarity scaling factor and conformal metric homothety on the rescaled upper half-plane

- **Location**: `Rough_isometry_between_Gromov_hyperbolic_spaces_and_unbounded_uniformizations.tex`,
  Section 5, lines 825 and 832–834.
- **Printed statement**: Line 825 announces a rough similarity $\phi : Y \to X$ such that $X_\epsilon$
  is uniform while $Y_\epsilon$ is not. Lines 829–834 then let $X = (\mathbb{H}, d_h)$ and
  $Y = (X, \frac{\epsilon_0}{\epsilon} d_h)$ ($\epsilon_0 \in (0, 1]$, $\epsilon \ge 2$), state that
  the identity map $\mathrm{id} : Y \to X$ is an $(\frac{\epsilon_0}{\epsilon}, 0)$-rough similarity,
  and write $Y_\epsilon = X_{\epsilon_0}$.
- **Issues**:
  1. *Inverted scaling factor & role swap*: Since $d_Y = \frac{\epsilon_0}{\epsilon} d_h$, the
     identity $\mathrm{id} : Y \to X$ satisfies $d_X(z, w) = \frac{\epsilon}{\epsilon_0} d_Y(z, w)$,
     so $\mathrm{id} : Y \to X$ is an $(\frac{\epsilon}{\epsilon_0}, 0)$-rough similarity (not
     $(\frac{\epsilon_0}{\epsilon}, 0)$ whenever $\epsilon \ne \epsilon_0$); conversely,
     $\mathrm{id} : (\mathbb{H}, d_h) \to (\mathbb{H}, \frac{\epsilon_0}{\epsilon} d_h)$ is an
     $(\frac{\epsilon_0}{\epsilon}, 0)$-rough similarity matching line 825's direction $Y \to X$ once
     $Y = (\mathbb{H}, d_h)$ and $X = (\mathbb{H}, \frac{\epsilon_0}{\epsilon} d_h)$.
  2. *Conformal homothety vs. literal metric equality*: Scaling the hyperbolic distance by
     $c^{-1} = \frac{\epsilon_0}{\epsilon}$ scales the Busemann function by $\frac{\epsilon_0}{\epsilon}$:
     $$b_{\infty, i}^{(Y)}(z) = -\frac{\epsilon_0}{\epsilon}\log(\operatorname{Im} z), \qquad
       \rho_{Y, \epsilon}(z) = e^{-\epsilon b_{\infty, i}^{(Y)}(z)} = (\operatorname{Im} z)^{\epsilon_0} = \rho_{X, \epsilon_0}(z).$$
     However, integrating $\rho_{Y, \epsilon}$ with respect to the scaled arclength element
     $ds_Y = \frac{\epsilon_0}{\epsilon}\,ds_h$ introduces an extra factor $\frac{\epsilon_0}{\epsilon}$:
     $$d_{Y_\epsilon}(z, w) = \frac{\epsilon_0}{\epsilon}\,d_{X_{\epsilon_0}}(z, w),$$
     which is homothetic (with ratio $\frac{\epsilon_0}{\epsilon} \ne 1$ for $\epsilon \ne \epsilon_0$)
     rather than literally equal to $d_{X_{\epsilon_0}}(z, w)$. Because metric homothety preserves
     $A$-uniformity with the identical constant $A$, $Y_\epsilon$ is still uniform and the Section 5
     counterexample to rough-similarity invariance of uniformity remains valid.
- **Machine-checked counterexamples & repair**:
  - [`UpperHalfPlaneBusemann.lean`](Papers/arxiv_2510_11114/UpperHalfPlaneBusemann.lean) proves the genuine Busemann function
    `Papers.arxiv_2510_11114.RescaledUpperHalfPlane.busemannFn_infty` and genuine Busemann density
    `Papers.arxiv_2510_11114.RescaledUpperHalfPlane.busemannDensity_infty` of
    `RescaledUpperHalfPlane c` ($d_c = c^{-1} d_{\mathbb{H}}$), the exact conformal homothety
    `Papers.arxiv_2510_11114.RescaledUpperHalfPlane.conformalDist_busemannDensity_eq`
    ($d_{c, \epsilon} = c^{-1} d_{\mathbb{H}, \epsilon / c}$), and the exact $A$-uniformity
    equivalence
    `Papers.arxiv_2510_11114.RescaledUpperHalfPlane.isUniformMetricSpace_conformalDeformation_iff`,
    together with the counterexamples
    `Papers.arxiv_2510_11114.RescaledUpperHalfPlane.not_isRoughSimilarity_toUpperHalfPlane_inv`
    and
    `Papers.arxiv_2510_11114.RescaledUpperHalfPlane.conformalDist_busemannDensity_ne_upperHalfPlane`
    for $\epsilon \ne \epsilon_0$.
  - [`EuclideanUniformity.lean`](Papers/arxiv_2510_11114/EuclideanUniformity.lean) proves $d_1(z, w) = |z - w|$
    (`Papers.arxiv_2510_11114.conformalDist_upperHalfPlane_one`), $3$-uniformity of the
    $\epsilon = 1$ deformation of `UpperHalfPlane`
    (`Papers.arxiv_2510_11114.isUniformMetricSpace_upperHalfPlane_one`), and $3$-uniformity of the
    genuine $\epsilon = 2$ Busemann conformal deformation of `RescaledUpperHalfPlane 2`
    (`Papers.arxiv_2510_11114.isUniformMetricSpace_rescaledUpperHalfPlane_two`).
  - [`RoughSimilarityCounterexample.lean`](Papers/arxiv_2510_11114/RoughSimilarityCounterexample.lean) combines these with
    `Papers.arxiv_2510_11114.not_isUniformMetricSpace_upperHalfPlane_two` to prove the complete
    Section 5 counterexample
    `Papers.arxiv_2510_11114.roughSimilarity_not_preserves_isUniformMetricSpace`.

### 4. Section 5 (`lines 843, 867`): Imaginary-part exponent $\pm R$ vs. $\pm 2R$ in $z_R, w_R$ and omitted factor $A$ in line 867

- **Location**: `Rough_isometry_between_Gromov_hyperbolic_spaces_and_unbounded_uniformizations.tex`,
  Section 5, lines 841–848 and 867–883.
- **Printed statements**:
  1. Line 843 prints the two points on the Euclidean unit semicircle $|z| = 1$ in $\mathbb{H}$ at
     hyperbolic distance $R$ from $i$ as
     $$z_R = \left(\frac{e^{2R} - 1}{e^{2R} + 1},\, \frac{2e^{2R}}{e^{2R} + 1}\right), \qquad
       w_R = \left(\frac{e^{-2R} - 1}{e^{-2R} + 1},\, \frac{2e^{-2R}}{e^{-2R} + 1}\right).$$
  2. Line 867 prints the displayed double-cone inequality
     $\min\{l_2(\gamma_R[z_R, z_0]), l_2(\gamma_R[z_0, w_R])\} \le \delta_2(z_0) \le h^2 / 2$,
     omitting the uniformity constant $A$, before restoring $A$ at line 883 in
     $\frac{1}{2}(y_R^2 - h^2) \le \frac{A}{2} h^2$.
- **Issues**:
  1. Along the unit semicircle $(\tanh R, \operatorname{sech} R) = \left(\frac{e^{2R} - 1}{e^{2R} + 1}, \frac{2e^R}{e^{2R} + 1}\right)$,
     the imaginary part has numerator $2e^{\pm R}$, not $2e^{\pm 2R}$: with $2e^{2R}$,
     $|z_R^{\mathrm{lit}}|^2 \ne 1$ for all $R \ne 0$ and $d_{\mathbb{H}}(z_R^{\mathrm{lit}}, i) \ne R$
     for all $R \ge 1$.
  2. In line 867, Definition 2.1 gives $\min\{\dots\} \le A\,\delta_2(z_0) \le \frac{A}{2} h^2$, matching line 883.
- **Machine-checked counterexamples & repair**: [`RoughSimilarityCounterexample.lean`](Papers/arxiv_2510_11114/RoughSimilarityCounterexample.lean)
  defines `Papers.arxiv_2510_11114.literalPointZ`, proves
  `Papers.arxiv_2510_11114.literalPointZ_not_on_unit_circle` and
  `Papers.arxiv_2510_11114.dist_literalPointZ_I_ne`, defines the corrected unit-semicircle points
  `Papers.arxiv_2510_11114.counterexampleZ` and `Papers.arxiv_2510_11114.counterexampleW`, proves
  `Papers.arxiv_2510_11114.dist_counterexampleZ_I`,
  `Papers.arxiv_2510_11114.dist_counterexampleW_I`, and
  `Papers.arxiv_2510_11114.conformalDist_counterexampleZ_counterexampleW_le`, and proves
  `Papers.arxiv_2510_11114.not_isUniformMetricSpace_upperHalfPlane_two` using the line 883 bound
  $(A / 2) h^2$.

## Source & Attribution

- **Title**: *Rough isometry between Gromov hyperbolic spaces and unbounded uniformization*
- **Author(s)**: Vasudevarao Allu, Alan P Jose
- **Copyright**: Copyright © 2025 Vasudevarao Allu, Alan P Jose (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.11114 (`arXiv:2510.11114v1`); arXiv `math.MG` (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (with mathematical notes and adjustments documented in [Formalization Notes](#formalization-notes)). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Architecture

The formalization builds directly on canonical `PaperLib`, `TauCeti`, and `Mathlib` metric,
Gromov hyperbolic, Gromov boundary, quasi-isometry, length-space, and completion carriers
(`Metric.IsDeltaHyperbolic`, `Metric.IsGromovHyperbolic`, `Metric.GromovBoundary`,
`Metric.IsQuasiIsometry`, `Metric.IsRoughIsometry`, `Metric.IsRoughSimilarity`,
`Metric.IsUniformDomain`, `Metric.IsUniformCurve`, `UpperHalfPlane`, `TauCeti.IsLengthSpace`,
`TauCeti.IsGeodesicSpace`, `TauCeti.IsGeodesicSegment`, `UniformSpace.Completion`):

1. [`CurvesAndUniform.lean`](Papers/arxiv_2510_11114/CurvesAndUniform.lean): rectifiable curves via `eVariationOn`, curve
   length, arclength parametrization and reparametrization (`exists_arclengthReparam`), metric
   completion boundary $\partial X = \overline{X} \setminus \iota(X)$ (`metricBoundary`,
   `boundaryDistCompletion`), and unbounded uniform metric spaces (`IsUniformMetricSpace`,
   Definition 2.1) together with the equivalence to `Metric.IsUniformDomain`.
2. [`BusemannAndStarlike.lean`](Papers/arxiv_2510_11114/BusemannAndStarlike.lean): Gromov boundary basepoint change
   (`boundaryChangeBasepoint`), point-boundary and boundary-boundary Gromov products
   (`pointBoundaryGromovProduct`, `infBoundaryGromovProduct`, Lemma 2.1
   `vaisala_gromovProduct_sandwich`), Busemann functions (`busemannFn`,
   Eqs. (2.3), (2.4), and (2.5)),
   bidirectional geodesic lines joining distinct boundary points (`exists_geodesicLineJoining_of_ne`),
   rough starlikeness and its rough-isometry transfer (`IsRoughlyStarlike`,
   `IsRoughlyStarlike.of_roughIsometry`), rough-isometry and rough-similarity boundary maps
   (`mapGromovBoundary`, `mapGromovBoundaryRoughSimilarity`, Remark 2.3), and Busemann distortion
   under rough isometries (Lemma 3.1 `abs_busemannFn_sub_map_le`).
3. [`ConformalDeformation.lean`](Papers/arxiv_2510_11114/ConformalDeformation.lean): Busemann conformal density
   $\rho_\epsilon(x) = e^{-\epsilon b_{\xi, o}(x)}$ (`busemannDensity`), Harnack inequality
   (`IsHarnackDensity`, `busemannDensity_ratio_bounds`, `isHarnackDensity_busemannDensity`), path
   integral $l_\rho$ (`pathIntegral`), conformal deformation metric space
   $X_\epsilon = (X, d_\epsilon)$ (`ConformalDeformation`, locally compact length/geodesic space),
   and Harnack integral discretization (Lemma 2.2 `pathIntegral_harnack_discretize`, Remark 2.1
   `rayIntegral_tsum_harnack_discretize`).
4. [`KeyLemmas.lean`](Papers/arxiv_2510_11114/KeyLemmas.lean): discretization of conformal path integrals along rough
   isometries (Lemma 3.2 `pathIntegral_busemannDensity_roughIsometry_discretize`), non-completeness
   of $X_\epsilon$ when $|\partial_\infty X| \ge 2$
   (`not_completeSpace_conformalDeformation_of_ne_boundary`), and rough-starlikeness
   boundary-distance sandwich (Lemma 3.3 `le_boundaryDistCompletion_busemannDensity`,
   `boundaryDistCompletion_busemannDensity_le_of_isRoughlyStarlike`).
5. [`ConformalDistEstimates.lean`](Papers/arxiv_2510_11114/ConformalDistEstimates.lean): unconditional rough-isometry
   comparison of metric boundary distances (Lemma 3.4
   `boundaryDistCompletion_busemannDensity_roughIsometry`), short-geodesic conformal length/distance
   estimates and uniform curves (Lemma 3.5 `geodesicSegment_conformal_estimates`), large-scale
   bilipschitz equivalence of conformal distances (Lemma 3.6
   `conformalDist_busemannDensity_roughIsometry`), and half-line $[0, \infty)$ counterexamples
   (`HalfLine`, `completeSpace_conformalDeformation_halfLine`,
   `not_le_boundaryDistCompletion_busemannDensity_halfLine`,
   `not_isUniformCurveInSpace_conformalDeformation_halfLine`) witnessing the necessity of
   non-completeness in Lemmas 3.3(1) and 3.5(b).
6. [`PiecewiseGeodesic.lean`](Papers/arxiv_2510_11114/PiecewiseGeodesic.lean): uniform $N$-segment piecewise-geodesic
   concatenation on $[0, 1]$ (`piecewiseGeodesic`) and non-completeness transfer under rough
   isometries (`not_completeSpace_conformalDeformation_of_quasiIsometry`).
7. [`MainTheorem.lean`](Papers/arxiv_2510_11114/MainTheorem.lean): bidirectional rough-starlikeness equivalence
   (`roughIsometry_isRoughlyStarlike_iff`, Section 4), main uniformization
   invariance theorem under rough isometries (Theorem 4.1
   `roughIsometry_preserves_isUniformMetricSpace`), bidirectional simultaneous-uniformity
   equivalence (`roughIsometry_isUniformMetricSpace_iff`, Abstract), and concrete non-vacuity
   instantiation on $\mathbb{R}$ at $\epsilon = 1$ (`isRoughlyStarlike_real_posInfReal`,
   `isUniformMetricSpace_conformalDeformation_real_one`).
8. [`UpperHalfPlaneBusemann.lean`](Papers/arxiv_2510_11114/UpperHalfPlaneBusemann.lean): explicit hyperbolic geodesics in
   `UpperHalfPlane`, Busemann function and rough starlikeness at $\infty$
   (`busemannFn_upperHalfPlaneInfty`, `busemannDensity_upperHalfPlaneInfty`,
   `isRoughlyStarlike_upperHalfPlaneInfty`), hyperbolic circle length formula
   (`integral_sinh_div_cosh_sub_sinh_cos_eq_upperHalfPlaneCircleLength`), genuine Busemann function,
   conformal homothety, and uniformity equivalence on rescaled $c$-hyperbolic upper half-planes
   (`RescaledUpperHalfPlane`, `RescaledUpperHalfPlane.busemannFn_infty`,
   `RescaledUpperHalfPlane.busemannDensity_infty`,
   `RescaledUpperHalfPlane.conformalDist_busemannDensity_eq`,
   `RescaledUpperHalfPlane.isUniformMetricSpace_conformalDeformation_iff`), and Section 5 scaling
   counterexamples (`RescaledUpperHalfPlane.not_isRoughSimilarity_toUpperHalfPlane_inv`,
   `RescaledUpperHalfPlane.conformalDist_busemannDensity_ne_upperHalfPlane`).
9. [`EuclideanUniformity.lean`](Papers/arxiv_2510_11114/EuclideanUniformity.lean): Euclidean identification
   (`conformalDist_upperHalfPlane_one`), boundary distance bound
   (`im_le_boundaryDistCompletion_upperHalfPlane_one`), and $3$-uniformity of the $\epsilon = 1$
   Busemann conformal deformation of `UpperHalfPlane` (`isUniformMetricSpace_upperHalfPlane_one`)
   and of the genuine $\epsilon = 2$ Busemann conformal deformation of `RescaledUpperHalfPlane 2`
   (`isUniformMetricSpace_rescaledUpperHalfPlane_two`).
10. [`RoughSimilarityCounterexample.lean`](Papers/arxiv_2510_11114/RoughSimilarityCounterexample.lean): Section 5
    counterexample, proving that for every $A \in \mathbb{R}$, the
    $\epsilon = 2$ Busemann conformal deformation of `UpperHalfPlane` fails to be an $A$-uniform
    metric space (`not_isUniformMetricSpace_upperHalfPlane_two`), together with the combined
    rough-similarity counterexample refuting Theorem 4.1 for rough similarities
    (`roughSimilarity_not_preserves_isUniformMetricSpace`).

## Source Correspondence

| Source Reference (`arXiv:2510.11114v1`) | Lean Declaration | Module | Status | Fidelity | Hypotheses & Signatures | Notes / Deviations |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Definition 2.1 | `IsUniformMetricSpace`, `IsUniformMetricSpace.isUniformDomain` | `CurvesAndUniform.lean` | Proved | Exact | Non-complete locally compact metric space with $A$-uniform curves on `UniformSpace.Completion` boundary | Matches `Metric.IsUniformDomain` on proper metric spaces |
| Lemma 2.1 | `vaisala_gromovProduct_sandwich` | `BusemannAndStarlike.lean` | Proved | Exact | $\delta$-hyperbolic space $X$, $x, y \in X$, $\xi \in \partial_\infty X$, Gromov sequences $x_i \to \xi$ | Sandwich $(x \mid y)_o - 2\delta \le \liminf (x \mid x_i)_o \le \limsup (x \mid x_i)_o \le (x \mid y)_o + 2\delta$ |
| Eqs. (2.3), (2.4), (2.5) | `abs_busemannFn_sub_dist_sub_le`, `abs_busemannFn_sub_le_add_ten_delta`, `abs_busemannFn_changeBasepoint_le` | `BusemannAndStarlike.lean` | Proved | Exact | $\delta$-hyperbolic space $X$, basepoints $o, o'$, $\xi \in \partial_\infty X$ | Asymptotic distance difference, coarse $2(x \mid y)_\xi$ bound, and basepoint change |
| Eqs. (2.6), (2.7), (2.8) | `busemannDensity`, `IsHarnackDensity`, `busemannDensity_ratio_bounds`, `isHarnackDensity_busemannDensity` | `ConformalDeformation.lean` | Proved | Exact | $\rho_\epsilon(x) = e^{-\epsilon b_{\xi, o}(x)}$, $\epsilon \ge 0$, $d(x, y) \le 1$ | Harnack constant $C = e^{10\epsilon\delta + \epsilon}$ |
| Lemma 2.2 & Remark 2.1 | `pathIntegral_harnack_discretize`, `pathIntegral_harnack_short`, `rayIntegral_tsum_harnack_discretize` | `ConformalDeformation.lean` | Proved | Exact | Continuous Harnack density $\rho$, arclength curve / geodesic ray $\gamma$ | Unit-interval discretization and infinite ray discretization |
| Remark 2.3 & Lemma 3.1 | `mapGromovBoundary`, `mapGromovBoundaryRoughSimilarity`, `abs_busemannFn_sub_map_le` | `BusemannAndStarlike.lean` | Proved | Exact | $(1, \lambda)$-quasi-isometry (and rough similarity) $f : Y \to X$ between Gromov hyperbolic spaces | Induced boundary maps $\partial_\infty Y \to \partial_\infty X$ and $|b_{\omega, o}(x) - b_{\phi(\omega), \phi(o)}(\phi(x))| \le 5\lambda$ |
| Lemma 3.2 | `pathIntegral_busemannDensity_roughIsometry_discretize` | `KeyLemmas.lean` | Proved | Exact | $(1, \lambda)$-quasi-isometry $\phi : Y \to X$, arclength curve $\gamma$ of length $L \ge 1$, $N = \lfloor L \rfloor$ | Discretizes $\int_\gamma \rho_\epsilon^Y\,ds$ via $\sum_{i=0}^{N-1} \rho_\epsilon^X(\phi(\gamma(iq)))$ |
| Lemma 3.3 | `le_boundaryDistCompletion_busemannDensity`, `boundaryDistCompletion_busemannDensity_le_of_isRoughlyStarlike`, `not_le_boundaryDistCompletion_busemannDensity_halfLine` | `KeyLemmas.lean`, `ConformalDistEstimates.lean` | Proved | Repaired (`¬ CompleteSpace` in (1)) | Proper geodesic $\delta$-hyperbolic $X$, $K$-roughly starlike w.r.t. $\omega$, $\epsilon > 0$, $X_\epsilon$ non-complete for (1) | Upper bound unconditional; lower bound requires $X_\epsilon$ non-complete (half-line counterexample in [Formalization Notes](#formalization-notes)) |
| Lemma 3.4 | `boundaryDistCompletion_busemannDensity_roughIsometry` | `ConformalDistEstimates.lean` | Proved | Exact | Proper geodesic Gromov hyperbolic $X, Y$, rough isometry $\phi : Y \to X$, $Y$ $K_Y$- and $X$ $K_X$-roughly starlike, $\epsilon > 0$ | Unconditional two-sided comparison $\delta_\epsilon(y) \asymp \delta_\epsilon(\phi(y))$ for all $y \in Y$ |
| Lemma 3.5 | `geodesicSegment_conformal_estimates`, `not_isUniformCurveInSpace_conformalDeformation_halfLine` | `ConformalDistEstimates.lean` | Proved | Repaired (`¬ CompleteSpace` in (b)) | $d_Y(x, y) \le 4 + \lambda$, geodesic segment $\gamma$ joining $x, y$, $Y_\epsilon$ non-complete | $l_\epsilon(\gamma) \asymp d_\epsilon(x, y) \asymp \rho_\epsilon^Y(x) d_Y(x, y)$ and $\gamma$ is uniform in $Y_\epsilon$ (half-line counterexample in [Formalization Notes](#formalization-notes)) |
| Lemma 3.6 | `conformalDist_busemannDensity_roughIsometry` | `ConformalDistEstimates.lean` | Proved | Exact | $x, y \in Y$ with $d_Y(x, y) \ge 2 + \lambda$ | Large-scale bilipschitz comparability $d_\epsilon(x, y) \asymp d_\epsilon(\phi(x), \phi(y))$ |
| Section 4 | `IsRoughlyStarlike.of_roughIsometry`, `roughIsometry_isRoughlyStarlike_iff` | `BusemannAndStarlike.lean`, `MainTheorem.lean` | Proved | Exact | Proper geodesic Gromov hyperbolic $X, Y$, rough isometry $\phi : Y \to X$, $\omega \in \partial_\infty Y$ | Bidirectional equivalence of rough starlikeness with respect to $\omega$ and $\phi(\omega)$ |
| Theorem 4.1 & Abstract | `roughIsometry_preserves_isUniformMetricSpace`, `roughIsometry_isUniformMetricSpace_iff` | `MainTheorem.lean` | Proved | Repaired ($2 + 2\lambda$) | Proper geodesic Gromov hyperbolic $X, Y$, rough isometry $\phi : Y \to X$, rough starlikeness, $\epsilon > 0$ | Unbounded uniformity invariance and bidirectional simultaneous-uniformity equivalence (see [Formalization Notes](#formalization-notes)) |
| Section 5 | `RescaledUpperHalfPlane.busemannDensity_infty`, `RescaledUpperHalfPlane.conformalDist_busemannDensity_eq`, `isUniformMetricSpace_upperHalfPlane_one`, `isUniformMetricSpace_rescaledUpperHalfPlane_two`, `not_isUniformMetricSpace_upperHalfPlane_two`, `roughSimilarity_not_preserves_isUniformMetricSpace` | `UpperHalfPlaneBusemann.lean`, `EuclideanUniformity.lean`, `RoughSimilarityCounterexample.lean` | Proved | Repaired (homothety & $\pm R$ exponent) | `UpperHalfPlane` $Y$ and `RescaledUpperHalfPlane 2` $X$ at $\epsilon = 2$ via $(\frac{1}{2}, 0)$-rough similarity $\phi : Y \to X$ | Genuine `busemannDensity` on `RescaledUpperHalfPlane 2` is $3$-uniform while $Y_2$ is not $A'$-uniform for any $A'$ (see [Formalization Notes](#formalization-notes)) |

## Non-Vacuity & Notes

- **Non-vacuity**: `isRoughlyStarlike_real_posInfReal` and `isUniformMetricSpace_conformalDeformation_real_one` in [`MainTheorem.lean`](Papers/arxiv_2510_11114/MainTheorem.lean) instantiate every hypothesis of `roughIsometry_preserves_isUniformMetricSpace` on $\mathbb{R}$ at $\epsilon = 1$ and $\omega = +\infty$, proving that $\mathbb{R}$ is $0$-roughly starlike and its conformal deformation $(\mathbb{R}, e^x\,dx)$ is a non-complete $2$-uniform metric space; `isUniformMetricSpace_upperHalfPlane_one` and `isUniformMetricSpace_rescaledUpperHalfPlane_two` in [`EuclideanUniformity.lean`](Papers/arxiv_2510_11114/EuclideanUniformity.lean) provide 2-dimensional hyperbolic instantiations.
- **Formalization Adjustments**: Four source discrepancies (Section 3 half-line non-completeness in Lemmas 3.3(1) and 3.5(b), Section 4 step bound $2 + 2\lambda$, Section 5 rough-similarity scaling factor and conformal homothety $d_{Y_\epsilon} = (\epsilon_0 / \epsilon) d_{X_{\epsilon_0}}$, and Section 5 unit-semicircle exponent $\pm R$ and line 867 factor $A$) are documented with machine-checked Lean counterexamples and repairs in [Formalization Notes](#formalization-notes).
