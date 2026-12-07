# Visualization of Curvature on Curve and Surface by Tangential Angle Parametrization (`arXiv:2508.13708`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory and worked analytical examples of tangential-angle parametrization for planar curves, curves in Euclidean $n$-space, and surfaces of revolution from:

- **Paper**: Yutaro Kabata, Shigeki Matsutani, and Yuta Ogata, *Visualization of curvature on curve and surface by tangential angle parametrization*, `arXiv:2508.13708` (submitted 2025-08-19), https://arxiv.org/abs/2508.13708.

## Formalization Notes

All items below refer to the compiled LaTeX source of Yutaro Kabata, Shigeki Matsutani, and Yuta Ogata, *Visualization of curvature on curve and surface by tangential angle parametrization*, `arXiv:2508.13708` (submitted 2025-08-19).

### 1. Section 2, Lemma 2.4 (`lem:thetaconst`): Sign of Reconstructed Curvature for Negative $\kappa$

- **Source location**: Section 2, Lemma 2.4, `arXiv:2508.13708`.
- **Compiled statement**: Given a nonzero function $\kappa : J \to \mathbb{R}$ and $c \in J$, the curve
  $$\gamma(\theta) = \int_c^\theta \frac{1}{\kappa(u)}(\cos u, \sin u)\,du$$
  has curvature $\kappa$.
- **Note**: Under the paper's standing $C^\infty$ and nonvanishing assumptions, when $\kappa(\theta) < 0$ the velocity vector $\gamma'(\theta) = \kappa(\theta)^{-1}(\cos\theta, \sin\theta)$ has positive norm $|\kappa(\theta)|^{-1} = -\kappa(\theta)^{-1}$ and points in the direction $-(\cos\theta, \sin\theta) = (\cos(\theta+\pi), \sin(\theta+\pi))$. Consequently, the signed curvature of $\gamma$ at $\theta$ is
  $$\frac{\det(\gamma'(\theta), \gamma''(\theta))}{\|\gamma'(\theta)\|^3} = \frac{\kappa(\theta)^{-2}}{|\kappa(\theta)|^{-3}} = |\kappa(\theta)| = -\kappa(\theta) \neq \kappa(\theta),$$
  and its unsigned curvature is likewise $|\kappa(\theta)| \neq \kappa(\theta)$. For instance, taking $J = \mathbb{R}$, $c = 0$, and the constant smooth function $\kappa(\theta) = -1$ yields $\gamma(\theta) = (-\sin\theta, \cos\theta - 1)$, which has signed and unsigned curvature $+1 \neq -1$. (In the proof of Theorem 2.5, $\gamma \circ s(\theta)$ still agrees with $\int_c^\theta \frac{1}{\kappa(u)}(\cos u, \sin u)\,du$ up to a direct planar rigid motion even when $\kappa < 0$, because both $ds/d\theta = \kappa(s)^{-1}$ and the unit tangent direction reverse sign simultaneously.)
- **Lean counterexample**: `Papers.arxiv_2508_13708.erratum_lemma24_constant_neg_one` in [SurfaceOfRevolution.lean](Papers/arxiv_2508_13708/SurfaceOfRevolution.lean).
- **Amended statements**: `Papers.arxiv_2508_13708.planarSignedCurvature_angleConstructedCurve_eq_abs` (proving signed curvature equals $|\kappa(\theta)|$ for any nonzero $C^1$ function $\kappa$) and `Papers.arxiv_2508_13708.planarSignedCurvature_angleConstructedCurve` (proving signed curvature equals $\kappa(\theta)$ when $0 < \kappa$ on $K$) in [TangentialAngle.lean](Papers/arxiv_2508_13708/TangentialAngle.lean).

### 2. Section 2, Example 2.9 (`ex:curvewithvertex`) & Section 3, Example 3.4: Explicit Curve Formula for $\kappa(s) = 1 + s^2$

- **Source location**: Section 2, Example 2.9 and Section 3, Example 3.4, `arXiv:2508.13708`.
- **Compiled statement**: Starting from $\kappa(s) = 1 + s^2$ and $\theta(s) = \int_0^s \kappa(u)\,du = s + \frac{1}{3}s^3$, Example 2.9 states that Lemma 2.4 constructs the curve
  $$\tilde{\gamma}(\theta) = -\frac{\sqrt[3]{2}\left(\sqrt{9\theta^2 + 4} - 3\theta\right)^{2/3} - 2}{2^{2/3}\sqrt[3]{\sqrt{9\theta^2 + 4} - 3\theta}}(\cos\theta, \sin\theta),$$
  and Example 3.4 writes the shifted profile curve $\theta \mapsto r(\theta)(\cos\theta + 2, \sin\theta)$ with the same prefactor $r(\theta)$.
- **Note**: The radial prefactor $r(\theta)$ is the Cardano solution to $r(\theta) + \frac{1}{3}r(\theta)^3 = \theta$, i.e., the inverse arc-length function $s(\theta)$ itself, rather than the integral $\int_0^\theta \frac{1}{\kappa(s(u))}(\cos u, \sin u)\,du = \int_0^\theta (\cos u, \sin u)\,ds(u)$ (which differs from $s(\theta)(\cos\theta, \sin\theta)$ by $-\int_0^\theta s(u)(-\sin u, \cos u)\,du$). At $\theta = 0$, $r(0) = 0$, $r'(0) = 1$, and $r''(0) = 0$, so $\tilde{\gamma}'(0) = (1, 0)$ and $\tilde{\gamma}''(0) = (0, 2)$, yielding signed curvature $2$ at $\theta = 0$ rather than $\kappa(0) = 1 + 0^2 = 1$. Likewise, multiplying $(\cos\theta + 2, \sin\theta)$ by $r(\theta)$ in Example 3.4 evaluates to $(0, 0)$ at $\theta = 0$ (meeting the axis of revolution) and has planar signed curvature $2/9 \neq 1$ at $\theta = 0$, whereas the true shifted unit-speed profile with curvature $\kappa(s) = 1 + s^2$ is $\gamma_{\mathrm{sh}}(s) = (\int_0^s \cos(t + t^3/3)\,dt + 2, \int_0^s \sin(t + t^3/3)\,dt)$ with inverse arc-length parameter $s(\theta) = r(\theta)$.
- **Lean counterexamples**: `Papers.arxiv_2508_13708.erratum_example27_cardano_formula_curvature` in [SurfaceOfRevolution.lean](Papers/arxiv_2508_13708/SurfaceOfRevolution.lean) and `Papers.arxiv_2508_13708.erratum_section3_example2_formula` in [ExamplesAndErrata.lean](Papers/arxiv_2508_13708/ExamplesAndErrata.lean).
- **Amended statements**: `Papers.arxiv_2508_13708.angleConstructedCurve_one_add_sq_vertex` in [TangentialAngle.lean](Papers/arxiv_2508_13708/TangentialAngle.lean) (for the angle-reconstructed curve with curvature $1 + \theta^2$), and `Papers.arxiv_2508_13708.shiftedCubicSpiral`, `Papers.arxiv_2508_13708.planarSignedCurvature_shiftedCubicSpiral`, `Papers.arxiv_2508_13708.one_le_shiftedCubicSpiral_fst`, `Papers.arxiv_2508_13708.isRidgePoint_shiftedCubicSpiral`, `Papers.arxiv_2508_13708.arcLengthOfAngle_shiftedCubicSpiral`, and `Papers.arxiv_2508_13708.deriv_norm_sq_deriv_theta_shiftedCubicSpiral_zero` in [ExamplesAndErrata.lean](Papers/arxiv_2508_13708/ExamplesAndErrata.lean).

### 3. Section 3: Second Principal Curvature $\kappa_2$ of a Surface of Revolution

- **Source location**: Section 3, paragraph introducing $f(t, u) = (\gamma_1(t)\cos u, \gamma_1(t)\sin u, \gamma_2(t))$, `arXiv:2508.13708`.
- **Compiled statement**: For a smooth non-singular planar profile curve $\gamma(t) = (\gamma_1(t), 0, \gamma_2(t))$ and surface of revolution $f(t, u) = (\gamma_1(t)\cos u, \gamma_1(t)\sin u, \gamma_2(t))$, the text states that the second principal curvature $\kappa_2$ along the $u$-curve (parallel circle) is equal to $\gamma_1(t)$.
- **Note**: With first fundamental form coefficient $G = \langle f_u, f_u \rangle = \gamma_1(t)^2$ and second fundamental form coefficient $N = \langle f_{uu}, \nu \rangle = \frac{\gamma_1(t)\gamma_2'(t)}{\|\gamma'(t)\|}$ (for the unit normal $\nu(t, u) = \|\gamma'(t)\|^{-1}(-\gamma_2'(t)\cos u, -\gamma_2'(t)\sin u, \gamma_1'(t))$), the principal curvature along the parallel circle is
  $$\kappa_2(t, u) = \frac{N}{G} = \frac{\gamma_2'(t)}{\gamma_1(t)\|\gamma'(t)\|}$$
  (or $\frac{\gamma_2'(s)}{\gamma_1(s)}$ when $t = s$ is the arc-length parameter, up to choice of unit-normal sign), rather than $\gamma_1(t)$. For example, on the circular cylinder of radius $2$ generated by the smooth unit-speed profile $\gamma(s) = (2, s)$ on $\mathbb{R}$, $\gamma_1(s) = 2$ whereas $\kappa_2(s, u) = \frac{1}{2}$. (Corollary 3.2 involves only $\kappa_1$ and $\partial f/\partial\theta$ and is unaffected.)
- **Lean counterexample**: `Papers.arxiv_2508_13708.erratum_section3_cylinder_principalCurvature2` in [SurfaceOfRevolution.lean](Papers/arxiv_2508_13708/SurfaceOfRevolution.lean).
- **Amended statements**: `Papers.arxiv_2508_13708.principalCurvature₂_eq` and `Papers.arxiv_2508_13708.principalCurvature₂_eq_of_unitSpeed` in [SurfaceOfRevolution.lean](Papers/arxiv_2508_13708/SurfaceOfRevolution.lean).

## Source & Attribution

- **Title**: *Visualization of curvature on curve and surface by tangential angle parametrization*
- **Author(s)**: Yutaro Kabata, Shigeki Matsutani, Yuta Ogata
- **Copyright**: Copyright © 2025 Yutaro Kabata, Shigeki Matsutani, Yuta Ogata (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.13708 (`arXiv:2508.13708v1`); arXiv math.DG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Covers all formalizable definitions, facts, lemmas, theorems, corollaries, and analytical examples in Sections 2 and 3 of `arXiv:2508.13708`, together with general regular-parameter and Euclidean $n$-space extensions, equal-angle step spacing monotonicity, and extrinsic differential-geometry bridges to `ParametricSurface` and `TauCeti.shapeOperator`.
- **Outside formal scope**: Qualitative figure rendering and numerical plots from the paper's figures are visualization illustrations rather than formal mathematical theorems and are not formalized.
- **Source discrepancies**: Four statement discrepancies in `arXiv:2508.13708` (the sign of reconstructed curvature when $\kappa < 0$ in Lemma 2.4, the closed-form integrand formula in Example 2.9, the second principal curvature formula $\kappa_2 = \gamma_1(t)$ in Section 3, and the radial-scaling profile formula in Example 3.4) are documented with compiling Lean counterexamples and sharp amended theorems in `## Formalization Notes`.

## Module Overview & Source Correspondence

| Source Location (`arXiv:2508.13708`) | Lean Declaration(s) | File |
|---|---|---|
| Section 2, Regularity & unit speed | `IsRegularCurveOn`, `HasUnitSpeedOn`, `IsInflectionPoint`, `IsVertexPoint`, `HasNoInflectionsOn` | [TangentialAngle.lean](Papers/arxiv_2508_13708/TangentialAngle.lean) |
| Section 2, Definition 2.1 (`def:curveintpara`) | `tangentialAngle`, `hasDerivAt_tangentialAngle`, `contDiffOn_tangentialAngle` | [TangentialAngle.lean](Papers/arxiv_2508_13708/TangentialAngle.lean) |
| Section 2, Inverse arc-length `s(θ)` | `arcLengthOfAngle`, `hasDerivAt_arcLengthOfAngle`, `contDiffOn_arcLengthOfAngle` | [TangentialAngle.lean](Papers/arxiv_2508_13708/TangentialAngle.lean) |
| Section 2, Fact 2.2 (rotation interpretation) | `planarUnitTangent_eq_planarRot_generalTangentialAngle`, `deriv_eq_planarRot_tangentialAngle`, `oangle_deriv_eq_tangentialAngle` | [TangentialAngle.lean](Papers/arxiv_2508_13708/TangentialAngle.lean) |
| Section 2, Lemma 2.4 (`lem:thetaconst`) | `angleConstructedCurve`, `planarSignedCurvature_angleConstructedCurve_eq_abs`, `planarSignedCurvature_angleConstructedCurve`, `exists_rigidMotion_angleConstructedCurve` | [TangentialAngle.lean](Papers/arxiv_2508_13708/TangentialAngle.lean) |
| Section 2, Theorem 2.5 (`thm:curvthm` / `curveparametrizationthm`) | `norm_sq_deriv_comp_arcLengthOfAngle`, `hasDerivAt_norm_sq_deriv_comp_arcLengthOfAngle`, `deriv_norm_sq_deriv_comp_arcLengthOfAngle`, `deriv_norm_sq_deriv_comp_arcLengthOfAngle_eq_zero_iff` | [TangentialAngle.lean](Papers/arxiv_2508_13708/TangentialAngle.lean) |
| Section 2, Arbitrary regular parameter `t` | `generalTangentialAngle`, `generalArcParamOfAngle`, `deriv_norm_sq_deriv_generalAngleReparam`, `deriv_norm_sq_deriv_generalAngleReparam_eq_zero_iff` | [TangentialAngle.lean](Papers/arxiv_2508_13708/TangentialAngle.lean) |
| Section 2, Remark 2.6 ($\mathbb{R}^n$ extension) | `euclidTangentialAngle`, `euclidArcLengthOfAngle`, `deriv_norm_sq_deriv_euclidAngleReparam`, `deriv_norm_sq_deriv_euclidAngleReparam_eq_zero_iff` | [TangentialAngle.lean](Papers/arxiv_2508_13708/TangentialAngle.lean) |
| Section 2, Equal-angle step spacing & Example 2.9 (`ex:curvewithvertex`) | `arcLengthStep_lt_of_deriv_curvature_pos`, `angleConstructedCurve_one_add_sq_vertex` | [TangentialAngle.lean](Papers/arxiv_2508_13708/TangentialAngle.lean) |
| Section 3, Surface of revolution & fundamental forms | `surfaceOfRevolution`, `surfaceOfRevolutionMap`, `firstFundFormE`, `firstFundFormF`, `firstFundFormG`, `surfaceOfRevolutionNormal`, `secondFundFormL`, `secondFundFormM`, `secondFundFormN`, `hasDerivAt_surfaceOfRevolutionNormal_fst`, `hasDerivAt_surfaceOfRevolutionNormal_snd` | [SurfaceOfRevolution.lean](Papers/arxiv_2508_13708/SurfaceOfRevolution.lean) |
| Section 3, Principal & Gaussian curvatures & extrinsic bridges | `principalCurvature₁`, `principalCurvature₁_eq`, `principalCurvature₂`, `principalCurvature₂_eq`, `principalCurvature₂_eq_of_unitSpeed`, `gaussianCurvature`, `gaussianCurvature_eq`, `firstFundForm_surfaceOfRevolutionMap`, `unitNormal_surfaceOfRevolutionMap`, `secondFundFormMat_surfaceOfRevolutionMap`, `weingartenMatrix_surfaceOfRevolutionMap`, `toMatrix_shapeOperator_surfaceOfRevolutionMap`, `gaussCurvature_surfaceOfRevolutionMap`, `meanCurvature_surfaceOfRevolutionMap` | [SurfaceOfRevolution.lean](Papers/arxiv_2508_13708/SurfaceOfRevolution.lean) |
| Section 3, Fact 3.1 (inflection/parabolic & vertex/ridge) | `IsParabolicPoint`, `IsRidgePoint`, `fact_inflection_parabolic`, `fact_vertex_ridge`, `isParabolicPoint_iff_gaussCurvature_eq_zero` | [SurfaceOfRevolution.lean](Papers/arxiv_2508_13708/SurfaceOfRevolution.lean) |
| Section 3, Corollary 3.2 (`cor:surfaceofrevo`) | `surfaceOfRevolutionAngle`, `norm_sq_deriv_theta_surfaceOfRevolution`, `deriv_norm_sq_deriv_theta_surfaceOfRevolution`, `normalCross_surfaceOfRevolutionAngle_ne_zero`, `firstFundForm_posDef_surfaceOfRevolutionAngle` | [SurfaceOfRevolution.lean](Papers/arxiv_2508_13708/SurfaceOfRevolution.lean) |
| Section 2, Example 2.7 (Elastica curve) | `elasticaCurve`, `elasticaArcLength`, `norm_deriv_elasticaCurve`, `planarSignedCurvature_elasticaCurve`, `isInflectionPoint_elasticaCurve`, `generalTangentialAngle_elasticaCurve`, `generalArcParamOfAngle_elasticaCurve_pos`, `generalArcParamOfAngle_elasticaCurve_neg`, `deriv_norm_sq_deriv_elasticaCurve_pos`, `deriv_norm_sq_deriv_elasticaCurve_neg` | [ExamplesAndErrata.lean](Papers/arxiv_2508_13708/ExamplesAndErrata.lean) |
| Section 2, Example 2.8 (Euler spiral) | `eulerSpiral`, `hasUnitSpeedOn_eulerSpiral`, `planarSignedCurvature_eulerSpiral`, `isInflectionPoint_eulerSpiral`, `tangentialAngle_eulerSpiral`, `arcLengthOfAngle_eulerSpiral_pos`, `arcLengthOfAngle_eulerSpiral_neg`, `deriv_norm_sq_deriv_eulerSpiral_pos`, `deriv_norm_sq_deriv_eulerSpiral_neg` | [ExamplesAndErrata.lean](Papers/arxiv_2508_13708/ExamplesAndErrata.lean) |
| Section 3, Example 3.3 (Euler spiral surface of revolution) | `shiftedEulerSpiral`, `shiftedEulerSpiral_fst_pos`, `isParabolicPoint_shiftedEulerSpiral_zero`, `gaussianCurvature_shiftedEulerSpiral_pos`, `gaussianCurvature_shiftedEulerSpiral_neg`, `deriv_norm_sq_deriv_theta_shiftedEulerSpiral_pos`, `deriv_norm_sq_deriv_theta_shiftedEulerSpiral_neg` | [ExamplesAndErrata.lean](Papers/arxiv_2508_13708/ExamplesAndErrata.lean) |
| Section 3, Example 3.4 ($\kappa(s) = 1 + s^2$ surface of revolution) | `shiftedCubicSpiral`, `one_le_shiftedCubicSpiral_fst`, `isVertexPoint_shiftedCubicSpiral`, `isRidgePoint_shiftedCubicSpiral`, `tangentialAngle_shiftedCubicSpiral`, `arcLengthOfAngle_shiftedCubicSpiral`, `deriv_norm_sq_deriv_theta_shiftedCubicSpiral_zero` | [ExamplesAndErrata.lean](Papers/arxiv_2508_13708/ExamplesAndErrata.lean) |
| Formalization notes counterexamples | `erratum_lemma24_constant_neg_one`, `erratum_example27_cardano_formula_curvature`, `erratum_section3_cylinder_principalCurvature2`, `erratum_section3_example2_formula` | [SurfaceOfRevolution.lean](Papers/arxiv_2508_13708/SurfaceOfRevolution.lean), [ExamplesAndErrata.lean](Papers/arxiv_2508_13708/ExamplesAndErrata.lean) |
