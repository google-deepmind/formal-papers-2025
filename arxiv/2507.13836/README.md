# Newton's Method for Nonlinear Mappings into Vector Bundles, Part II: Application to Variational Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2507.13836v1` inside `namespace Papers.arxiv_2507_13836` under
standard Lean axioms.

## Formalization Notes

The notes below document formula discrepancies, infinite-dimensional soundness clarifications,
and Sobolev-space details encountered while formalizing Laura Weigl, Ronny Bergmann, and Anton
Schiela, *"Newton's method for nonlinear mappings into vector bundles Part II: Application to
Variational Problems"* (`arXiv:2507.13836v1`).

### 1. Omitted Flexural Stiffness Factor $\sigma(s)$ in the Inextensible Rod Connection Term

- **Source location**: `contentMain.tex`, Section 6.3 (*An Inextensible Elastic Rod*), unnumbered
  display on line 972 in `arXiv:2507.13836v1`.
- **Note**: On line 928, the rod model specifies a positive flexural stiffness
  $\overline{\sigma} > \sigma(s) \ge \underline{\sigma} > 0$, which weights the bending term both
  in the equilibrium equation Eq. (6.15) (line 947),
  $$\int_0^1 \sigma \langle \dot v, \dot{\phi}_v \rangle - \lambda(\phi_v)\,ds = 0,$$
  and in the Euclidean derivative $F'_{\mathbb{R}^9}(x)\,\delta x\,\phi$ (line 966). Evaluating
  the residual $F(x)$ on the connection test perturbation
  $\vec{V}_x'(x)\,\delta x\,\phi = (0, P'(v)\,\delta v\,\phi_v, 0)$ yields
  $$F(x)(\vec{V}_x'(x)\,\delta x\,\phi)
    = \int_0^1 \sigma(s)\,\langle \dot v, (P'(v)\,\delta v\,\phi_v)\dot{} \rangle
      - \lambda(P'(v)\,\delta v\,\phi_v)\,ds.$$
  In the unnumbered display on line 972, the factor $\sigma(s)$ multiplying
  $\langle \dot v, (P'(v)\,\delta v\,\phi_v)\dot{} \rangle$ is omitted:
  $$\int_0^1 \langle \dot v, (P'(v)\,\delta v\,\phi_v)\dot{} \rangle
    - \lambda(P'(v)\,\delta v\,\phi_v)\,ds.$$
  In the numerical experiment immediately following on line 976, the authors set $\sigma \equiv 1$,
  for which the two expressions coincide identically.
- **Lean counterexample**: `Papers.arxiv_2507_13836.rodConnectionTerm_ne_without_stiffness` in
  `Papers/arxiv_2507_13836/InextensibleRod.lean` constructs a smooth inextensible rod configuration
  in `H2Curve 1 3 × H1Curve 1 3 × L2Curve 1 3` on $\mathbb{S}^2 \subset \mathbb{R}^3$ with
  $y(s) = (\sin s, 1 - \cos s, 0)$, $v(s) = \dot y(s) = (\cos s, \sin s, 0) \in \mathbb{S}^2$,
  homogeneous tangent perturbations $\delta v(s) = \phi_v(s) = s(1 - s)(0, 0, 1) \in T_{v(s)}\mathbb{S}^2$
  vanishing at $s = 0$ and $s = 1$, constant flexural stiffness $\sigma(s) \equiv 2$ (satisfying
  $0 < 1 \le \sigma(s) < 3$), $\lambda \equiv 0$, and $\omega \equiv 0$. On this configuration,
  the true connection contribution evaluates to $-1/15$, whereas the unscaled expression on
  line 972 evaluates to $-1/30 \ne -1/15$ and does not satisfy the covariant derivative
  decomposition on line 960.
- **Formalized statement**: `Papers.arxiv_2507_13836.rodConnectionTerm` retains the stiffness
  factor $\sigma(s)$, `Papers.arxiv_2507_13836.hasDerivAt_rodResidual` proves the exact covariant
  derivative decomposition
  $Q^*_{F(x)} \circ F'(x)\,\delta x\,\phi = F'_{\mathbb{R}^9}(x)\,\delta x\,\phi + F(x)(\vec{V}_x'(x)\,\delta x\,\phi)$
  on $H^2 \times H^1 \times L^2$ for general continuous $\sigma$, and
  `Papers.arxiv_2507_13836.rodConnectionTerm_one_eq_literal` recovers the line-972 expression when
  $\sigma \equiv 1$.

### 2. Infinite-Dimensional Bundle & Chart-Domain Soundness Clarifications (Sections 2–3)

- `Preliminaries.lean` (`IsManifoldNewtonDifferentiableAt`): Explicitly requires codomain
  chart-source membership `∀ᶠ x in 𝓝 xStar, F x ∈ (extChartAt IM (F xStar)).source` so
  `writtenInExtChartAt` is genuinely well-defined near `xStar` rather than relying on chart
  default values.
- `Connections.lean` & `DualConnections.lean` (`IsContinuousLinearConnectionMap`,
  `dualConnectionMap`): Explicitly records fibrewise continuity of the trivialization connector
  `v ↦ connectorAt Q ⟨y, v⟩` (`B_{y, τ}`) in infinite-dimensional Banach fibres so the adjoint
  construction yields continuous linear functionals in `DualBundle`; on finite-dimensional fibres
  (or connections induced by differentiable vector transports), both linearity and continuity hold
  from scaling homogeneity and differentiability at zero
  (`isLinearConnectionMap_of_homogeneous_differentiableAt_zero`).
- `VariationalNewton.lean` (`isCotangentMinNewtonDir_iff_isRiemannianGradNewtonDir`): Explicitly
  hypothesizes `IsRieszCompatibleConnection Q riesz` together with manifold differentiability of
  `cotangentDiff` and `rieszGrad`, matching the implicit compatibility and regularity assumptions
  in Remark 3.6.

### 3. Section 6 Sobolev Formulation & Moreau–Yosida Semismoothness (`H¹` and `H² × H¹ × L²`)

- `SobolevCurves.lean` constructs `L2Curve T d = L²((0, T); ℝ^d)`, `H1Curve T d = H¹((0, T); ℝ^d)`,
  `TangentH1Curve T d hT P γStar`, and `H2Curve T d = H²((0, T); ℝ^d)` directly over
  `MeasureTheory.Lp`, `TauCeti.W1p`, `TauCeti.Wkp`, and `PaperLib.Analysis.Sobolev`.
- `ElasticGeodesics.lean`, `ObstacleProblem.lean`, `ObstacleOperators.lean`,
  `ObstacleSemismooth.lean`, and `InextensibleRod.lean` formalize all Section 6 variational
  residuals, covariant derivatives, Moreau–Yosida semismoothness (`IsNewtonDifferentiableAt`),
  and mixed rod formulations directly on `H1Curve`, `TangentH1Curve`, and
  `H2Curve 1 d × H1Curve 1 d × L2Curve 1 d`, embedding piecewise-linear finite-element hat curves
  (`exists_h1Curve_pwLinear`) directly into `H¹`.
- `isNewtonDifferentiableAt_obstaclePenaltyDerivCLM` and
  `isNewtonDifferentiableAt_obstacleTransportedDerivCLM` hold unconditionally on `H1Curve T d`
  (`0 < T`) for every `s : ℝ` without active-set measure restrictions.

### 4. Minor TeX Typo in Submersed Lagrange Equivalence (Section 5)

- **Source location**: `contentMain.tex`, Section 5 (*Submersed vector bundles*), unnumbered display
  on line 536 in `arXiv:2507.13836v1`.
- **Note**: In the display characterizing $\ell_{\mathcal{H}}(y)e = 0$ for all
  $e \in \ker A(y)$ via $(\ell_{\mathcal{H}}(y) + \lambda(y)A(y))v$, the right-hand equation
  omits $= 0$ and prints $v \in \mathcal{H}^*$ instead of $v \in \mathcal{H}$ (compare line 542,
  which evaluates the same functional on $v \in \mathcal{H}$).
  `Papers.arxiv_2507_13836.restrictCovector_eq_zero_iff_lagrange` in
  `Papers/arxiv_2507_13836/EmbeddedBundles.lean` formalizes the intended equivalence
  $(\ell_H(y) + \lambda(y) \circ A(y))v = 0$ for all $v \in H$.

## Source & Attribution

- **Title**: *Newton's method for nonlinear mappings into vector bundles Part II: Application to variational problems*
- **Author(s)**: Laura Weigl, Ronny Bergmann, Anton Schiela
- **Copyright**: Copyright © 2025 Laura Weigl, Ronny Bergmann, Anton Schiela (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.13836 (`arXiv:2507.13836v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical definitions, lemmas, propositions, algorithmic
relations, embedded/submersed bundle formulas, finite-element discretizations, and variational
applications of `arXiv:2507.13836v1` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero external megatheorem axioms.

- **Infinite-dimensional Banach generality (Sections 1–5)**: All differential-geometric and
  algorithmic results in Sections 1–5 are stated and proved on canonical `Mathlib` and `TauCeti`
  real Banach manifolds (`ModelWithCorners`, `ChartedSpace`, `IsManifold`) and Banach vector
  bundles (`TotalSpace`, `FiberBundle`, `VectorBundle`, `ContMDiffVectorBundle`) without
  finite-dimensionality assumptions. Dual vector bundles `DualBundle F E` use Mathlib's canonical
  continuous-linear-map bundle structure `TotalSpace (F →L[ℝ] ℝ) (fun y ↦ E y →L[ℝ] ℝ)` and
  coincide definitionally with `TauCeti.CotangentBundle` when `E` is the tangent bundle.
- **Variational applications and discretizations (Section 6)**: All analytical variational
  residuals, directional and covariant second derivatives, Moreau–Yosida semismoothness properties,
  piecewise-linear hat-basis discretizations, assembled Newton systems, block-tridiagonal sparsity
  properties, non-conservative force fields, boundary configurations, and curved `S²` manifold
  retractions in Section 6 are proved on canonical `L²`, `H¹`, and `H²` Sobolev curve spaces
  (`L2Curve`, `H1Curve`, `TangentH1Curve`, `H2Curve`), inner-product spaces, interval integrals, and
  the analytic 2-sphere manifold `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` (`𝓡 2`). As
  noted by the authors at the start of Section 6, PDE existence/convergence numerical analysis and
  empirical `Manopt.jl` convergence plots are outside the theoretical scope of the paper.

## Section-to-Module Mapping

| Paper Section (`contentMain.tex`) | Lean Module | Highlights |
|:--- |:--- |:--- |
| Section 2 (lines 41–130) | `Papers/arxiv_2507_13836/Preliminaries.lean` | Normed-space and manifold Newton-differentiability (`IsNewtonDifferentiableAt`, `IsManifoldNewtonDifferentiableAt` guarded on codomain chart sources), transition derivative rule (`coordChange_tangent_snd`), natural inclusion Eq. (2.2) and trivialization product rule Eq. (2.3) (`hasMFDerivAt_naturalInclusion`), vector transports and inverse transport derivatives (`IsVectorTransport`, `mfderiv_inv_comp_eq_neg_of_complete`). |
| Section 2 (lines 131–179) | `Papers/arxiv_2507_13836/Connections.lean` | Vertical and horizontal splittings (`isCompl_verticalSubspace_horizontalSubspace`), connection maps and trivialization connectors Eq. (2.4) (`triv_connectionMap_apply`), fibrewise scaling homogeneity and Euler linearity (`isLinearConnectionMap_of_homogeneous_differentiableAt_zero`), back-transport consistency (Definition 2.3), smooth and semismooth primal Newton equations Eq. (2.6) (`IsPrimalNewtonDirWrt`, `existsUnique_isPrimalNewtonDir_of_bijective`), and non-flat `ℝ²` witness. |
| Section 1 (Eq. (1.1), Eq. (1.3)) & Sections 3.1–3.5 (lines 182–289) | `Papers/arxiv_2507_13836/DualConnections.lean` | Dual bundles `DualBundle` and trivialization pairing Eq. (3.1) (`dualTriv_apply_primalTriv`), manifold variational problems and `C¹` cotangent differential `cotangentDiff`, dual connection maps (Definition 3.2 / Eq. (3.2), Proposition 3.3 / Eq. (3.3): `dualConnectionMap`, `dualConnectionMap_isConnectionMap`, `isDualConnectionPair_dualConnectionMap`), covariant product rule, smooth and semismooth dual Newton equations Eq. (3.4) and Eq. (3.5) (`dualNewtonOperatorWrt`, `IsDualNewtonDirWrt`), and `C¹` retractions (`IsRetraction`). |
| Section 3.5 (Algorithm 1, lines 290–327) & Section 5 remark (lines 491–498) | `Papers/arxiv_2507_13836/VariationalNewton.lean` | Smooth and semismooth Algorithm 1 (`dualNewtonIterates`, `dualNewtonIteratesWrt`), equivalence of cotangent and Riemannian-gradient Newton steps (`isCotangentMinNewtonDir_iff_isRiemannianGradNewtonDir`), flat `ℝ²` witness, and curved `S²` (`𝓡 2`) tangential Levi-Civita connection instantiation (`isRieszCompatibleConnection_sphereTangentialConnection`, `sphereHeightObjective_cotangentMin_iff_riemannianGrad`). |
| Section 4 (lines 328–462) | `Papers/arxiv_2507_13836/AffineCovariantDamping.lean` | Algebraic Newton paths Eq. (4.1) and tangency (`isPrimalNewtonDir_of_isAlgebraicNewtonPath`), covector back-transports and induced connections Eq. (4.2), Lemma 4.1 (Eq. (4.3): `connectorAt_transportPrimalConnection_eq_neg_back`, `connectorAt_transportPrimalConnection_eq_fwd`), Proposition 4.2 (`isDualConnectionPair_transportConnection`), Proposition 4.3 (`transportDualConnection_comp_mfderiv_apply`), simplified Newton equation Eq. (4.4), affine covariance of `thetaRatio`, and Algorithm 2 with inner-loop finite termination (`exists_innerLoop_terminates`). |
| Section 5 (lines 466–567) | `Papers/arxiv_2507_13836/EmbeddedBundles.lean` | Orthogonal-projection transports and local bijectivity for `‖P_η - P_y‖ < 1` (`embeddedFwdTransportEquiv`), primal and dual connection formulas Eq. (5.2)–(5.3) (`embedded_primalConnection_eq`, `embedded_dualConnection_eq`) and extension independence, submersed bundles `ker A(y)` (Eq. (5.4)–(5.5)), Lagrange multiplier existence/uniqueness/optimality (`lagrangeMultiplier_spec`, `lagrangeMultiplier_unique`, `restrictCovector_eq_zero_iff_lagrange`), unconditional Banach-codomain differentiability (`mdifferentiableAt_submersedFiber_starProjection`, `mdifferentiableAt_lagrangeMultiplier`), constrained dual connection Eq. (5.6) (`submersed_dualConnection_eq_lagrange`), Lagrangian Hessian Eq. (5.7), and `S²` submersion witness. |
| Section 6 background spaces (lines 579–583, 820–864, 918–943) | `Papers/arxiv_2507_13836/SobolevCurves.lean` | One-dimensional vector-valued Sobolev curve spaces `L2Curve`, `H1Curve`, `TangentH1Curve`, and `H2Curve`, continuous embedding `H¹ ↪ C⁰` (`norm_h1CurveVal_le`, `h1CurveExtVal`), `L²` velocity Cauchy–Schwarz and integrability bounds (`integral_norm_h1CurveVel_sq_le`, `integral_norm_h1CurveVel_mul_le`, `intervalIntegrable_inner_of_memLp`), pointwise smooth and piecewise-linear lifting (`h1CurveOfContDiff`, `exists_h2Curve_of_contDiff`), and dominated parametric differentiation (`hasDerivAt_intervalIntegral_of_dominated_ae`). |
| Section 6 calculus helpers (lines 590–616) | `Papers/arxiv_2507_13836/IntegralCalculusHelpers.lean` | Parametric differentiation helpers under interval integrals (`hasDerivAt_const_add_smul`, `hasDerivAt_clm_apply_const`, `hasDerivAt_clm_apply_fun`, `hasDerivAt_intervalIntegral_of_continuous`, `hasDerivAt_integral_transported_inner`, `hasDerivAt_integral_dual_transport`). |
| Section 1 (Eq. (1.2), Eq. (1.4)) & Section 6.1 (lines 569–810) | `Papers/arxiv_2507_13836/ElasticGeodesics.lean` | Sphere projection and normalization retraction Eq. (6.7) (`sphereOrthProj`, `sphereNormRetraction`), asymmetric winding force (`windingForce_not_symmetric_fderiv`), Dirichlet energy and continuous elastic geodesic covariant derivative Eq. (6.1) (`hasDerivAt_elasticGeodesicResidual`) on `H1Curve`, piecewise-linear hat basis Eq. (6.2) (`exists_h1Curve_pwLinear`), assembled Newton system Eq. (6.3)–(6.6), block-tridiagonal sparsity (`assembledGeodesicMatrix_eq_zero_of_not_adjacent`), and discrete infinity norm. |
| Section 6.2 (lines 811–905) | `Papers/arxiv_2507_13836/ObstacleProblem.lean` | Curved `S²` manifold retraction (`isRetraction_sphereManifoldRetraction`), antipodal-jump non-Newton-differentiability witness (`not_isManifoldNewtonDifferentiableAt_sphere_antipodalJump`), obstacle feasibility Eq. (6.8) (`IsObstacleFeasible`), Moreau–Yosida `posPart` Newton-differentiability Eq. (6.10) (`isNewtonDifferentiableAt_posPart`), obstacle penalty energy Eq. (6.9) and first variation Eq. (6.11) (`hasDerivAt_obstaclePenaltyEnergy`) on `H1Curve`, Euclidean and covariant second derivatives, north-pole cap specialization (lines 873–887), and auxiliary normed `C¹` curve helpers (`C1Curve`, `TangentC1Curve`). |
| Section 6.2 (lines 846–872) | `Papers/arxiv_2507_13836/ObstacleOperators.lean` | Interval-integrability bounds, `tangentH1CurveOfContDiff`, and continuous linear first- and second-variation operators on `H1Curve` and `TangentH1Curve` (`obstaclePenaltyDerivCLM`, `obstaclePenaltySecondDerivCLM`, `obstacleTransportedDerivCLM`, `obstacleCovariantSecondDerivCLM`). |
| Section 6.2 (lines 846–893) | `Papers/arxiv_2507_13836/ObstacleSemismooth.lean` | Genuine `IsNewtonDifferentiableAt` semismoothness on `H1Curve` and `TangentH1Curve` across active/inactive transitions without active-set measure restrictions (`isNewtonDifferentiableAt_obstaclePenaltyDerivCLM`, `isNewtonDifferentiableAt_obstacleTransportedDerivCLM`), north-pole cap specialization (`isNewtonDifferentiableAt_northPoleCap_transported`), and transverse cap-crossing `S²` curve witness (`capCrossingCurve`, `capCrossingCurve_contact`, `isNewtonDifferentiableAt_northPoleCap_capCrossing`). |
| Section 6.3 (Eq. (6.12)–(6.15), lines 909–1073) | `Papers/arxiv_2507_13836/InextensibleRod.lean` | Inextensible elastic rod pure/mixed formulations and covariant derivative (`hasDerivAt_rodResidual`) on `H2Curve 1 d × H1Curve 1 d × L2Curve 1 d`, flexural-stiffness discrepancy check (`rodConnectionTerm_ne_without_stiffness`, `rodConnectionTerm_one_eq_literal`), and boundary data on `S²` (`rodInitV0_mem_sphere`, `rodInitV1_mem_sphere`). |
