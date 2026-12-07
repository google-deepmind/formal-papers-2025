# Robust Adaptive Meshing, Mesh Density Functions, and Nonlocal Observations for Ensemble Based Data Assimilation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, derivations, error bounds, variational
characterizations, PDE benchmark models, and finite-difference discretizations of **Jeremiah
Buenger, Weizhang Huang, and Erik S. Van Vleck**, *"Robust Adaptive Meshing, Mesh Density Functions,
and Nonlocal Observations for Ensemble Based Data Assimilation"* (`arXiv:2502.09754v1`), verified
under standard Lean axioms.

## Formalization Notes

The notes below record two minor algebraic/typographical statement discrepancies encountered while
formalizing the compiled LaTeX source `main.tex` of Jeremiah Buenger,
Weizhang Huang, and Erik S. Van Vleck, *"Robust Adaptive Meshing, Mesh Density Functions, and
Nonlocal Observations for Ensemble Based Data Assimilation"* (`arXiv:2502.09754v1`, submitted
2025-02-13). Both items concern compiled lines prior to `\end{document}` (line 1774) and do not
affect the main metric-tensor formulas or data-assimilation framework of the paper.

---

### 1. Typographical Coefficient $(\mu_{\max} - \mu_{\max})$ in the Storm-Tracker Viscosity (Section 6.3)

- **Source location**: `main.tex` (`arXiv:2502.09754v1`),
  Section 6.3 (*"Example 3: Coupled 1D Kuramoto-Sivashinsky Equations"*), lines 1383–1389:
  > The term $\mu_2(x,t)$ depends on space and time ...
  > $$\mu_2(x,t) = \mu_{\mathtt{min}} + (\mu_{\mathtt{max}} - \mu_{\mathtt{max}})(1-|\sin(z)|)^2,$$
  > where we take $\mu_{\mathtt{min}} = 2.5 \cdot 10^{-3}$, $\mu_{\mathtt{max}} = 5 \cdot 10^{-2}$,
  > and $z = \pi(x + \omega\sin(2\pi t))$ with $\omega = 0.2$.

- **Note**: Because the amplitude factor prints $(\mu_{\max} - \mu_{\max})$ rather than
  $(\mu_{\max} - \mu_{\min})$, the literal expression evaluates identically to the constant
  $\mu_{\min}$ for all $(x, t) \in \mathbb{R}^2$ and therefore cannot depend on space or time or
  reach $\mu_{\max} = 5 \cdot 10^{-2}$ when $\mu_{\min} < \mu_{\max}$.

- **Lean counterexample and amended statement** (`Papers/arxiv_2502_09754/ModelDiscretizations.lean`):
  - `Papers.arxiv_2502_09754.stormTrackerViscosityPaperLiteral` formalizes the literal compiled
    expression, and `Papers.arxiv_2502_09754.stormTrackerViscosityPaperLiteral_eq_const` proves
    that it equals $\mu_{\min}$ for every $(\mu_{\min}, \mu_{\max}, \omega, x, t)$ — in particular,
    at the paper's parameters $\mu_{\min} = 2.5 \times 10^{-3} < 5 \times 10^{-2} = \mu_{\max}$ and
    $\omega = 0.2$, $(x, t) = (0, 0)$ yields $2.5 \times 10^{-3} \ne \mu_{\max}$.
  - `Papers.arxiv_2502_09754.stormTrackerViscosity` formalizes the intended coefficient
    $(\mu_{\max} - \mu_{\min})$, with two-sided bounds $\mu_{\min} \le \mu_2(x, t) \le \mu_{\max}$
    (`stormTrackerViscosity_bounds`), attainment of $\mu_{\max}$ at $(0, 0)$ and $\mu_{\min}$ at
    $(1/2, 0)$, spatial $1$-periodicity and temporal $1$-periodicity, and genuine variation in both
    space and time whenever $\mu_{\min} < \mu_{\max}$ and $\omega$ is non-integral
    (`stormTrackerViscosity_nonconstant_space_time`, satisfied by $\omega = 0.2$).

---

### 2. Intermediate Exponent $\beta = d/2$ vs. $\beta = 2/d$ in the Variational Derivation (Appendix A)

- **Source location**: `main.tex` (`arXiv:2502.09754v1`),
  Appendix A (*"Mesh Density nonlocal Observations"*), lines 1686–1696:
  - Line 1686 rewrites the aligned error bound as
    $E_h \lesssim C\alpha_h \sum_K |K|^{1 + 2/d}\det(A_K)^{1/d}$.
  - Line 1690 writes the optimal equidistributed form as
    $E_h \lesssim C\alpha_h \sum_K |K|\det(\mathbb{M}_K)^{1/2}\cdot(|K|\det(\mathbb{M}_K)^{1/2})^\beta$.
  - Lines 1692–1695 state:
    > Equating, we obtain $|K|^{1+\beta} = |K|^{1+d/2}$ and
    > $\det(\mathbb{M}_K)^{(1+\beta)/2} = \det(A_K)^{1/d}$. From these and recalling
    > $\mathbb{M}_K = \rho_K A_K$, we get $\beta = d/2$ and
    > $$\rho_K = \det(A_K)^{-\frac{1}{d+2}}, \quad \mathbb{M}_K = \det(A_K)^{-\frac{1}{d+2}} A_K.$$

- **Note**: Matching $|K|^{1+\beta}$ on line 1690 with $|K|^{1+2/d}$ on line 1686 requires
  $\beta = 2/d$ rather than $\beta = d/2$. Indeed, substituting $\mathbb{M}_K = \rho_K A_K$ (so
  $\det(\mathbb{M}_K) = \rho_K^d \det(A_K)$) into $\det(\mathbb{M}_K)^{(1+\beta)/2} = \det(A_K)^{1/d}$
  gives $\rho_K = \det(A_K)^{-1/(d+2)}$ when $\beta = 2/d$, whereas $\beta = d/2$ agrees with
  $2/d$ only in spatial dimension $d = 2$ and fails in dimension $d = 1$ (such as the coupled 1D
  Kuramoto–Sivashinsky setting of Section 6.3) and $d \ge 3$. Note that the final metric formula
  $\mathbb{M}_K = \det(A_K)^{-1/(d+2)} A_K$ stated on lines 733 and 1695 (Eq. (27)) is already the
  exact formula corresponding to $\beta = 2/d$.

- **Lean counterexample and amended statement** (`Papers/arxiv_2502_09754/GoalOrientedMetric.lean`):
  - `Papers.arxiv_2502_09754.appendixAPaperLiteralBeta_eq_iff_dim_two` proves that for $d \ge 1$,
    $d/2 = 2/d \iff d = 2$.
  - `Papers.arxiv_2502_09754.not_appendixA_paperBeta_matching_dim1` constructs a genuine
    $1$-dimensional conforming simplicial mesh $\{K\}$ on $(0, 1/2)$ (`|K| = 1/2`) equipped with the
    normalized Gaussian kernel `gaussianKernel 1`, positive kernel sum `G_sum`, quadratic Hessian
    $H_K = [2]$, $\alpha_h = 1$, $A_K = \mathrm{nonlocalAuxMatrix}\,1\,H_K\,G_{\mathrm{sum}}$, and
    $\mathbb{M}_K = \mathrm{nonlocalGoalMetricTensor}\,1\,H_K\,G_{\mathrm{sum}}$, proving that
    $|K|^{1 + 1/2} \ne |K|^{1 + 2/1}$ and
    $\det(\mathbb{M}_K)^{(1 + 1/2)/2} \ne \det(A_K)^{1/1}$.
  - `Papers.arxiv_2502_09754.repaired_appendixA_exponent_matching` proves that under
    $\beta = 2/d$ (`appendixARepairedBeta d`), $|K|^{1+\beta} = |K|^{1+2/d}$,
    $\det(\mathbb{M}_K)^{(1+\beta)/2} = \det(A_K)^{1/d}$, and
    $(|K|\sqrt{\det(\mathbb{M}_K)})^{1+\beta} = |K|^{1+2/d}\det(A_K)^{1/d}$ hold for all $d \ge 1$,
    and `Papers.arxiv_2502_09754.nonlocalTraceBound_ge_and_eq_iff` proves global variational
    optimality of $\mathbb{M}_K = \det(A_K)^{-1/(d+2)} A_K$ across all dimensions $d \ge 1$.

## Source & Attribution

- **Title**: *Robust Adaptive Meshing, Mesh Density Functions, and Nonlocal Observations for Ensemble Based Data Assimilation*
- **Author(s)**: Jeremiah Buenger, Weizhang Huang, Erik S. Van Vleck
- **Copyright**: Copyright © 2025 Jeremiah Buenger, Weizhang Huang, Erik S. Van Vleck (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.09754 (`arXiv:2502.09754v1`, submitted 2025-02-13); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All declarations live inside `namespace Papers.arxiv_2502_09754` and are
  exported via `Papers/arxiv_2502_09754.lean`.
- **Mathematical scope**: Covers the mathematical content of `main.tex`
  (`arXiv:2502.09754v1`, compiled lines 1–1774 up to `\end{document}`):
  - **Sections 2 & 3**: Discrete-time forecast/analysis setup, simultaneous congruence
    diagonalization and basis-independent SPD metric tensor intersection $A \cap B$, temporal and
    ensemble look-ahead metric tensor accumulation (both non-flowing and flowing observation
    variants), and the exact traveling wave solution and 1D arc-length monitor metric tensor of the
    cubic Nagumo bistable reaction-diffusion PDE.
  - **Section 4**: Ensemble Kalman Filter (EnKF) sample statistics and anomaly factorization,
    Ensemble Transform Kalman Filter (ETKF) Sherman–Morrison–Woodbury equivalence, Local Ensemble
    Transform Kalman Filter (LETKF) domain localization (scalar as well as componentwise uncoupled
    and block-coupled multi-component formulations), exponential metric-tensor dynamic localization
    radii, anisotropic metric-tensor neighborhoods, radius expansion vs. exact active-observation
    support patches, Hessian and ad hoc point-observation metric tensors, nonlocal convolution
    observation operators, simplicial centroid quadrature, and the normalized $d$-dimensional
    Gaussian kernel.
  - **Section 5**: Element-averaged metric tensors, equidistribution, equivalence of primal and dual
    element alignment, and global lower bound and attainment characterization of the discrete
    meshing energy functional $I_h$.
  - **Section 6 & Appendix B**: 2D inviscid Burgers' conservation-flux and characteristic identities
    with moving-observer trajectories; 2D shallow water equations, non-dimensional mechanical-head
    scaling, and combined SPD metric tensor; coupled 1D Kuramoto–Sivashinsky equations, odd
    reflection regularity, storm-tracker viscosity, linearly implicit backward Euler advection
    splitting, spatial rescaling, moving observers, and nonuniform finite-difference stencils with
    polynomial exactness and Taylor truncation bounds.
  - **Appendix A**: Simplicial $P^1$ Lagrange interpolation and anisotropic $L^\infty(K)$ / $L^2(K)$
    error bounds, nonlocal observation interpolation error chain, regularized auxiliary matrix
    $A_K$, goal-oriented metric tensor $\mathbb{M}_K = \det(A_K)^{-1/(d+2)} A_K$, exponent matching
    $\beta = 2/d$, and global variational optimality characterization.
- **Out of scope**: Empirical simulation plots, adaptive Runge–Kutta step-count histograms, and
  tabulated root-mean-square error experiments in Section 6 are numerical benchmarks rather than
  mathematical theorems and are not formalized. Two minor statement discrepancies in the compiled
  preprint are documented with counterexamples and amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2502.09754v1`) | Lean Module | Principal Declarations |
|:--- |:--- |:--- |
| §2.2 (Eq. (5)), §3.1–§3.3 (Eqs. (6)–(12)) | `Papers/arxiv_2502_09754/MetricTensor.lean` | `IsSimultaneousDiag`, `metricIntersect`, `accumMetricTensor`, `lahMetricTensorNonFlow`, `lahMetricTensorFlow`, `nagumoTravelingWave_pde`, `arcLengthMonitor1D` |
| §2 (Eqs. (1)–(3)), §4 (Eqs. (13)–(19)), §4.1 (Eq. (20)) | `Papers/arxiv_2502_09754/EnsembleDA.lean` | `daForecastStep`, `normalizedAnomalyMatrix`, `esrfPrecisionMatrix_zero_eq_etkfPrecision`, `etkfWeight_woodbury_eq`, `enkfAnalysisUpdate_eq_etkfAnalysisUpdate`, `letkfGlobalUpdate`, `coupledMultiLETKFUpdate`, `mtLocalizationRadius_bounds` |
| §4.2 (Eqs. (21)–(22)), §5.1 (Eqs. (29)–(32)) | `Papers/arxiv_2502_09754/MeshDensity.lean` | `symmMatrixAbs`, `hessianMetricTensor`, `pointObsMetricTensor`, `elementAvgMetric`, `IsEquidistributed`, `isElementAligned_iff_isElementDualAligned`, `meshingEnergyFunctional_ge_and_eq_iff` |
| §4.2.1, Appendix A ($P^1$ interpolation & element Jacobians) | `Papers/arxiv_2502_09754/SimplexInterp.lean` | `simplexP1Interp`, `simplexJacobianMatrix`, `simplexJacobianMatrix_eq_affineGradMatrix`, `abs_sub_simplexP1Interp_le_trace`, `sqrt_setIntegral_sub_simplexP1Interp_sq_le_symmMatrixAbs` |
| §4.1 (Remark 1); §4.2.1 (Eqs. (23)–(26), (28)) | `Papers/arxiv_2502_09754/NonlocalObs.lean` | `nonlocalObsOp`, `localNonlocalObsOp`, `simplexCentroidQuad`, `abs_nonlocalObsOp_sub_simplexCentroidQuad_le_of_piecewise_affine`, `gaussianKernel`, `integral_gaussianKernel_eq_one`, `nonlocalExactSupportPatch`, `anisotropicMetricNeighborhood` |
| §4.2.1 (Eq. (27)), Appendix A | `Papers/arxiv_2502_09754/GoalOrientedMetric.lean` | `nonlocalInterpError`, `nonlocalAuxMatrix`, `nonlocalGoalMetricTensor`, `nonlocalCentroidError_le_regularizedTraceSum`, `repaired_appendixA_exponent_matching`, `not_appendixA_paperBeta_matching_dim1`, `nonlocalTraceBound_ge_and_eq_iff` |
| §6.1–§6.3 (Eqs. (33)–(39)), Appendix B | `Papers/arxiv_2502_09754/ModelDiscretizations.lean` | `burgers2D_conservation_flux`, `burgersQuarterObs1`, `sweMechHead_nondim_eq`, `sweCombinedMetric`, `oddReflect`, `stormTrackerViscosity`, `advectionLinearSplit_error`, `IsCoupledKSESolution`, `kseMovingObs`, `nonuniformDiff4Iter_eq_expanded`, `nonuniformDiff2_taylor_le` |
| End-to-end adaptive-mesh nonlocal DA synthesis | `Papers/arxiv_2502_09754/Synthesis.lean` | `methodACommonMetric`, `lahNonlocalGoalMetricNonFlow`, `support_subset_dynamic_nonlocalClosedBall`, `nonlocalQuadMatrix`, `nonlocalCycleEnkf_eq_etkf_and_letkf`, `sum_abs_nonlocalObsOp_sub_nonlocalQuadMatrix_le`, `unitSquare2D_adaptiveNonlocalDABenchmark` |
