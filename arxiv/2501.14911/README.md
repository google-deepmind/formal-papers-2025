# Goal-Oriented Real-Time Bayesian Inference for Linear Autonomous Dynamical Systems With Application to Digital Twins for Tsunami Early Warning

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Stefan Henneking, Sreeram Venkat, Omar Ghattas
- **Source**: `arXiv:2501.14911v2` (Journal of Computational Physics, DOI: `10.1016/j.jcp.2026.114682`; staged from the CC BY 4.0 arXiv LaTeX archive `JCP-tsunami-paper.tex` without an `arxiv_metadata.json` version stamp)
- **Umbrella Module**: `Papers.arxiv_2501_14911` (`Papers/arxiv-2501.14911.lean`)
- **Axiom Profile**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`s, zero imported megatheorems, and zero open-conjecture hypotheses

## Formalization Notes

Note on source version: the source archive was staged from the CC BY 4.0 arXiv LaTeX archive (`JCP-tsunami-paper.tex`, DOI: `10.1016/j.jcp.2026.114682`) without an explicit `vN` stamp in `NOTICE`. All line numbers below refer to that compiled `.tex` archive.

### 1. Spatial Block-Diagonal vs. General Stationary (Block-Toeplitz) Prior Covariance for $\mathbf{G}^*$ and $\mathbf{G}_q^*$

- **Source location**:
  - `JCP-tsunami-paper.tex`, Section 4 (Phase 2):
    > *"However, many times the elliptic PDE operator whose inverse generates the prior covariance may itself be time-invariant (we use one such example in Section 5), so that the matrix $\mathbf{G}^* \coloneq \boldsymbol{\Gamma}_{\mathrm{prior}} \mathbf{F}^*$ is also block Toeplitz."*
  - `JCP-tsunami-paper.tex`, Section 4 (Phase 3):
    > *"In the case of a time-invariant prior, we can use the same trick as in computing $\mathbf{G}^*$ ... by precomputing the block Toeplitz matrix $\mathbf{G}_q^* \coloneq \boldsymbol{\Gamma}_{\mathrm{prior}} \mathbf{F}_q^*$ via $N_q \sim 10$ prior solves..."*
  - `JCP-tsunami-paper.tex`, Section 5 and fn. 8 (the first footnote of Section 5):
    Section 5 clarifies that the numerical-example prior *"has time-invariant parameters $\alpha_1$ and $\alpha_2$, and it uses spatial correlation only, leading to a shift-invariant prior covariance matrix with block-diagonal structure"*, while fn. 8 writes *"The shift invariance of the prior covariance $\boldsymbol{\Gamma}_{\mathrm{prior}}$ enables efficient matvecs with $\mathbf{G}^* \coloneq \boldsymbol{\Gamma}_{\mathrm{prior}} \mathbf{F}^*$ and $\mathbf{G}_q^* \coloneq \boldsymbol{\Gamma}_{\mathrm{prior}} \mathbf{F}_q^*$ by precomputing and storing $\mathbf{G}^*$ and $\mathbf{G}_q^*$ as block Toeplitz matrices."*
- **Mathematical note**:
  In general matrix algebra, the product of two Toeplitz (or block-Toeplitz) matrices need not be Toeplitz because finite-horizon boundary truncation breaks shift invariance when both factors have off-diagonal temporal entries. Specifically, if $\boldsymbol{\Gamma}_{\mathrm{prior}}$ is symmetric positive definite and block Toeplitz (stationary in time) with nonzero lag-1 temporal covariance blocks, $\mathbf{G}^* = \boldsymbol{\Gamma}_{\mathrm{prior}} \mathbf{F}^*$ can fail to be block Toeplitz even for a scalar causal LTI operator $\mathbf{F}$. The block-Toeplitz property of $\mathbf{G}^*$ and $\mathbf{G}_q^*$ (and their exact reconstruction from $N_d$ resp. $N_q$ spatial solves on the last block column) holds when $\boldsymbol{\Gamma}_{\mathrm{prior}} = \mathbf{I}_{N_t} \otimes \boldsymbol{\Gamma}_{\mathrm{spatial}}$ is time-invariant *and* temporally uncorrelated (block-diagonal across time steps), matching the concrete prior used in Section 5.
- **Lean counterexample**:
  `Papers.arxiv_2501_14911.not_isBlockToeplitz_temporalPrior_mul_p2o_transpose` in `Papers/arxiv_2501_14911/NumericalExample.lean` takes $N_t = 2$, $N_w = N_m = N_d = 1$, autonomous LTI matrices $A = B = C = [1]$ (so $\mathbf{F} = \begin{bmatrix} 1 & 0 \\ 1 & 1 \end{bmatrix}$ is block lower-triangular Toeplitz), and symmetric positive-definite block-Toeplitz prior covariance
  $$\boldsymbol{\Gamma}_{\mathrm{prior}} = \begin{bmatrix} 2 & 1 \\ 1 & 2 \end{bmatrix},$$
  for which
  $$\mathbf{G}^* = \boldsymbol{\Gamma}_{\mathrm{prior}} \mathbf{F}^{\mathsf T} = \begin{bmatrix} 2 & 1 \\ 1 & 2 \end{bmatrix} \begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix} = \begin{bmatrix} 2 & 3 \\ 1 & 3 \end{bmatrix}$$
  has diagonal entries $(\mathbf{G}^*)_{0,0} = 2 \neq 3 = (\mathbf{G}^*)_{1,1}$, giving a counterexample to `Matrix.IsBlockToeplitz (priorAdjMap Γprior F)`.
- **Amended statement in Lean**:
  `Papers.arxiv_2501_14911.isBlockToeplitz_spatialPrior_mul_transpose`, `Papers.arxiv_2501_14911.isBlockToeplitz_spatialPrior_mul_p2o_transpose`, and `Papers.arxiv_2501_14911.spatialPrior_mul_p2o_transpose_eq_of_lastBlockCol` in `Papers/arxiv_2501_14911/OfflineOnlineFramework.lean` state the sharp sufficient condition $\boldsymbol{\Gamma}_{\mathrm{prior}} = \mathbf{I}_{N_t} \otimes \boldsymbol{\Gamma}_{\mathrm{spatial}}$. Note that all Sherman–Morrison–Woodbury, Cholesky, `d2qMap`, and Phase 4 online identities (`posteriorCov_eq_woodbury_priorAdj`, `qoiPostCov_eq_fast`, `d2qMap_eq_fast`, `onlineMapPoint_eq_mapPoint`, `onlineQoIPredict_eq_qoiMapPoint`) hold unconditionally for arbitrary positive-definite $\boldsymbol{\Gamma}_{\mathrm{prior}}$ without assuming block-diagonal structure.

### 2. Seafloor Velocity Sign Convention in `IsClassicalFwdAcousticGravity`

- **Source location**: `JCP-tsunami-paper.tex`, Section 3 (`\label{eq:fwd-pde}`): the paper writes the seafloor boundary condition as $u \cdot n = -\partial_t b$ with parameter $m \coloneqq \partial_t b$.
- **Convention in Lean**: `Papers.arxiv_2501_14911.IsClassicalFwdAcousticGravity` in `Papers/arxiv_2501_14911/AcousticGravityPDE.lean` writes `⟪u t x, Ω.outwardNormal x⟫_ℝ = m t x` on $\partial\Omega_{\mathrm b}$, adopting the sign convention $m \coloneqq -\partial_t b$ (outward normal seafloor velocity).

## Source & Attribution

- **Title**: *Goal-Oriented Real-Time Bayesian Inference for Linear Autonomous Dynamical Systems With Application to Digital Twins for Tsunami Early Warning*
- **Author(s)**: Stefan Henneking, Sreeram Venkat, Omar Ghattas
- **Copyright**: Copyright © 2026 Stefan Henneking, Sreeram Venkat, Omar Ghattas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.14911 (`arXiv:2501.14911`); DOI: https://doi.org/10.1016/j.jcp.2026.114682
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical framework, continuous coupled acoustic-gravity PDE equations, finite-dimensional linear-Gaussian Bayesian inverse theory, 4-phase offline–online computational identities, and Section 5 model ingredients of `arXiv:2501.14911` in Lean 4:

1. **Continuous and Discrete LTI Dynamical Systems (`LTIModel.lean`, Section 2)**:
   - Continuous-time LTI state-output and QoI systems over Banach spaces via strongly continuous semigroups (`TauCeti.Semigroups.StronglyContinuousSemigroup`), Duhamel mild and classical variation-of-constants representations (`contLtiOutput_eq_duhamel`, `contLtiOutput_eq_duhamel_of_classical`), superposition subtracting the unforced orbit, and continuous time-shift invariance (`contLtiOutput_zeroInit_shift`, `contLtiQoI_zeroInit_shift`).
   - Discrete-time LTI state/observable/QoI recurrences (`discreteLtiState`, `discreteLtiObs`, `discreteLtiQoI`), convolution sums, block lower-triangular Toeplitz parameter-to-observable (`p2oMatrix`) and parameter-to-QoI (`p2qMatrix`) operators (`isBlockToeplitz_p2oMatrix`, `isBlockLowerTriangular_p2oMatrix`), Forward Euler (`eulerLtiTransition`, `eulerLtiInput`) and 4-stage Runge–Kutta (`rk4LtiTransition`, `rk4LtiInput`, `rk4Step_linearLti_eq`) time-stepping matrices, and multi-rate subsampled QoI operators (`stridedP2QMatrix`, `stridedP2QMatrix_mulVec_eq_subsampled`).
2. **Linear-Gaussian Bayesian Inversion and Goal-Oriented Prediction (`BayesianInverse.lean`, Section 2)**:
   - Posterior Hessian $\mathbf{H} = \mathbf{F}^* \boldsymbol{\Gamma}_{\mathrm{noise}}^{-1} \mathbf{F} + \boldsymbol{\Gamma}_{\mathrm{prior}}^{-1}$, posterior covariance $\boldsymbol{\Gamma}_{\mathrm{post}} = \mathbf{H}^{-1}$, negative log-posterior objective, and MAP estimator $\mathbf{m}_{\mathrm{map}}$, with positive definiteness, exact completion of squares (`negLogPosterior_eq_min_add_quad`), and strict global uniqueness (`eq_mapPoint_of_negLogPosterior_le`, `negLogPosterior_mapPoint_lt_of_ne`).
   - Normalized multivariate Gaussian density Bayes identity (`multivariateGaussianPDFReal_likelihood_mul_prior`) and measure-theoretic regular conditional distribution (`condDistrib_linearGaussian`) via `ProbabilityTheory.condDistrib`.
   - Goal-oriented QoI prior and posterior Gaussian push-forwards (`map_qoi_priorGaussian`, `map_qoi_posteriorGaussian`, `condDistrib_qoi_linearGaussian`).
3. **Coupled Acoustic-Gravity Wave PDEs, Energy Conservation, Duality, and 3D Witness (`AcousticGravityPDE.lean`, `AcousticGravityEnergy.lean`, `AcousticGravityWaveWitness.lean`, Section 3 & Section 5)**:
   - Seawater parameters ($\rho, K, g > 0$, sound speed $c = \sqrt{K/\rho}$, impedance $Z = \rho c$), partitioned ocean domains (`OceanDomain`, `IsWellPosedOceanDomain`) instantiated on the 3D test cuboid $\Omega = (0, 128) \times (0, 128) \times (0, 4)$ (`testOceanDomain`), sea-bottom pressure observation operator (`seaBottomPressureObs`), sea-surface wave QoI operator (`seaSurfaceWaveObs`), and classical forward (`IsClassicalFwdAcousticGravity`) and adjoint p2o/p2q (`IsClassicalAdjP2O`, `IsClassicalAdjP2Q`) PDE systems.
   - Pointwise acoustic energy law (`hasDerivAt_acousticEnergyDensity`), time-reversal equivalence (`isClassicalFwdAcousticGravity_timeReverseAdj_iff`), pointwise forward–adjoint Lagrange identities (`hasDerivAt_lagrangeDensity`, `hasDerivAt_lagrangeDensity_p2q`), 3D box divergence theorem (`integral_pointwiseDiv_box`), integrated total energy dissipation $\frac{d}{dt} E_{\mathrm{tot}}(t) = -Z^{-1} \int_{\partial\Omega_{\mathrm a}} p^2 \, dS \le 0$ (`hasDerivAt_boxTotalEnergy_of_unforced`), vanishing of unforced homogeneous solutions (`boxTotalEnergy_eq_zero_of_unforced`), and spatial Green duality (`hasDerivAt_boxLagrangePairing`).
   - Explicit $C^\infty$ compactly supported 3D radial spherical wave solution on `testOceanDomain` (`isClassicalFwdAcousticGravity_sphericalWave`) with strictly nonzero bottom pressure and seafloor normal-velocity forcing (`sphericalWavePress_active`, `sphericalWaveBottomSrc_active`).
4. **4-Phase Offline–Online Real-Time Framework (`OfflineOnlineFramework.lean`, Section 4)**:
   - Single-DFT-array forward and transpose block-Toeplitz matvecs (`p2oMatrix_mulVec_eq_fft`, `p2oMatrix_transpose_mulVec_eq_fft`, `p2qMatrix_mulVec_eq_fft`, `p2qMatrix_transpose_mulVec_eq_fft`) via `2 N_t` block-circulant embedding and `Matrix.posDFTMatrix`.
   - Phase 1 reconstruction of `p2oMatrix` and `p2qMatrix` from $N_d$ (resp. $N_q$) terminal-time adjoint impulse solves (`p2oMatrix_eq_of_lastRow_adjoint`, `p2qMatrix_eq_of_lastRow_adjoint`).
   - Phase 2 data-space covariance $\mathbf{K} = \boldsymbol{\Gamma}_{\mathrm{noise}} + \mathbf{F} \boldsymbol{\Gamma}_{\mathrm{prior}} \mathbf{F}^*$, positive definiteness, Cholesky factorization $\mathbf{L} \mathbf{L}^{\mathsf T} = \mathbf{K}$ (`dataCovarianceCholesky_mul_transpose`), two-step triangular solve (`cholesky_solve_eq_dataCovariance_inv_mulVec`), Sherman–Morrison–Woodbury identities (`posteriorCov_eq_woodbury`, `posteriorCov_eq_woodbury_priorAdj`), block-Toeplitz preservation and $N_d$-solve reconstruction for spatially correlated block-diagonal priors $\mathbf{I}_{N_t} \otimes \boldsymbol{\Gamma}_{\mathrm{spatial}}$ (`isBlockToeplitz_spatialPrior_mul_transpose`, `spatialPrior_mul_p2o_transpose_eq_of_lastBlockCol`), and precomputable prior-mean shift `mapPointPriorContrib_eq`.
   - Phase 3 fast QoI covariance (`qoiPostCov_eq_fast`), data-to-QoI operator $\mathbf{Q}$ (`d2qMap_eq_fast`), and Phase 4 exact online parameter and direct QoI forecast identities (`onlineMapPoint_eq_mapPoint`, `onlineQoIPredict_eq_qoiMapPoint`).
5. **Section 5 Test Configuration, Elliptic Robin Prior, and 3-Gaussian Source (`NumericalExample.lean`, Section 5)**:
   - Bi-Laplacian / Matérn-type inverse elliptic prior $\boldsymbol{\Gamma}_{\mathrm{prior}} = (\alpha_1 I_h - \alpha_2 \Delta_h)^{-2}$ (`ellipticPriorCov`, `posDef_ellipticPriorCov`), 1D and 2D Kronecker-sum Robin negative Laplacians (`robinLaplacian1D`, `robinLaplacian2D`, `posDef_spatiotemporalRobinPrior2D`), and bridge to `Matrix.poissonP1Stiffness`.
   - Exact $7 \times 7 = 49$ seafloor sensor (`testSensorLoc_mem_bottom`) and $4 \times 4 = 16$ sea-surface QoI (`testQoILoc_mem_surface`) coordinates in `testOceanDomain`, plus spatiotemporal dimension identities (`testConfig_dimensions`).
   - Three-Gaussian seafloor velocity source (`seafloorDeformationRate`) with Table 1 parameters and closed-form time integral over $[0, T]$ for $T \ge 20$ (`integral_seafloorDeformationRate`), end-to-end joint witness (`endToEnd_tsunamiDigitalTwin_witness`), and stationary-prior counterexample (`not_isBlockToeplitz_temporalPrior_mul_p2o_transpose`; see `## Formalization Notes`).

### Out-of-Scope Material

The following computational and background discussions in `arXiv:2501.14911` are outside the scope of this formalization:
- Infinite-dimensional function-space Gaussian measure theory (passing references in Sections 2 and 5 to Stuart 2010 and Ghattas & Willcox 2021; the paper itself formulates Bayes' rule in finite dimensions after discretization in Section 2, line 136).
- Concrete 3rd-order $H^1$-conforming / 2nd-order $L^2$-discontinuous hexahedral finite-element assembly in `MFEM` (cited from Henneking et al. 2025 in Section 5, lines 57–62).
- Empirical supercomputer wall-clock timings, GPU memory footprints, singular-value decay plots, and noisy synthetic inversion error tables on TACC's *Stampede3*, *Lonestar6*, and *Frontera* clusters (Section 4 complexity estimates and Section 5 Tables 2–3, Figures 2–5).

## Section-to-Module Mapping

| Paper Section | Source File | Lean Module(s) |
|:--- |:--- |:--- |
| Section 2: LTI & Discrete LTI Systems | `JCP-tsunami-paper.tex` (`\eq{LTI}`–`\eq{p2o}`, `\eq{LTI-qoi}`, `\eq{p2q}`) | `Papers/arxiv_2501_14911/LTIModel.lean` |
| Section 2: Bayesian & Goal-Oriented Inference | `JCP-tsunami-paper.tex` (`\eq{mmap-problem}`–`\eq{qoi-posterior}`) | `Papers/arxiv_2501_14911/BayesianInverse.lean` |
| Section 3: Acoustic-Gravity Forward & Adjoint PDEs | `JCP-tsunami-paper.tex` (`\eq{fwd-pde}`, `\eq{adj-pde}`, `\eq{adj-p2o-bc}`, `\eq{adj-p2q-bc}`) | `Papers/arxiv_2501_14911/AcousticGravityPDE.lean`, `Papers/arxiv_2501_14911/AcousticGravityEnergy.lean`, `Papers/arxiv_2501_14911/AcousticGravityWaveWitness.lean` |
| Section 4: FFT Matvecs & Phases 1–4 | `JCP-tsunami-paper.tex` (`\eq{map-point}`–`\eq{real-time-qoi}`) | `Papers/arxiv_2501_14911/OfflineOnlineFramework.lean` |
| Section 5: Elliptic Prior, 3D Domain & 3-Gaussian Source | `JCP-tsunami-paper.tex` (`\eq{prior-cov}`, `\fig{domain}`, `\eq{source-example}`–`\tab{seafloor-gaussians}`) | `Papers/arxiv_2501_14911/NumericalExample.lean` |
