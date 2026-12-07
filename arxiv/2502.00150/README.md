# Optimal sensor placement under model uncertainty in the weak-constraint 4D-Var framework

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Optimal sensor placement under model uncertainty in the weak-constraint 4D-Var framework* (`arXiv:2502.00150`, source date 2025-12-22).

## Source & Attribution

- **Title**: *Optimal sensor placement under model uncertainty in the weak-constraint 4D-Var framework*
- **Author(s)**: Alen Alexanderian, Hugo Díaz, Vishwas Rao, Arvind K. Saibaba
- **Copyright**: Copyright © 2025 Alen Alexanderian, Hugo Díaz, Vishwas Rao, Arvind K. Saibaba (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.00150 (`arXiv:2502.00150v3`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, lemmas, algorithms, and model constructions in the compiled source (`WC_OED_SensorPlacement.tex`, Sections 1–7) are formalized inside `namespace Papers.arxiv_2502_00150` and proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Numerical experiments (`6numerical.tex`)**: Section 6's discrete 1D heat equation and 2D advection-diffusion Galerkin finite element discretizations, elliptic priors, sample/nugget and isotropic model-error covariances, non-vacuous intended-domain assimilation witnesses (`heat1DWitness` and `advectionDiffusion2DWitness`), and vanishing-model-error convergence (`tendsto_advectionDiffusion2DWitness_wcCriterion_sub_scCriterion`) are formalized constructively. Empirical floating-point timings, Monte Carlo histogram comparisons, and plots (Tables 1–6 and Figures 1–6) are numerical simulation outputs rather than deductive mathematical claims.
- **Source discrepancies**: Minor sign, index, inertia, transpose, velocity-field, and singular-value lower-bound discrepancies identified in the preprint are formally documented and repaired—with explicit counterexample theorems proved under standard Lean axioms—in [Formalization Notes](#formalization-notes).

## Module Map

- [AssimilationSetup.lean](Papers/arxiv_2502_00150/AssimilationSetup.lean) (`2back.tex`, Sections 2.1–2.2):
  `LinearGaussianAssimilation`, `evolutionOp`, `trajectoryDiffOp`, `trajectoryPropagatorOp`, `det_trajectoryDiffOp`, `modCov`, `priorMean`, `priorCov`, `map_propagator_modMeasure`, `wcObjective`, `wcPostPrecision`, `wcPostCov`, `wcPostMean`, `wcObjective_sub_min`, `scObjective`, `scPostPrecision`, `scPostCov`, `scPostMean`, `scObjective_sub_min`.
- [ExpectedInformationGain.lean](Papers/arxiv_2502_00150/ExpectedInformationGain.lean) (`3eig.tex`, Sections 3.1–3.2):
  `linearGaussian_eig_eq_neg_half_log_det`, `wcExpectedInfoGain_eq_neg_half_log_det`, `wcCriterion_eq_two_mul_eig`, `precondObsMatrix`, `wcCriterion_eq_precond_log_det`, `wcCriterion_eq_log_det_one_add_mul_transpose`, `wcCriterion_eq_log_det_one_add_transpose_mul`, `wcCriterion_eq_unprecond`, `saddleMatrixI`, `saddleMatrixI_congruence`, `abs_det_saddleMatrixI`, `wcCriterion_eq_saddleI`, `saddleMatrixII`, `saddleMatrixII_congruence`, `abs_det_saddleMatrixII`, `wcCriterion_eq_saddleII`.
- [SensorSelection.lean](Papers/arxiv_2502_00150/SensorSelection.lean) (`3eig.tex`, Section 3.3):
  `SensorSelection`, `SensorSelection.toMatrix`, `SensorSelection.spatioTemporalMatrix`, `LinearGaussianAssimilation.IsHomoscedasticDiagNoise`, `LinearGaussianAssimilation.wcCriterionSelected`, `LinearGaussianAssimilation.wcCriterionSelected_le_wcCriterion`, `LinearGaussianAssimilation.wcCriterionSelected_mono`.
- [StrongConstraintComparison.lean](Papers/arxiv_2502_00150/StrongConstraintComparison.lean) (`3eig.tex`, Section 3.4):
  `LinearGaussianAssimilation.scExpectedInfoGain`, `scExpectedInfoGain_eq_klDiv_integral`, `scCriterion`, `scCriterionSelected`, `unweightedObsPropagatorOp`, `wcCriterion_sub_scCriterion_bounds`, `tendsto_wcCriterion_sub_scCriterion_zero`, `IsHomoscedasticDiagNoise.scCriterionSelected_eq_log_det`, `IsHomoscedasticDiagNoise.wcCriterionSelected_sub_sc_bounds`, `IsHomoscedasticDiagNoise.wcCriterionSelected_sub_sc_le_uniform`, `IsHomoscedasticDiagNoise.optimal_wcCriterionSelected_gap`, `IsHomoscedasticDiagNoise.optimal_wc_gap_le_uniform`.
- [TraceEstimation.lean](Papers/arxiv_2502_00150/TraceEstimation.lean) (`2back.tex` §2.3 & `4eval.tex`, Section 4):
  `absLog`, `log_abs_det_eq_trace_cfc_absLog`, `LinearGaussianAssimilation.wcCriterion_eq_trace_precond`, `wcCriterion_eq_trace_unprecond`, `wcCriterion_eq_trace_saddleI`, `wcCriterion_eq_trace_saddleII`, `matrixInertia_saddleMatrixI`, `matrixInertia_saddleMatrixII`, `eigHutchinsonEst`, `eigHutchinsonSampleEst`, `integral_eigHutchinsonSampleEst_eq_trace_rademacher`, `variance_eigHutchinsonEst_rademacher`, `measureReal_abs_eigHutchinsonSampleEst_sub_trace_ge_le_rademacher`, `slqSingleEst`, `slqSampleEst`, `slqSingleEst_poly_eq_quadForm`, `integral_slqSampleEst_poly_eq_trace_rademacher`, `nystromMatrixApprox`, `nystromMatrixApprox_le`, `nystromMatrixApprox_mul_self`, `nystromMatrixApprox_eq_self_of_rank_eq`, `xNysTraceEst`, `xNysTraceEst_nonneg`.
- [SubsetSelection.lean](Papers/arxiv_2502_00150/SubsetSelection.lean) (`5subset.tex`, Section 5 deterministic GKS):
  `LinearGaussianAssimilation.snapshotObsBlock`, `reshapedObsMatrix`, `precondObsMatrix_mul_spatioTemporal_block`, `log_det_one_add_svd_bounds`, `gksSelect`, `gksSnapshotObsBlock_eigbound`, `alg1GksSensorPlacement`, `alg1GksSensorPlacement_reshaped_eigbound`, `exists_wcOptimal_sensorSelection`, `wcCriterionSelected_svd_bounds`, `isUnit_submatrix_V_transpose_mul_spatioTemporal_iff_rank`.
- [RandomizedSubsetSelection.lean](Papers/arxiv_2502_00150/RandomizedSubsetSelection.lean) (`5subset.tex`, Section 5 RAF-OED):
  `LinearGaussianAssimilation.rafSketch`, `rafSketchReshaped`, `rafSketchProd_transpose_eq`, `rafSketch_transpose_eq`, `selectedPrecondCols`, `sketchedSelectedCols`, `sketchedSelectedCols_eq_mul_selectedPrecondCols`, `singularValue_mul_le_singularValue_mul_spectralNorm`, `minSingularValue_mul_singularValue_le_mul`, `singularValue_div_spectralNorm_pinv_le_mul`, `measurePreserving_mul_right_scaledGaussianMatrix`, `sqrt_sub_sqrt_le_integral_norm_stdGaussian_sub`, `measureReal_stdGaussianMatrix_extreme_singularValues`, `measureReal_scaledGaussianMatrix_mul_singularValues`, `measureReal_scaledGaussianMatrix_mul_singularValue_sandwich_eps`, `LinearGaussianAssimilation.rafOed_singularValues_concentration`.
- [NumericalModels.lean](Papers/arxiv_2502_00150/NumericalModels.lean) (`6numerical.tex`, Section 6 & discrepancy witnesses):
  `GalerkinFEMPair`, `backwardEulerStep`, `ellipticPriorCov`, `nuggetCov`, `sampleCov`, `heat1DAssimilation`, `heat1DWitness`, `advectionDiffusionMatrix`, `isUnit_advectionDiffusionMatrix_of_skew`, `advectionDiffusionStep`, `advectionDiffusion2DAssimilation`, `advectionDiffusion2DWitness`, `tendsto_advectionDiffusion2DWitness_wcCriterion_sub_scCriterion`, plus source-discrepancy counterexamples.
- Root export: [../arxiv_2502_00150.lean](Papers/arxiv_2502_00150/).

## Building and Verification

From the repository root:

```bash
lake build
lake exe axioms --module Papers.arxiv_2502_00150
```

## Formalization Notes

This section records verified mathematical and typographical discrepancies in the compiled LaTeX source of Alen Alexanderian, Hugo Díaz, Vishwas Rao, and Arvind K. Saibaba, *Optimal sensor placement under model uncertainty in the weak-constraint 4D-Var framework* (`arXiv:2502.00150`, source date 2025-12-22), together with their formal counterexamples and repairs in `Papers.arxiv_2502_00150` (all proved under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`).

### 1. Reversed Singular-Value Lower Bound in RAF-OED Concentration

- **Source location**: `5subset.tex`, lines 100 and 102.
- **Printed statement**: Following Vershynin (*High-Dimensional Probability*, Section 7.3), the lower singular-value concentration bounds for $\widetilde{Y} = \Omega C$ are printed as
  $$\frac{\sigma_j(C)}{1 - \sqrt{K/D} - t} \le \sigma_j(\widetilde{Y}) \le \sigma_j(C)\left(1 + \sqrt{\frac{K}{D}} + t\right)$$
  and
  $$\frac{\sigma_j(C)}{1 - \varepsilon} \le \sigma_j(\widetilde{Y}) \le \sigma_j(C)(1 + \varepsilon)$$
  for $0 < \varepsilon, \delta < 1$.
- **Discrepancy**: Dividing by $1 - \varepsilon \in (0, 1)$ increases the lower bound above $\sigma_j(C)$, making the stated interval $[\sigma_j(C)/(1-\varepsilon),\, (1+\varepsilon)\sigma_j(C)]$ empty whenever $\sigma_j(C) > 0$ and $0 < \varepsilon < 1$ (since $(1-\varepsilon)(1+\varepsilon) = 1 - \varepsilon^2 < 1$). From $\sigma_{\min}(\Omega U_C) \sigma_j(C) \le \sigma_j(\Omega C)$ and $\sigma_{\min}(\Omega U_C) \ge 1 - \sqrt{K/D} - t \ge 1 - \varepsilon$, the factor $(1 - \varepsilon)$ multiplies $\sigma_j(C)$ in the numerator rather than dividing it.
- **Counterexamples & repair**:
  - Empty interval proved in `Papers.arxiv_2502_00150.erratum_vershynin_sandwich_empty` (`NumericalModels.lean`).
  - Concrete $2 \times 1$ / $1 \times 2$ sketch violating the printed lower bound while satisfying the Vershynin hypotheses proved in `Papers.arxiv_2502_00150.erratum_vershynin_sandwich_matrix_counterexample` (`NumericalModels.lean`).
  - Repaired bounds $(1 - \sqrt{K/D} - t)\sigma_j(C)$ and $(1 - \varepsilon)\sigma_j(C) \le \sigma_j(\widetilde{Y}) \le (1 + \varepsilon)\sigma_j(C)$ proved in `Papers.arxiv_2502_00150.measureReal_scaledGaussianMatrix_mul_singularValues`, `measureReal_scaledGaussianMatrix_mul_singularValue_sandwich_eps`, and `LinearGaussianAssimilation.rafOed_singularValues_concentration` (`RandomizedSubsetSelection.lean`).

### 2. Non-Divergence-Free 2D Cavity Velocity Field

- **Source location**: `6numerical.tex`, line 269.
- **Printed statement**: A "divergence-free velocity field" for the 2D advection-diffusion cavity problem on $\Omega = (-1, 1)^2$ is given as
  $$\mathbf{v}(x, y) = \begin{bmatrix} 2y(1 - x^2) \\ -2x(1 - y)^2 \end{bmatrix}.$$
- **Discrepancy**: Direct differentiation yields $\partial_x v_1 + \partial_y v_2 = -4xy + 4x(1 - y) = 4x(1 - 2y)$, which is nonzero away from $x = 0$ or $y = 1/2$ (for example, equal to $4$ at $(1, 0)$), and $v_2(x, -1) = -8x \neq 0$ violates no-normal-flow on the bottom boundary $y = -1$. The standard divergence-free cavity flow with vanishing normal velocity on all four sides of $[-1, 1]^2$ is $[2y(1 - x^2),\; -2x(1 - y^2)]^\top$.
- **Counterexample & repair**: `Papers.arxiv_2502_00150.erratum_2d_cavity_velocity_not_div_free` (`NumericalModels.lean`) proves both the exact divergence formula $4x(1 - 2y)$ for `cavityVelocityPrinted` and $\nabla \cdot \mathbf{v} = 0$ with zero boundary normal components for `cavityVelocityRepaired`. The discrete skew-symmetric advection matrix `q1Advection2D` reflects the divergence-free / zero-flux formulation.

### 3. Sylvester Inertia of the Saddle-Point Matrix $W_I$

- **Source location**: `4eval.tex`, line 21.
- **Printed statement**: The $3 \times 3$ block saddle-point matrix $W_I$ is said to have "$2 N_d$ positive and $N_m$ negative eigenvalues".
- **Discrepancy**: By the congruence factorization $W_I = L_I \operatorname{blkdiag}(\Gamma_{\mathrm{mod}}, \Gamma_R, -\Gamma_{\mathrm{post}}^{-1}) L_I^\top$ (Section 3.2, Saddle-Point formulation-I in `3eig.tex`), where $\Gamma_{\mathrm{mod}} \in \mathbb{R}^{N_d \times N_d}$, $\Gamma_R \in \mathbb{R}^{N_m \times N_m}$, and $\Gamma_{\mathrm{post}}^{-1} \in \mathbb{R}^{N_d \times N_d}$ are all positive definite, Sylvester's inertia law implies that $W_I$ has $N_d + N_m$ positive eigenvalues and $N_d$ negative eigenvalues (total order $2 N_d + N_m$).
- **Counterexample & repair**:
  - Concrete $(N_d = 2, N_m = 1)$ witness with $3$ positive ($3 \neq 2 N_d = 4$) and $2$ negative ($2 \neq N_m = 1$) eigenvalues proved in `Papers.arxiv_2502_00150.erratum_saddleI_inertia` (`NumericalModels.lean`).
  - General inertia formula proved in `LinearGaussianAssimilation.matrixInertia_saddleMatrixI` (`TraceEstimation.lean`).

### 4. Sign of the Additive Constant $C_I$ in Saddle-Point Formulation I

- **Source location**: `3eig.tex`, line 148, and `4eval.tex`, line 21.
- **Printed statement**: With $C_I := \log\det(\Gamma_R)$, the paper writes $\phi_{\mathrm{EIG}} = \log|\det W_I| + C_I$ and $\phi_{\mathrm{EIG}} = \operatorname{tr} f(W_I) + C_I$ ($f(x) = \log|x|$).
- **Discrepancy**: Since $|\det W_I| = \det(\Gamma_{\mathrm{mod}}) \det(\Gamma_R) \det(\Gamma_{\mathrm{post}}^{-1})$ and $\phi_{\mathrm{EIG}} = \log(\det(\Gamma_{\mathrm{mod}})\det(\Gamma_{\mathrm{post}}^{-1}))$, taking logarithms gives $\phi_{\mathrm{EIG}} = \log|\det W_I| - C_I = \operatorname{tr}(\widetilde{\log}(W_I)) - C_I$.
- **Counterexample & repair**:
  - Concrete counterexample with $C_I = \log 2 \neq 0$ proved in `Papers.arxiv_2502_00150.erratum_saddleI_sign` (`NumericalModels.lean`).
  - Exact identities proved in `LinearGaussianAssimilation.wcCriterion_eq_saddleI` (`ExpectedInformationGain.lean`) and `LinearGaussianAssimilation.wcCriterion_eq_trace_saddleI` (`TraceEstimation.lean`).

### 5. Missing $\ell = 0$ Observation Term in SC4D-Var Posterior Formulas

- **Source location**: `2back.tex`, lines 59–67, and `3eig.tex`, line 334.
- **Printed statement**: The displayed formulas for $\Gamma_{\mathrm{sc,post}}^{-1}$ and $u_{0,\mathrm{sc}}^{\mathrm{post}}$ (and the upper-left block sum in the proof of Proposition 3.2) start the sum at $\ell = 1$.
- **Discrepancy**: As explicitly noted in `2back.tex` line 45, the SC4D-Var objective $\mathcal{J}_{\mathrm{SC}}$ (`2back.tex:42`) and the SC4D-Var EIG criterion (`3eig.tex:274,279,294,304`) include $\ell = 0$, so the posterior precision and mean likewise sum over $0 \le \ell \le n_T$.
- **Counterexample & repair**:
  - Concrete counterexample with $n_T = 1, H_0 = I_1$ proved in `Papers.arxiv_2502_00150.erratum_sc4dvar_missing_zero_index` (`NumericalModels.lean`).
  - Repaired $0 \le \ell \le n_T$ sums used in `LinearGaussianAssimilation.scPostPrecision`, `scPostMean` (`AssimilationSetup.lean`), and `scCriterion_eq_log_det_one_add_Z_backgroundInitCov_Zt` (`StrongConstraintComparison.lean`).

### 6. Minor Typographical, Transpose, and Dimension Notes

The following local notation typos in the compiled source are repaired directly in the corresponding Lean definitions and theorem statements:

- `3eig.tex:267`: the outer expectation subscript in the SC4D-Var EIG definition is written $\mu_{\mathrm{pr}}$ rather than $\mu_{\mathrm{back}}$ (formalized over the pushforward marginal data distribution induced by `scPriorMeasure` in `scExpectedInfoGain_eq_klDiv_integral`).
- `3eig.tex:306`: the second factor of $\phi_{\mathrm{EIG}}^{\mathrm{SC}}(S)$ omits the transpose on $S$ (`S R_\ell^{-1/2} \cdots` vs. `S^\top R_\ell^{-1/2} \cdots`; repaired in `scCriterionSelectedMatrix`).
- `3eig.tex:345`: the second block diagonal matrix in the decomposition of $Z \Gamma_{\mathrm{mod}} Z^\top$ prints $\operatorname{blkdiag}(0, \Gamma_{\mathrm{pr}})$ in place of $\operatorname{blkdiag}(0, \Gamma_Q)$ (`modCov_eq_backgroundInitCov_add_modelErrorZeroInitCov`).
- `3eig.tex:369,374,384,389`: the Kronecker selection matrices are written $(I \otimes S) Z \operatorname{blkdiag}(0, \Gamma_Q) Z^\top (I \otimes S)^\top$; since $Z \in \mathbb{R}^{N_m \times N_d}$ and $I \otimes S \in \mathbb{R}^{N_m \times (n_T+1)k}$, the conformable product is $(I \otimes S)^\top Z \operatorname{blkdiag}(0, \Gamma_Q) Z^\top (I \otimes S)$ (`wcCriterionSelected_sub_sc_bounds`, `optimal_wcCriterionSelected_gap`).
- `3eig.tex:395-396`: in the decomposition of $\phi_{\mathrm{EIG}}(S^*_{\mathrm{WC}}) - \phi_{\mathrm{EIG}}(S^*_{\mathrm{SC}})$, the nonpositive term $\phi_{\mathrm{EIG}}^{\mathrm{SC}}(S^*_{\mathrm{SC}}) - \phi_{\mathrm{EIG}}(S^*_{\mathrm{SC}}) \le 0$ is omitted between $\alpha$ and $\beta$ (`optimal_wcCriterionSelected_gap` includes all three terms).
- `5subset.tex:16`: the single-snapshot GKS bound prints $\log\det(I + A_{n_T} S S^\top A_{n_T})$ instead of $\log\det(I + A_{n_T} S S^\top A_{n_T}^\top)$ (`gksSnapshotObsBlock_eigbound`).
- `5subset.tex:28,62,75,79,84,96-97`: snapshot counts are written $n_T$ for $n_T + 1$ (`(n_T + 1) n_s`, `D(n_T + 1) \times n_s`), the sketch row dimension is written $D \times N_n$ for $D \times N_d$, and the Kronecker product is written $S \otimes I$ for $I_{n_T + 1} \otimes S$ (`wcCriterionSelected_svd_bounds`, `selectedPrecondCols`, `sketchedSelectedCols`).
- `6numerical.tex:76,288,311`: the 1D time-invariant observation range writes $1 \le \ell \le n_T$ for $0 \le \ell \le n_T$, and the 2D backward-Euler time index range writes $0 \le n \le 200$ for $0 \le n \le 199$ (200 steps).
