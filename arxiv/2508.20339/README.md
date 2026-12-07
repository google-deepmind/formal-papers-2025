# Artificial Neural Network Solver for Fokker–Planck and Koopman Eigenfunctions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, operator identities, regression procedures,
physics-informed neural-network objectives, least-squares error analysis, and benchmark SDE systems
from `arXiv:2508.20339v1`.

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing the compiled TeX source
`sub1.tex` (with `shared.tex` and the accompanying Supplementary
Material) of Max Kreider, Peter J. Thomas, and Yao Li, *"Artificial neural network solver for
Fokker-Planck and Koopman eigenfunctions"*, `arXiv:2508.20339v1` (2025). Each note cites the exact
source location in `arXiv:2508.20339v1`, explains the mathematical adjustment used in the Lean 4
development, and identifies the corresponding counterexample or sharpness witness proved on
canonical carriers under standard Lean axioms in `namespace Papers.arxiv_2508_20339`.

---

### 1. Robustly Oscillatory Spectral-Gap Factor $\upsilon \ge 1$ (`sub1.tex`, Section 2, line 166)

- **Compiled source (`arXiv:2508.20339v1`, `sub1.tex`, line 166)**: Condition (iii) of the
  *robustly oscillatory* assumption states that all higher eigenvalues $\lambda'$ have more negative
  real parts than $\lambda_1$, written as $\Re[\lambda'] < \upsilon\,\Re[\lambda_1]$ with
  $0 < \upsilon \in \mathbb{R}$.
- **Discrepancy and formalization adjustment**: Since $\Re[\lambda_1] < 0$ by condition (i),
  multiplying by any $0 < \upsilon < 1$ yields $\upsilon\,\Re[\lambda_1] > \Re[\lambda_1]$, so the
  inequality $\Re[\lambda'] < \upsilon\,\Re[\lambda_1]$ allows higher eigenvalues to have strictly
  *less* negative real parts ($\Re[\lambda_1] < \Re[\lambda'] < \upsilon\,\Re[\lambda_1] < 0$) and
  therefore decay more slowly than the leading oscillatory pair. In `Spectrum.lean`,
  `IsRobustlyOscillatorySpec` strengthens $0 < \upsilon$ to $1 \le \upsilon$, under which
  `IsRobustlyOscillatorySpec.re_lt_re_one` proves $\Re[\lambda_n] < \Re[\lambda_1]$ for all
  $n \ge 3$ (satisfied with $\upsilon = 3$ by parabolic oscillator spectra in
  `isRobustlyOscillatorySpec_parabolic_witness`).
- **Counterexample in Lean**: `Papers.arxiv_2508_20339.not_more_negative_real_part_of_upsilon_lt_one`
  (`Papers/arxiv_2508_20339/Spectrum.lean`) proves that for every $0 < \upsilon < 1$, there exists
  an eigenvalue sequence `ev : ℕ → ℂ` satisfying `ev 0 = 0`, `(ev n).re < 0` for all $n \ge 1$,
  `(ev 1).im ≠ 0`, `ev 2 = star (ev 1)`, and `(ev n).re < υ * (ev 1).re` for all $n \ge 3$, while
  satisfying `¬ (ev n).re < (ev 1).re` for every $n \ge 3$.

---

### 2. Collocation Point Argument in the Step 5 Training-Data Loss (`sub1.tex`, Section 3.5, line 492)

- **Compiled source (`arXiv:2508.20339v1`, `sub1.tex`, lines 488–493)**: In the empirical neural
  network loss $J_{\mathscr{L}}(\chi)$, the two training-data sums over $i = 1, \dots, N_x$ on
  line 492 are written as
  $$\frac{1}{N_x}\sum_{i=1}^{N_x} \bigl(\mathcal{N}^R(\mathbf{y}_j; \chi) - \Re[\tilde{U}_{\lambda_n}(\mathbf{x}_i)]\bigr)^2 + \frac{1}{N_x}\sum_{i=1}^{N_x} \bigl(\mathcal{N}^I(\mathbf{y}_j; \chi) - \Im[\tilde{U}_{\lambda_n}(\mathbf{x}_i)]\bigr)^2,$$
  evaluating $\mathcal{N}^{R/I}$ at an unbound operator-point symbol $\mathbf{y}_j$ rather than at
  the $i$-th training collocation point $\mathbf{x}_i$.
- **Discrepancy and formalization adjustment**: Consistent with the continuous objective
  $\mathcal{F}_{\mathscr{L}}[U] = \int_{\mathcal{R}} \lvert\mathscr{L}[U](\mathbf{x}) - \tilde{\lambda}_n U(\mathbf{x})\rvert^2\,d\mathbf{x} + \int_{\mathcal{R}} \lvert U(\mathbf{x}) - \tilde{U}_{\lambda_n}(\mathbf{x})\rvert^2\,d\mathbf{x}$
  (Eq. (3.18), line 473) and the surrounding description (line 499), the empirical
  training-data sums evaluate the network at `X_pts i` ($\mathbf{x}_i$). This is formalized via
  `NeuralNetwork.dataLoss` in `annEigenpairLoss`, `annEigenpairLoss_forwardOpC_re_im`,
  `annEigenpairLoss_backwardOpC_re_im`, and `annEigenpairLoss_eq_zero_iff` in `NeuralSolver.lean`.
- **Counterexample in Lean**: `Papers.arxiv_2508_20339.erratum_step5_data_loss_point_mismatch`
  (`Papers/arxiv_2508_20339/NeuralSolver.lean`) proves that whenever two training targets satisfy
  `U_tilde 0 ≠ U_tilde 1`, evaluating any candidate function `U` at any single point `y_j` inside
  the two-point average yields a strictly positive residual, whereas a concrete two-output
  `Real.sigmoid` `NeuralNetwork.ANN` interpolating `U_tilde` at `X_pts` achieves exact zero
  `NeuralNetwork.dataLoss`.

---

### 3. Design-Matrix Transpose in the Observation Decomposition (`sub1.tex`, Section 4, Eq. (4.4), line 544)

- **Compiled source (`arXiv:2508.20339v1`, `sub1.tex`, line 544)**: Eq. (4.4) writes the vector of
  density observations as $\mathscr{Y} = \mathscr{X}^T \beta_0 + \mathscr{Y}_m + \mathscr{Y}_h$,
  where $\mathscr{X} \in \mathbb{R}^{N \times 2M}$ (lines 524–532) and $\beta_0 \in \mathbb{R}^{2M}$
  (line 539).
- **Discrepancy and formalization adjustment**: Since $\mathscr{X}^T$ has shape $2M \times N$ and
  $\beta_0$ has length $2M$, the product $\mathscr{X}^T \beta_0$ is undefined for $N \ne 2M$ and
  differs from the forward regression signal $\mathscr{X} \beta_0$ even when $N = 2M$. Supplement
  SM3 uses the untranposed forward model $\mathscr{Y} = \mathscr{X} \beta_0 + \mathscr{Y}_m + \mathscr{Y}_h$
  to derive $\beta - \beta_0 = (\mathscr{X}^T \mathscr{X})^{-1}\mathscr{X}^T(\mathscr{Y}_m + \mathscr{Y}_h)$,
  which is formalized in `lsq_error_decomposition` (`Papers/arxiv_2508_20339/HighModeError.lean`).
- **Counterexample in Lean**: `Papers.arxiv_2508_20339.erratum_y_decomposition_transpose`
  (`Papers/arxiv_2508_20339/HighModeError.lean`) exhibits a nonsingular square equipartition
  instance (`M = 1, N = 2`, `μ = ![-1]`, `ω = ![1]`) where `X_sqᵀ *ᵥ β₀ ≠ X_sq *ᵥ β₀` and
  `multipleOlsEstimate X_sq (X_sqᵀ *ᵥ β₀) ≠ β₀`, whereas `multipleOlsEstimate X (X *ᵥ β₀) = β₀`.

---

### 4. Binomial Density-Estimator Variance Factor and Gaussian Multiplier (`sub1.tex`, Section 4, lines 555–562)

- **Compiled source (`arXiv:2508.20339v1`, `sub1.tex`, lines 555–562)**: For the histogram forward
  density estimator $\tilde{\rho}_{f,i}(t_j) = \frac{1}{K \delta_i} B(K, \rho_{f,i}(t_j)\delta_i)$,
  line 558 writes its variance as $\rho_{f,i}(t_j)(1 - \rho_{f,i}(t_j)) / (K \delta_i)$, and lines
  560–562 write the Gaussian noise entry as
  $(\mathscr{Y}_m)_j \approx \frac{\rho_{f,i}(t_j)(1 - \rho_{f,i}(t_j))}{K \delta}\,\varepsilon_j$
  with standard normal $\varepsilon_j \sim \mathcal{N}(0, 1)$.
- **Discrepancy and formalization adjustment**:
  1. Because the cell-landing probability of each trajectory is $p = \rho_{f,i}(t_j)\delta_i \in [0, 1]$,
     $\operatorname{Var}(B(K, p) / (K\delta_i)) = \frac{p(1 - p)}{K\delta_i^2} = \frac{\rho_{f,i}(t_j)(1 - \rho_{f,i}(t_j)\delta_i)}{K\delta_i}$
     (proved in `variance_forwardDensityEst` and `variance_forwardDensityEst_density` in
     `MonteCarlo.lean`). Omitting $\delta_i$ inside $(1 - \rho_{f,i}(t_j)\delta_i)$ yields a
     strictly negative quantity whenever the probability density exceeds $1$ on a small cell of
     volume $\delta_i < 1/\rho_{f,i}(t_j)$.
  2. Multiplying a unit-variance normal variable $\varepsilon_j \sim \mathcal{N}(0, 1)$ by a scalar
     $d_j$ yields variance $d_j^2$, so matching target variance $v_j \ge 0$ requires standard-deviation
     amplitude $\sqrt{v_j}$ rather than $v_j$. Note that in Lemma 4.1 (`mcNoiseVec d ε`), treating the
     diagonal entries of $D$ directly as $\mathcal{O}(1)$ noise standard deviations (or $K^{-1/2}$-scaled
     amplitudes) preserves the exact trace identity $\mathbb{E}[\|\beta_m\|^2] = \operatorname{Tr}((\mathscr{X}^T\mathscr{X})^{-1}\mathscr{X}^T D^2 \mathscr{X}(\mathscr{X}^T\mathscr{X})^{-1})$
     proved in Supplement SM3 and formalized in `expected_mc_ols_error_eq_trace`.
- **Counterexamples in Lean**:
  - `Papers.arxiv_2508_20339.erratum_paper_variance_formula_neg`
    (`Papers/arxiv_2508_20339/MonteCarlo.lean`) constructs a genuine i.i.d. probability space on
    `EuclideanSpace ℝ (Fin 1)` with cell volume $\delta = 1/4$, density $\rho = 2$ (cell probability
    $p = \rho\delta = 1/2$), and $K = 10$, where `ProbabilityTheory.variance` of `forwardDensityEst`
    equals $\rho(1 - \rho\delta)/(K\delta) = 2/5 > 0$ while $\rho(1 - \rho)/(K\delta) = -4/5 < 0$.
  - `Papers.arxiv_2508_20339.erratum_var_vs_stdDev_scaling`
    (`Papers/arxiv_2508_20339/MonteCarlo.lean`) proves on `ProbabilityTheory.gaussianReal 0 1` that
    $\operatorname{Var}(d\,\varepsilon) = d^2$, so for $\rho = 1/2, \delta = 1/2, K = 10$
    ($d = 3/40$), $\operatorname{Var}(d\,\varepsilon) \ne d$ whereas
    $\operatorname{Var}(\sqrt{d}\,\varepsilon) = d$.

---

### 5. Lemma 4.1 Root-Mean-Square Formulation, Non-Zero Frequencies, and Multi-Mode Scaling (`sub1.tex`, Section 4, Lemma 4.1, lines 564–571, & Supplement SM3)

- **Compiled source (`arXiv:2508.20339v1`, `sub1.tex`, lines 564–571, and Supplement SM3)**:
  Lemma 4.1 states that if $0 > \mu_1 > \dots > \mu_M$, $\hat{\lambda}^\pm = \hat{\mu} \pm i\hat{\omega}$
  satisfies $\lvert\hat{\mu}\rvert > \lvert\mu_i\rvert$ and $\lvert\hat{\omega}\rvert > \lvert\omega_i\rvert$,
  $\{t_j\}_{j=1}^N$ is an equipartition of $[T_s, T_f]$ for $N$ sufficiently large, and
  $\{\varepsilon_i\}_{i=1}^N$ are i.i.d. standard normal random variables, then
  $$\|\beta - \beta_0\| \le \mathcal{O}\!\left(\lvert\mu_1 + \hat{\mu}\rvert^{-1} e^{(\hat{\mu} - \mu_1)T_s}\right) + \mathcal{O}\!\left(N^{-1/2} e^{-\mu_1 T_s}\right).$$
- **Discrepancies and formalization adjustments**:
  1. *Root-mean-square ($L^2(P)$) norm vs. samplewise bound*: Since i.i.d. standard normal variables
     $\varepsilon_j \sim \mathcal{N}(0, 1)$ have unbounded support on $\mathbb{R}^N$, no finite
     deterministic upper bound can hold pointwise across all $\omega \in \Omega$ (or almost surely).
     Supplement SM3 bounds the Monte Carlo error by computing the second moment
     $\mathbb{E}[\|\beta_m\|^2]$; accordingly, `ErrorBounds.lean` states the bound in root-mean-square
     ($L^2(P)$) norm $\bigl(\mathbb{E}[\|\cdot\|^2]\bigr)^{1/2}$.
  2. *Non-zero oscillatory frequencies $\omega_k \ne 0$ and fixed positive window length $L = T_f - T_s > 0$*:
     Each eigenpair contributes columns $e^{\mu_k t_j}\cos(\omega_k t_j)$ and
     $e^{\mu_k t_j}\sin(\omega_k t_j)$ to $\mathscr{X}$; if $\omega_k = 0$, the sine column is
     identically zero and $\mathscr{X}^T \mathscr{X}$ is singular for every $N$ (proved in
     `det_gramMatrix_lsqDesignMat_eq_zero_of_freq_zero` in `DesignConditioning.lean`). Uniform
     Riemann-sum convergence of $\frac{1}{N}\mathscr{X}_0^T \mathscr{X}_0$ to a strictly positive
     definite continuous Gram matrix holds on equipartitioned intervals $[T_s, T_s + L]$ of fixed
     window length $L > 0$ with $\omega_k \ne 0$ (`exists_uniform_normGramMat_lower_bound`).
  3. *Leading-mode vs. full $2M$-vector exponential factor in $T_s$*: In Supplement SM3,
     $\mathscr{X} = \mathscr{X}_0 \operatorname{diag}(e^{\mu_1 T_s} I_2, \dots, e^{\mu_M T_s} I_2)$,
     so the $k$-th mode block of $(\mathscr{X}^T \mathscr{X})^{-1}\mathscr{X}^T$ carries the factor
     $e^{-\mu_k T_s}$ (`multipleOlsEstimate_lsqDesignMat_eq_exp_neg_mul`). The stated exponent
     $e^{(\hat{\mu} - \mu_1)T_s}$ and $e^{-\mu_1 T_s}$ holds unconditionally for all $M \ge 1$ for
     the **first (leading) eigenmode** $(\beta_{\text{mode}\,1} - \beta_{0,\text{mode}\,1})$ — which
     is the mode extracted for the neural solver (line 574) — and is proved in
     `lemma_one_first_mode_rms_bound` (and instantiated on a non-degenerate $M = 2$ Gaussian product
     space in `lemma_one_intended_domain_witness`). For the **full $2M$-vector** when $M \ge 2$,
     since $0 > \mu_1 > \dots > \mu_M$ implies $-\mu_M > -\mu_1 > 0$, the $M$-th mode dominates as
     $T_s \to +\infty$; `lemma_one_full_vector_rms_bound` proves the sharp full-vector bound with
     $\lvert\mu_1 + \hat{\mu}\rvert^{-1} e^{(\hat{\mu} - \mu_M)T_s}$ and $N^{-1/2} e^{-\mu_M T_s}$
     (which coincides with Lemma 4.1's stated exponents when $M = 1$).
- **Counterexamples in Lean**:
  - `Papers.arxiv_2508_20339.erratum_lemma_one_unbounded_pointwise`
    (`Papers/arxiv_2508_20339/ErrorBounds.lean`) proves on `Measure.pi (fun _ : Fin 2 ↦ gaussianReal 0 1)`
    (`M = 1, N = 2, μ = ![-1], ω = ![1], T_s = 0, L = 1`) that for every real threshold `B`, the
    event `{ω_p | B < ‖multipleOlsEstimate X (mcNoiseVec d ω_p)‖}` has strictly positive probability
    in both sup and Euclidean norms.
  - `Papers.arxiv_2508_20339.erratum_lemma_one_multi_mode_exponent`
    (`Papers/arxiv_2508_20339/ErrorBounds.lean`) proves for $M = 2$, $\mu = (-1, -2)$, $\omega = (1, 2)$,
    and $L = 1$ that for all sufficiently large $N$ and any i.i.d. standard normal noise vector,
    $\mathbb{E}[\|\beta_m\|^2] \ge N^{-1} e^{-2\mu_2 T_s} = N^{-1} e^{4 T_s}$, so the ratio of the
    full-vector RMS error to $N^{-1/2} e^{-\mu_1 T_s} = N^{-1/2} e^{T_s}$ tends to $+\infty$ as
    $T_s \to +\infty$.

## Source & Attribution

- **Title**: *Artificial neural network solver for Fokker-Planck and Koopman eigenfunctions*
- **Author(s)**: Max Kreider, Peter J. Thomas, Yao Li
- **Copyright**: Copyright © 2025 Max Kreider, Peter J. Thomas, Yao Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.20339 (`arXiv:2508.20339v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Namespace**: Every declaration in `Papers/arxiv_2508_20339/*.lean` resides inside `namespace Papers.arxiv_2508_20339` and is exported through `Papers/arxiv_2508_20339.lean`.
- **Formalized vs. empirical content**: All mathematical definitions, differential operator identities, formal adjointness and biorthogonality relations, Monte Carlo estimator laws, nonlinear and linear least-squares formulations, neural-network residual objectives, Lemma 4.1 error-decomposition bounds (together with Supplement SM2, SM3, SM5.1, and SM6 analytical derivations), and structural properties of the noisy ring, 2D Stuart–Landau, 4D Morris–Lecar, and 3D Lorenz systems are formalized. Empirical trajectory simulations, finite-difference grid benchmarks, and wall-clock/hyperparameter comparisons in Section 5 and the Supplementary Material are numerical experiments rather than mathematical theorems and are accordingly outside the formalization scope.
- **Statement notes**: Minor compiled-source statement discrepancies in `arXiv:2508.20339v1` (spectral-gap parameter range $\upsilon \ge 1$, collocation point index in Step 5's empirical data loss, transpose in Eq. (4.4), binomial density-variance factor and Gaussian noise scaling, and root-mean-square / leading-mode vs. full-vector scaling in Lemma 4.1) are documented alongside compiling counterexamples in `## Formalization Notes`.

## Shared Mathematical Carriers

To interoperate with the wider library, definitions and theorems are stated directly on shared upstream carriers:

- **Euclidean & matrix analysis (`Mathlib`)**: `EuclideanSpace ℝ (Fin n)`, `Matrix (Fin n) (Fin m) ℝ`, `fderiv`, `ContDiffOn`, `ContDiff`, `Real.sigmoid`, `MeasureTheory.volume`, `ProbabilityTheory.gaussianReal`, `ProbabilityTheory.variance`, `ProbabilityTheory.iIndepFun`, and `ProbabilityTheory.strong_law_ae_real`.
- **Itô diffusion generators (`PaperLib.Probability.Diffusion.Generator`)**: `ProbabilityTheory.multivariateDiffusionGenerator` and `ProbabilityTheory.itoGenerator` (bridged to `backwardOp` and `ringBackwardOp`).
- **Least-squares & multiple OLS (`PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares`, `PaperLib.Statistics.LinearModel.MultipleOLS`)**: `Matrix.IsLeastSquaresSol`, `ProbabilityTheory.gramMatrix`, `ProbabilityTheory.multipleOlsEstimate`, `ProbabilityTheory.designMatrixTwo`, and `ProbabilityTheory.gramDetTwo`.
- **Feedforward & physics-informed neural networks (`PaperLib.NumericalAnalysis.NeuralNetwork.Defs`, `PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed`)**: `NeuralNetwork.ANN`, `NeuralNetwork.ANN.realizeAt`, `NeuralNetwork.physicsLoss`, `NeuralNetwork.dataLoss`, and `NeuralNetwork.pinnDataLoss`.

## Module Structure & Main Results

| Module | Source Coverage (`arXiv:2508.20339v1`) | Selected Main Declarations |
|:--- |:--- |:--- |
| `Operators.lean` | Section 2 (Eqs. (2.1)–(2.4)) | `diffusionCov`, `IsSmoothItoSystem`, `forwardOp`, `backwardOp`, `forwardOpC`, `backwardOpC`, `backwardOp_eq_multivariateDiffusionGenerator`, `forwardOpC_of_re_im`, `backwardOpC_of_re_im` |
| `CollocationAdjoint.lean` | Section 2 & Section 3.1 Step 1 (lines 194–223 & Supplement SM1.1) | `rectBox`, `gridCell`, `meshBox`, `iUnion_meshBox_eq_rectBox`, `disjoint_interior_meshBox`, `volume_meshBox`, `integral_forwardOpC_mul_eq_of_contDiffOn`, `formal_adjoint_boundary_sharpness_finOne` |
| `Spectrum.lean` | Section 2 (Eqs. (2.5)–(2.7)) | `IsForwardEigenpair`, `IsBackwardEigenpair`, `IsStationaryDensity`, `integral_mul_eq_zero_of_eigenpair_ne`, `IsRobustlyOscillatorySpec`, `hasDerivAt_finiteSpectralExpansion_t`, `hasDerivAt_finiteSpectralExpansion_s` |
| `MonteCarlo.lean` | Section 3.2 (Step 2) & Section 4 (lines 552–562) | `forwardDensityEst`, `backwardProbEst`, `forwardDataMatrix`, `backwardDataMatrix`, `sum_forwardDensityEst_eq`, `variance_forwardDensityEst_density`, `tendsto_forwardDensityEst_ae`, `re_setIntegral_spectral_expansion_box` |
| `EigenvalueRegression.lean` | Section 3.3 (Step 3, Eqs. (3.1)–(3.2), lines 300–305) | `decayOscModel`, `eigenvalueLSQObj`, `exact_single_mode_eigenvalue_recovery`, `ringBackwardOp_eq_itoGenerator`, `ringBackwardOpC_exp_eigenpair`, `ring_parabolic_spectrum_witness` |
| `DesignConditioning.lean` | Section 4 (Eq. (4.1)) & Supplement SM3 | `equipartitionTime`, `lsqDesignMat`, `normDesignMat`, `normGramMat`, `linearIndependent_exp_complex`, `contGramMat_pos_quad`, `exists_uniform_normGramMat_lower_bound` |
| `HighModeError.lean` | Section 4 (Eq. (4.4)) & Supplement SM3 | `highModeVec`, `mcNoiseVec`, `lsq_error_decomposition`, `multipleOlsEstimate_lsqDesignMat_eq_exp_neg_mul`, `abs_integral_exp_trig_mul_cos_le`, `abs_equipartitionSum_sub_intervalIntegral_le`, `highMode_ols_bound` |
| `ErrorBounds.lean` | Section 4 (Lemma 4.1) & Supplement SM3 | `expected_mc_ols_error_eq_trace`, `mc_ols_mode_rms_bound`, `lemma_one_first_mode_rms_bound`, `lemma_one_full_vector_rms_bound`, `lemma_one_intended_domain_witness` |
| `EigenfunctionRegression.lean` | Section 3.4 (Step 4, Eqs. (3.16)–(3.17)) | `rescaledForwardMode`, `rescaledBackwardMode`, `forward_singleMode_tfae`, `backward_singleMode_tfae`, `multipleOlsEstimate_singleMode_forward_recovery`, `rescaledForwardMode_biorthonormal_recovery`, `multipleOlsEstimate_multiMode_recovery` |
| `NeuralSolver.lean` | Section 3.5 (Step 5, Eq. (3.18)) & Supplement SM2 | `contEigenpairObjective`, `contEigenpairObjective_rectBox_eq_zero_iff`, `annRealizeComplex`, `contDiff_annRealizeComplex_sigmoid`, `annEigenpairLoss`, `annEigenpairLoss_eq_pinnDataLoss`, `annEigenpairLoss_eq_zero_iff`, `annEigenpairLoss_zero_pos` |
| `StuartLandau.lean` | Section 5.1 (Eq. (5.1)) & Supplement SM5.1 | `stuartLandauDrift`, `stuartLandauDiff`, `isSmoothItoSystem_stuartLandau`, `integrable_stuartLandauWeight`, `stuartLandauStationaryDensity`, `forwardOp_stuartLandauStationaryDensity`, `isStationaryDensity_stuartLandau` |
| `MorrisLecarLorenz.lean` | Sections 5.2–5.3 (Eqs. (5.3)–(5.4)) & Supplement SM6 | `ml4DDrift`, `ml4DDiff`, `isSmoothItoSystem_ml4D`, `backwardOpC_ml4D_uncoupled`, `isBackwardEigenpair_ml4D_of_ml2D`, `isBackwardEigenpair_coordRescale`, `divergence_lorenzDrift`, `forwardOp_lorenz_eq`, `exp_I_stochasticAsymptoticPhase_mode_evol` |
