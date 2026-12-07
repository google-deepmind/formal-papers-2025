# An Optimal $O(N)$ Helmholtz Solver for Complex Geometry using WaveHoltz and Overset Grids (`arXiv:2504.03074`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in Daniel Appelö, Jeffrey W. Banks, William D. Henshaw, and Donald W. Schwendeman, *An Optimal $O(N)$ Helmholtz Solver for Complex Geometry using WaveHoltz and Overset Grids*, `arXiv:2504.03074` (v1, submitted 2025-04-03).

## Formalization Notes

The notes below record five discrepancies encountered in the compiled LaTeX source of Daniel Appelö, Jeffrey W. Banks, William D. Henshaw, and Donald W. Schwendeman, *An Optimal $O(N)$ Helmholtz Solver for Complex Geometry using WaveHoltz and Overset Grids*, `arXiv:2504.03074` (v1, submitted 2025-04-03; main file `overHoltz.tex`). Each item cites the compiled source location, states the discrepancy concisely, references a compiling counterexample in [`ErrataCounterexamples.lean`](Papers/arxiv_2504_03074/ErrataCounterexamples.lean) proved under standard Lean axioms, and identifies the amended statement formalized in Lean.

---

### 1. Continuous Cosine Filter Sine Closed Form

- **Location**: `continuousAnalysis.tex`, line 85 (unnumbered equation immediately following `\label{eq:filterThreeSincs}`).
- **Note**: The alternative closed form of the continuous WaveHoltz filter is printed as
  $$\beta(\lambda;\,\omega,\bar{T},\alpha) = \frac{2}{\bar{T}} \sin(\lambda \bar{T})\left(\frac{\lambda}{\lambda^2 - \omega^2} - \frac{\alpha}{\lambda}\right).$$
  Because $\mathrm{sinc}(\lambda\bar{T}) = \frac{\sin(\lambda\bar{T})}{\lambda\bar{T}} = \frac{2}{\bar{T}}\sin(\lambda\bar{T}) \cdot \frac{1}{2\lambda}$, the baseline term carries a factor of $2$ in the denominator, $-\frac{\alpha}{2\lambda}$ rather than $-\frac{\alpha}{\lambda}$.
- **Counterexample**: `Papers.arxiv_2504_03074.erratum_continuous_beta_closed_form` in [`ErrataCounterexamples.lean`](Papers/arxiv_2504_03074/ErrataCounterexamples.lean) evaluates both expressions at $\omega = 2$, $N_p = 1$ ($\bar{T} = \pi$), $\alpha = 1/2$, and $\lambda = 1/2$, where the true filter equals $-\frac{19}{15\pi}$ while the printed formula gives $-\frac{34}{15\pi}$.
- **Amended formalization**: `cosineFilter_eq_sin_mul_corrected` (and `cosineFilter_half_eq_sin_mul` for $\alpha = 1/2$) in [`ContinuousWaveHoltz.lean`](Papers/arxiv_2504_03074/ContinuousWaveHoltz.lean).

---

### 2. Fully Discrete Modal Formula, Non-Resonance Hypothesis, Minimum Explicit Step Count, and Implicit Upper Limit

- **Location**: `discreteAnalysis.tex`, lines 66–68, lines 105–114 (Theorem 2), lines 158–160, lines 166–174 (Theorem 3), and lines 184 & 190 (discussion after Theorem 3).
- **Discrepancies**:
  1. *Initial condition in the modal solution* (`discreteAnalysis.tex:66, 158`): The modal solutions `\label{eq:WhatExplicit}` and `\label{eq:WhatImplicit}` are printed as $\widehat{W}_m^n = \widehat{U}_m \cos(\omega_{e/i} t^n) + \widehat{V}_m \cos(\lambda^{e/i}_{h,m} t^n)$, omitting $-\widehat{U}_m$ from the homogeneous cosine coefficient; at $n = 0$ this evaluates to $\widehat{U}_m + \widehat{V}_m$ rather than $\widehat{V}_m$.
  2. *Particular frequency and non-resonance condition* (`discreteAnalysis.tex:68, 106, 160, 168`): The modal Helmholtz coefficient is printed as $\widehat{U}_m = \widehat{f}_m / (\omega_{e/i}^2 - \lambda_{h,m}^2)$, and Theorems 2–3 assume $\lambda_{h,m} \neq \omega_e$ (resp. $\lambda_{h,m} \neq \omega_i$). By construction of the time-discretization corrections (Recipes 2–3), $W^n = U \cos(\omega_{e/i} t^n)$ solves the discrete Helmholtz equation $(L_{ph} + \omega^2) U = f$ with the original frequency $\omega$, so the exact modal solution has denominator $\omega^2 - \lambda_{h,m}^2$ and the non-resonance hypothesis is $\lambda_{h,m} \neq \omega$ (equivalently $\lambda^{e/i}_{h,m} \neq \omega_{e/i}$). Because $\omega_e > \omega$ ($N_t \ge 2$) and $\omega_i < \omega$ ($N_t \ge 5$), the printed condition $\lambda_{h,m} \neq \omega_{e/i}$ allows the resonant mode $\lambda_{h,m} = \omega$, where $|\beta_d(\lambda^{e/i}_{h,m})| = |\beta_d(\omega_{e/i})| = 1$.
  3. *Minimum step count in Theorem 2* (`discreteAnalysis.tex:105–114`): Theorem 2 does not restrict $N_t$ (whereas Recipe 3 requires $N_t \ge 5$ for the implicit scheme). At $N_t = 3$, $\omega_e \Delta t = 2\pi/3$ gives $\alpha_d = \tan(\pi/3)/\tan(2\pi/3) = -1$ and $\beta_d(0) = 1$ even though $0 \neq \omega$ and $0 \neq \omega_e$; at $N_t = 4$, $\tan(\omega_e \Delta t) = \tan(\pi/2)$ is singular.
  4. *Asymptotic upper limit of $\lambda^i_{h,m}$* (`discreteAnalysis.tex:184, 190`): The text states that $\lambda^i_{h,m} \to \omega N_t / 4$ as $\lambda_{h,m} \to \infty$ and $\lambda^i_{h,m} \in [0, \omega N_t / 4]$. Since $\Delta t = 2\pi / (\omega_i N_t)$ and $\arccos(1/(1 + (\lambda\Delta t)^2/2)) \to \pi/2$, the exact limit is $\frac{\pi}{2\Delta t} = \frac{\omega_i N_t}{4}$, which is strictly smaller than $\frac{\omega N_t}{4}$ because $\omega_i < \omega$ for $N_t \ge 5$.
- **Counterexamples**: `erratum_discrete_modal_ic`, `erratum_discrete_particular_freq_explicit`, `erratum_explicit_nonresonance_resonant_at_omega`, `erratum_implicit_nonresonance_resonant_at_omega`, `erratum_explicit_Nt_three_zero_mode`, and `erratum_implicit_upper_bound` in [`ErrataCounterexamples.lean`](Papers/arxiv_2504_03074/ErrataCounterexamples.lean).
- **Amended formalization**: `explicitModalWaveSol`, `implicitModalWaveSol`, `fullyDiscreteExplicitWaveHoltz_convergence_rate` (with $N_t \ge 5$, $\lambda_{h,m} \ge 0$, $\lambda_{h,m}\Delta t \le 2$, $\lambda_{h,m} \neq \omega$), `fullyDiscreteImplicitWaveHoltz_convergence_rate` (with $N_t \ge 5$, $\lambda_{h,m} \ge 0$, $\lambda_{h,m} \neq \omega$), `implicitAdjustedEig_mem_Ico`, and `tendsto_implicitAdjustedEig_atTop` in [`DiscreteWaveHoltz.lean`](Papers/arxiv_2504_03074/DiscreteWaveHoltz.lean).

---

### 3. Discrete $\mathrm{sinc}_d$ Aliasing and Intermediate Derivative at Resonance

- **Location**: `discreteBeta.tex`, lines 33 and 42–44.
- **Discrepancies**:
  1. *Aliasing at multiples of $N_t$* (`discreteBeta.tex:33`): The paper states $\mathrm{sinc}_d(m\omega, T) = 0$ for all $m = 1, 2, \ldots$. When $N_t \mid m$, however, $m\omega\Delta t / 2 = (m/N_t)\pi$ is an integer multiple of $\pi$, so every quadrature sample equals $\cos(2\pi (m/N_t) n) = 1$ and $\mathrm{sinc}_d(m\omega, T) = 1$.
  2. *Intermediate derivative formula* (`discreteBeta.tex:42–44`): The printed intermediate derivative of $\beta_d$ at $\lambda = \omega$,
     $$\frac{\omega\cos(2\omega T)}{T\tan(\omega\Delta t)/(\Delta t/2)} - \alpha\,\frac{\omega\cos(\omega T)}{T\tan(\omega\Delta t)/(\Delta t/2)},$$
     uses the same denominator $\tan(\omega\Delta t)$ in both terms (and factor $\omega$ instead of $T$ in the numerators), so setting it to zero yields $\alpha = 1$ rather than $\alpha_d = \tan(\omega\Delta t / 2) / \tan(\omega\Delta t)$ (`\label{eq:alphadII}`, line 48). Differentiating $\beta_d$ directly gives $\frac{1}{\tan(\omega\Delta t)/(\Delta t/2)} - \frac{\alpha}{\tan(\omega\Delta t/2)/(\Delta t/2)}$, whose unique root is indeed $\alpha_d$.
- **Counterexamples**: `erratum_discreteSinc_mul_Nt_ne_zero` and `erratum_discreteBeta_printed_deriv` in [`ErrataCounterexamples.lean`](Papers/arxiv_2504_03074/ErrataCounterexamples.lean).
- **Amended formalization**: `discreteSinc_mul_omega_eq_zero_of_not_dvd`, `discreteSinc_mul_Nt_omega_eq_one`, `deriv_discreteCosineFilter_self_eq`, and `deriv_discreteCosineFilter_self_eq_zero_iff` in [`DiscreteTimeCorrections.lean`](Papers/arxiv_2504_03074/DiscreteTimeCorrections.lean).

---

### 4. Pollution Homogeneous Prefactor and High-Order Discrete Symbol in Section 6

- **Location**: `pollution.tex`, line 134, line 221, and line 240.
- **Discrepancies**:
  1. *Homogeneous error prefactor* (`pollution.tex:134`): Substituting $U_N^f = \frac{\cos(\kappa b)}{k^2 - \tilde{\kappa}^2}$ and $u^f(b) = \frac{\cos(\kappa b)}{k^2 - \kappa^2}$ into `\label{eq:polutionHomogErrora}` produces the common factor $|\cos(\kappa b)|$, whereas line 134 prints $|\cos(bL)|$.
  2. *High-order summation limit and symbol sign* (`pollution.tex:221, 240`): Equation `\label{eq:SecondDerivOrderp}` sums up to $\mu = p/2$ instead of $\mu = p/2 - 1$, and equation `\label{eq:kTildeSymbolOrderp}` prints the Fourier symbol of $-\Delta x^2 D_+ D_-$ as $-4\sin^2(\tilde{k}\Delta x/2)$ instead of $+4\sin^2(\tilde{k}\Delta x/2)$. Both the upper limit $p/2 - 1$ and the positive sign $+4\sin^2(\tilde{k}\Delta x/2)$ are stated accurately in Appendix B (`discreteDispersion.tex:61, 70`).
- **Counterexamples**: `erratum_pollution_homog_factor` and `erratum_pollution_order2_symbol` in [`ErrataCounterexamples.lean`](Papers/arxiv_2504_03074/ErrataCounterexamples.lean).
- **Amended formalization**: `homogErrorA_eq_corrected`, `highOrderSecondDiffSymbol`, and `order_p_discreteWavenumber_asymptotic` in [`Defs.lean`](Papers/arxiv_2504_03074/Defs.lean) and [`PollutionAndDispersion.lean`](Papers/arxiv_2504_03074/PollutionAndDispersion.lean).

---

### 5. Fourth-Order Cartesian CFL Stability Constant

- **Location**: `numericalApproach.tex`, lines 139–142.
- **Note**: Equation `\label{eq:dtForCartesian}` writes the squared Cartesian explicit time-step restriction as
  $$c^2\,\Delta t^2 \left(\sum_{m=1}^{n_d} \frac{1}{\Delta x_m^2}\right) < C_{2,p},$$
  and line 142 lists $C_{2,2} = 1$ and $C_{2,4} = \sqrt{3}/2 \approx 0.866$. For the fourth-order spatial discretization $D_+ D_- (1 - \frac{\Delta x^2}{12} D_+ D_-)$, the maximum one-dimensional symbol (at $\xi = \pi$) is $4(1 + 4/12) = 16/3$, so the leapfrog stability condition $\Delta t^2 \lambda^2 \le 4$ yields the sharp squared constant $C_{2,4} = 4 / (16/3) = 3/4 = 0.75$. The value $\sqrt{3}/2 = \sqrt{3/4}$ corresponds to the unsquared CFL ratio $c\,\Delta t \bigl(\sum_{m=1}^{n_d} \Delta x_m^{-2}\bigr)^{1/2}$.
- **Counterexample**: `erratum_cfl_order4_constant` in [`ErrataCounterexamples.lean`](Papers/arxiv_2504_03074/ErrataCounterexamples.lean) constructs a 1D Cartesian grid with $c = 1$, $\Delta x = 1$, and $\Delta t = \sqrt{4/5}$, which satisfies $c^2\Delta t^2 / \Delta x^2 = 4/5 < \sqrt{3}/2$ yet gives $\Delta t^2 \lambda^2(\pi) = 64/15 > 4$ and unbounded leapfrog solutions.
- **Amended formalization**: `cartesianCFL_order2_iff` (constant $1$) and `cartesianCFL_order4_iff` (constant $3/4$) in [`DiscreteTimeCorrections.lean`](Papers/arxiv_2504_03074/DiscreteTimeCorrections.lean).

## Source & Attribution

- **Title**: *An Optimal O(N) Helmholtz Solver for Complex Geometry using WaveHoltz and Overset Grids*
- **Author(s)**: Daniel Appelo, Jeffrey W. Banks, William D. Henshaw, Donald W. Schwendeman
- **Copyright**: Copyright © 2025 Daniel Appelo, Jeffrey W. Banks, William D. Henshaw, Donald W. Schwendeman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.03074 (`arXiv:2504.03074v1`, v1, submitted 2025-04-03); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Formalizes all five numbered theorems (Theorems 1–5), all three recipes (Recipes 1–3), the continuous and fully discrete modal ODE/FPI analyses (Sections 2 and 4), the Cartesian von Neumann CFL stability analysis (Section 3.2), eigenmode deflation and Krylov/GMRES acceleration (Section 5), 1D pollution and high-order dispersion asymptotics including the large-order points-per-wavelength limit $\mathrm{PPW}_p \to \pi$ (Section 6 and Appendix B), the 1D mesh-independent spectral convergence analysis (Section 8), and the explicit/implicit time-correction and discrete cosine filter derivations (Appendix A).
- **Non-theorem computational benchmarks**: The empirical 2D/3D overset-grid numerical simulations, contour plots, and Overture/Ogmg/PETSc/SLEPc CPU-time tables in Section 7 and Tables 2–3 of Section 8 are experimental computations rather than mathematical theorems and are outside the scope of formal proof.
- **Statement discrepancies**: Five discrepancies in the compiled source of `arXiv:2504.03074` (v1) are documented in `## Formalization Notes`, accompanied by compiling counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2504_03074/ErrataCounterexamples.lean) and sharp amended theorems in the corresponding section modules.

## Module Map

All paper declarations live inside `namespace Papers.arxiv_2504_03074`:

| Module | Paper sections | Summary |
|:--- |:--- |:--- |
| [`Papers/arxiv_2504_03074.lean`](Papers/arxiv_2504_03074/) | All | Top-level re-export umbrella for the paper formalization. |
| [`Defs.lean`](Papers/arxiv_2504_03074/Defs.lean) | Sec. 2, 4.2, 6, 7, App. A–B | Periods $T, \bar{T}$, divided differences $D_+D_-, D_0$, $\mathrm{sinc}_d$, explicit/implicit time-correction formulas, stencil coefficients $b_\mu$, $\mathcal{E}_p$, $\mathrm{PPW}_p$, and $\mathrm{ECR}$. |
| [`ContinuousWaveHoltz.lean`](Papers/arxiv_2504_03074/ContinuousWaveHoltz.lean) | Sec. 2, 4.1, 5.3, 8 | Global bounds on `Real.cosineFilter` ($\beta \in [-1/2, 1]$ and $|\beta(\lambda)| < 1$ for $\lambda \neq \omega$), modal ODE and FPI, symmetric Hilbert-space convergence rate (Theorem 1), and 1D Dirichlet Laplacian witness on $\ell^2(\mathbb{N}, \mathbb{R})$. |
| [`DiscreteTimeCorrections.lean`](Papers/arxiv_2504_03074/DiscreteTimeCorrections.lean) | Sec. 3.2, App. A | Explicit and implicit time-stepping corrections (Recipes 2–3), trapezoidal quadrature and three-$\mathrm{sinc}_d$ representations, derivative optimality at $\alpha_d$, strict contraction $|\beta_d(\lambda)| < 1$ for $N_t \ge 5$, and Cartesian CFL stability for orders $(2, 2)$ and $(2, 4)$. |
| [`DiscreteWaveHoltz.lean`](Papers/arxiv_2504_03074/DiscreteWaveHoltz.lean) | Sec. 4.2 | Explicit and implicit modal wave equations, unique modal solutions, matrix FPIs for diagonalizable $L_{ph}$, fully discrete convergence rates (Theorems 2–3), implicit adjusted-eigenvalue limit $\lambda^i_{h,m} \to \omega_i N_t / 4$, and `Matrix.dirichletLaplacian1D` witnesses. |
| [`Accelerations.lean`](Papers/arxiv_2504_03074/Accelerations.lean) | Sec. 5, 8 | Orthogonal deflation projection, deflated FPI, post-convergence inflation, convergence rate (Theorem 4 & Algorithm 3), generalized eigenvalue reversal, affine decomposition and GMRES residual optimality via `Matrix.gmresIterate`, and 1D discrete eigenvalue convergence. |
| [`PollutionAndDispersion.lean`](Papers/arxiv_2504_03074/PollutionAndDispersion.lean) | Sec. 6, App. B | 1D continuous/discrete Helmholtz model solutions and error bounds, closed-form stencil coefficients $b_\mu$ (Theorem 5), order-$p$ dispersion expansion $\tilde{k} = k[1 + \frac{1}{2} b_{p/2}(k\Delta x)^p + O((k\Delta x)^{p+2})]$, Recipe 1 ($\mathrm{PPW}_p$), large-$p$ limits $(\pi b_{p/2})^{1/p} \to 1/2$ and $\mathrm{PPW}_p \to \pi$, and numerical bounds. |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2504_03074/ErrataCounterexamples.lean) | Sec. 3.2, 4.1–4.2, 6, App. A | Compiling counterexamples on canonical carriers witnessing all five discrepancies in `## Formalization Notes`. |

Supporting reusable library module (paper-independent):

- `PaperLib.Analysis.SpecialFunctions.ArcsinPowerSeries`: Maclaurin series of $\arcsin^2(x)$ on $[-1, 1]$, coefficient uniqueness, and Euler's central-binomial series $\sum_{n=1}^\infty \frac{1}{n^2\binom{2n}{n}} = \frac{\pi^2}{18}$ and $\sum_{n=1}^\infty \frac{4^n}{n^2\binom{2n}{n}} = \frac{\pi^2}{2}$.

## Main Formalized Results

- **Theorem 1 (`th:WaveHoltzConvergenceRate`, `continuousAnalysis.tex`)**: `waveHoltz_fpi_convergence_rate_of_isMax`, `waveHoltz_fpi_convergence_rate`, and 1D Dirichlet Laplacian witness `waveHoltz_dirichlet1D_witness` in [`ContinuousWaveHoltz.lean`](Papers/arxiv_2504_03074/ContinuousWaveHoltz.lean).
- **Theorem 2 (`th:FullyDiscreteExplicitWaveHoltzConvergenceRate`, `discreteAnalysis.tex`)**: `fullyDiscreteExplicitWaveHoltz_convergence_rate` and `dirichletLaplacian1D_explicit_witness` in [`DiscreteWaveHoltz.lean`](Papers/arxiv_2504_03074/DiscreteWaveHoltz.lean) (amended hypotheses: $N_t \ge 5$, $\lambda_{h,m} \ge 0$, $\lambda_{h,m}\Delta t \le 2$, $\lambda_{h,m} \neq \omega$).
- **Theorem 3 (`th:FullyDiscreteImplicitWaveHoltzConvergenceRate`, `discreteAnalysis.tex`)**: `fullyDiscreteImplicitWaveHoltz_convergence_rate` and `dirichletLaplacian1D_implicit_witness` in [`DiscreteWaveHoltz.lean`](Papers/arxiv_2504_03074/DiscreteWaveHoltz.lean) (amended hypotheses: $N_t \ge 5$, $\lambda_{h,m} \ge 0$, $\lambda_{h,m} \neq \omega$).
- **Theorem 4 & Algorithm 3 (`deflation.tex`, `deflationAlgorithm.tex`)**: `waveHoltz_deflation_convergence_rate_of_isMax`, `waveHoltz_deflation_convergence_rate`, `tendsto_inflateSol_deflatedWaveHoltzIter`, `generalized_eig_reverse`, and `waveHoltz_deflation_dirichlet1D_witness` in [`Accelerations.lean`](Papers/arxiv_2504_03074/Accelerations.lean).
- **Theorem 5 (`th:uxxCoeff`, `pollution.tex`, `discreteDispersion.tex`)**: `secondDerivCoeff_eq_factorial`, `iteratedSecondDiff_planeWave`, `secondDerivCoeff_unique`, and `order_p_discreteWavenumber_asymptotic` in [`PollutionAndDispersion.lean`](Papers/arxiv_2504_03074/PollutionAndDispersion.lean).
- **Recipe 1 (`recipe:PPW`, `pollution.tex`)**: `pollutionErrorApprox_eq_iff_ppwRule`, `tendsto_pi_mul_secondDerivCoeff_rpow`, `tendsto_ppwRule_atTop`, and `ppwRule_numerical_bounds` in [`PollutionAndDispersion.lean`](Papers/arxiv_2504_03074/PollutionAndDispersion.lean).
- **Recipes 2 & 3 (`recipe:OmegaTildeExplicit`, `recipe:OmegaTildeImplicit`, `timeCorrections.tex`, `discreteBeta.tex`)**: `explicitTimePeriodic_iff_discreteHelmholtz`, `implicitTimePeriodic_iff_discreteHelmholtz`, `deriv_discreteCosineFilter_self_eq_zero_iff`, and `abs_discreteCosineFilter_opt_lt_one` in [`DiscreteTimeCorrections.lean`](Papers/arxiv_2504_03074/DiscreteTimeCorrections.lean).
- **Krylov / GMRES & Mesh-Independent Spectral Convergence (`krylov.tex`, `optimalScheme.tex`)**: `affine_waveHoltz_decomp`, `one_sub_cosineFilter_half_bounds`, `gmres_residual_le_fpi_residual`, `tendsto_dirichlet1D_discreteEig`, and `tendsto_cosineFilter_dirichlet1D_maxEig` in [`Accelerations.lean`](Papers/arxiv_2504_03074/Accelerations.lean).

## Verification

```bash
lake build --no-ansi -q PaperLib.Analysis.SpecialFunctions.ArcsinPowerSeries 'Papers.arxiv_2504_03074'
lake exe runLinter --no-build PaperLib.Analysis.SpecialFunctions.ArcsinPowerSeries 'Papers.arxiv_2504_03074'
lake exe module-system PaperLib.Analysis.SpecialFunctions.ArcsinPowerSeries 'Papers.arxiv_2504_03074'
lake exe axioms --module PaperLib.Analysis.SpecialFunctions.ArcsinPowerSeries
lake exe axioms --module 'Papers.arxiv_2504_03074'
```
