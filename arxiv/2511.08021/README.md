# Formalization of *A control variate method based on polynomial approximation of Brownian path* (`arXiv:2511.08021v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All discrepancies below refer strictly to the compiled source of `paper__3_.tex` in `arXiv:2511.08021v1` (`2025-11-11`, CC BY 4.0). Each entry is established under all standing assumptions of the paper by a compiling Lean 4 counterexample theorem and accompanied by a proved repair.

### 1. Missing $\sqrt{h}$ Factor in Piecewise Parabolic Brownian Motion (Section 3.3, Eq. `(12)`)

- **Compiled location**: `paper__3_.tex`, Section 3.3, Eq. `(12)` (`\label{eq:defpiecewiseparab}`, lines 453–459).
- **Note**: For $u \in [(i - 1)h, ih)$ with $h = 1/N$, Eq. `(12)` prints
  $$
  \bar{W}_u^{\mathrm{s},h} = \sum_{j=1}^{i-1} g_j^{\mathrm{s}} + \frac{u - (i - 1)h}{\sqrt{h}} g_i^{\mathrm{s}} + \frac{\sqrt{3}\,(u - (i - 1)h)(ih - u)}{h^{3/2}} g_i^{\mathrm{s},\prime},
  $$
  omitting the factor $\sqrt{h}$ multiplying the prefix sum $\sum_{j=1}^{i-1} g_j^{\mathrm{s}}$ (contrast Appendix A.2.3 Eq. `(28)` / line 1780, which correctly writes $\sqrt{h'}\sum_{r=1}^{i-1} G_r$).
- **Effect**: Without the $\sqrt{h}$ scaling on $\sum_{j=1}^{i-1} g_j^{\mathrm{s}}$, the process fails to match $W_{ih}$ at grid nodes, has variance $i - 1 \neq (i - 1)h$, and exhibits a jump discontinuity at every interior grid point $u = ih$ whenever $g_j^{\mathrm{s}} \neq 0$.
- **Compiling counterexample**:
  - `Papers.arxiv_2511_08021.printedPiecewiseParabolic`, `not_continuousAt_printedPiecewiseParabolic_half`, `errata_sec33_printedPiecewiseParabolic`, and `errata_sec33_printedPiecewiseParabolic_gluedWiener` (`Papers/arxiv_2511_08021/DiscretizationSchemes.lean`): for $N = 2$ and $u = 1/2$ on canonical Wiener space (`gluedWienerProcess`, `stdWienerInfinitePi`), the printed formula has $\mathrm{Var}(\bar{W}_{1/2}^{\mathrm{s}, 1/2}) = 1 \neq 1/2 = \mathrm{Var}(W_{1/2})$ and is almost surely discontinuous at $u = 1/2$.
- **Formalized statement**:
  - Multiplying the prefix sum by $\sqrt{h}$ gives `ProbabilityTheory.piecewiseParabolic` (`PaperLib/Probability/BrownianMotion/Parabolic/Basic.lean`), which is globally continuous and interpolates $W$ at all grid points (`repaired_piecewiseParabolic_properties` in `Papers/arxiv_2511_08021/DiscretizationSchemes.lean`).

### 2. Itô Drift Used Instead of Stratonovich Drift in $B_1$ of the Section 4.1 RK Scheme (Section 4.1)

- **Compiled location**: `paper__3_.tex`, Section 4.1, lines 964–983.
- **Note**: Line 964 defines $z(u; z_0, A, B)$ as the solution of the Stratonovich-drift ODE
  $$
  \frac{\mathrm{d} z(u)}{\mathrm{d} u} = h \tilde{b}(z(u)) + h^{1/2}\sigma(z(u))(A + Bu), \qquad \tilde{b} = b - \frac{1}{2}\sigma'\sigma.
  $$
  However, lines 978–982 define the approximation $z_h(1; z_0, A, B)$ with $B_1 = b(z_0 + h^{1/2} S_0 I_3)$ rather than $B_1 = \tilde{b}(z_0 + h^{1/2} S_0 I_3)$.
- **Effect**: When $\sigma$ is non-constant (as in Section 4.1 Examples 1 and 2, where $\sigma(x) = \sqrt{1 + x^2}$), substituting $b$ instead of $\tilde{b}$ produces a non-vanishing $O(h)$ discrepancy $\frac{1}{2} h (\sigma'\sigma)(z_0)$ and prevents the stated $O(h^2)$ local error bound from holding (for constant $\sigma$, $\sigma' = 0$ so $\tilde{b} = b$ and the issue does not arise).
- **Compiling counterexample**:
  - `Papers.arxiv_2511_08021.sec41ItoApprox` and `errata_sec41_ito_drift_not_order_two` (`Papers/arxiv_2511_08021/RungeKuttaSolver.lean`): for $p = 1$, $b \equiv 0$, $\sigma(x) = \sin(x_0) e_0$ (smooth with bounded derivatives), $z_0 = (\pi/4)e_0$, and $A = B = 0$, the exact ODE solution satisfies $\|z(1) - z_0\| \ge h/8$ for $h \in (0, 1]$ while `sec41ItoApprox` remains equal to $z_0$, falsifying any uniform $C h^2$ local error bound.
- **Formalized statement**:
  - `Papers.arxiv_2511_08021.sec41RepairedApprox` replaces $b$ by `stratonovichDrift b σ`, and `sec41RepairedApprox_error_le` (`Papers/arxiv_2511_08021/RungeKuttaSolver.lean`) proves the uniform $O(h^2)$ local error bound under $C^2$ bounded $\tilde{b}$ and $C^3$ bounded $\sigma$.

### 3. Off-Diagonal Sign discrepancy in the Fine-Increment / Coarse-Integral Covariance Matrix (Appendix A.2.1)

- **Compiled location**: `paper__3_.tex`, Appendix A.2.1, lines 1685 and 1688.
- **Note**: The joint covariance matrix of $(\delta \mathbf{W}_i, \Delta W_i, \Delta I_i)$ prints the $(\delta W_i^j, \Delta I_i)$ entry as
  $$
  h'^2 \left(j + \frac{1}{2} - q\right) \qquad (1 \le j \le q),
  $$
  instead of $h'^2 \left(q + \frac{1}{2} - j\right)$ (contrast line 1657 of the same section, which prints the opposite-sign weight $h'\sum_{j=1}^q (q + \frac{1}{2} - j)\delta W_i^j$).
- **Effect**: For every $q \ge 2$: (i) the $j = 1$ covariance $\mathrm{Cov}(\delta W_i^1, \Delta I_i)$ is strictly positive ($h'^2(q - 1/2) > 0$), whereas the printed entry $h'^2(3/2 - q)$ is strictly negative; and (ii) the printed symmetric block matrix fails to be positive semidefinite for every $T > 0$, $N \ge 1$, $q \ge 2$ (at $q = 1$ the two formulas coincide).
- **Compiling counterexample**:
  - `Papers.arxiv_2511_08021.printedCellCov`, `printedCellCov_one_eq_parabolicCellCov`, `covariance_parabolicFineInc_ne_printedCellCov`, and `not_posSemidef_printedCellCov` (`Papers/arxiv_2511_08021/DiscretizationSchemes.lean`): proves that for all $T > 0$, $N \ge 1$, and $q \ge 2$, the $j = 1$ Brownian covariance disagrees in sign with the printed matrix entry and exhibits an explicit vector $v$ with $v^\top \Sigma_{\mathrm{printed}} v < 0$.
- **Formalized statement**:
  - `ProbabilityTheory.parabolicCellCov` (`PaperLib/Probability/BrownianMotion/Parabolic/Conditioning.lean`) uses $h'^2 (q + \frac{1}{2} - j)$, and `posSemidef_parabolicCellCov` alongside `hasLaw_parabolicCellVec` proves positive semidefiniteness and exact Brownian covariance agreement.

## Source & Attribution

- **Title**: *A control variate method based on polynomial approximation of Brownian path*
- **Author(s)**: Josselin Garnier, Laurent Mertz
- **Copyright**: Copyright © 2025 Josselin Garnier, Laurent Mertz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.08021 (`arXiv:2511.08021v1`); arXiv math.PR (2025-11-11)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalization source**: `paper__3_.tex` (compiled lines 1–2316 up to `\end{document}`; trailing post-`\end{document}` draft material, `%`-comments, and `\begin{comment}...\end{comment}` blocks excluded).
- **Boundary between proved results and external SDE convergence hypotheses**:
  - The paper's own constructions and theorems are proved unconditionally under standard Lean axioms: piecewise parabolic Brownian interpolation and residual bounds (Appendix A.1), fine-to-coarse Gaussian conditioning and `IdentDistrib` law invariance (Parts `i` and `ii`, Appendix A.2), primary Euler–Maruyama / SRA1 and secondary Milstein / derivative-free Milstein / parabolic ODE schemes, unbiasedness and exact MSE decompositions for single-level, control-variate, empirical-error, and multilevel estimators, AM–GM optimality and Lagrange critical-point uniqueness (`prop:error`, Appendix B.1), pre-asymptotic regime scaling (`rem:6`, `app:lag2`), the four-stage $O(h^2)$ parabolic Runge–Kutta solver (`lem:rk`), Doss–Sussmann flow and Feynman–Kac PDE bridges (Examples 1 & 2, Double-Well potential, Figures 1–3 parameter-exponent optimality), inhomogeneous geometric Brownian motion exact expectation and 3-point Gauss–Legendre quadrature, and infinite-product / glued Wiener-space non-vacuity witnesses.
  - External SDE literature convergence rates cited by the paper — specifically Euler–Maruyama weak/strong order ($\alpha = 1$, $\beta = 1/2$, Kloeden–Platen), SRA1 weak/strong order ($\alpha = 2$, $\beta = 3/2$, Rößler), and parabolic ODE strong order ($\gamma = 1$, Foster–Lyons–Oberhauser) — are **not** declared as external axioms; instead, the complexity optimization theorems in `ControlVariateOptimization.lean`, `PreAsymptoticLagrange.lean`, and `MultilevelControlVariate.lean` quantify explicitly over `(α β γ : ℝ)` satisfying the abstract weak/strong order error bounds (`|E[F(X^{h'})] - E[F(X)]| \le C_\alpha (h')^\alpha`, `\|X^{h'} - X\|_{L^2} \le C_\beta (h')^\beta`, `\|\hat{X}^h - X\|_{L^2} \le C_\gamma h^\gamma`) and verify joint satisfiability on concrete coupled Gaussian realizations.
  - Inline `pgfplots` simulation figures (`fig:BSIGMAGENERAL1`, `fig:BSIGMAGENERAL2`, `fig:RKBROWNIANPARTICLE3`, `fig:IGBM_parabola_strong`, `fig:IGBM_-logE/logC`) are empirical numerical experiments whose parameter configurations and theoretical slope bounds are formalized, while raw external Monte Carlo trace data are outside formal proof scope.

## Module Architecture

### Paper-Independent Foundation (`PaperLib/Probability/BrownianMotion/Parabolic/`)

| Module | Mathematical Content |
|:--- |:--- |
| `PaperLib/Probability/BrownianMotion/Parabolic/Basic.lean` | Uniform grid nodes, parabolic tilt $H_{s,t}$, quadratic interpolation `parabolicInterp`, degree-$\le 2$ uniqueness, piecewise parabolic paths `piecewiseParabolic`, pathwise continuity, two-level increment/integral/tilt decompositions |
| `PaperLib/Probability/BrownianMotion/Parabolic/Gaussian.lean` | Joint Gaussianity of $(W, \int W)$, covariances of $W_{s,t}$ and $H_{s,t}$, independence and $\mathcal{N}(0, 1)$ laws of normalized parabolic coefficients |
| `PaperLib/Probability/BrownianMotion/Parabolic/Residual.lean` | Residual $W_u - \bar{W}_u$ covariance, independence of normalized coefficients, and exact variance bound $\le h / 12$ (attained at midpoints) |
| `PaperLib/Probability/BrownianMotion/Parabolic/Conditioning.lean` | Cell covariance matrix `parabolicCellCov`, Schur-complement Gaussian conditioning, Conditioned Schemes (i) & (ii) `IdentDistrib`, glued Wiener-space witness |

### Paper Formalization (`Papers/arxiv_2511_08021/`, `namespace Papers.arxiv_2511_08021`)

| Module | Paper Section(s) | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2511_08021.lean` | Umbrella re-export | Re-exports all 11 paper modules |
| `ControlVariateOptimization.lean` | Sec. 3.2, 3.4, App. B.1 remarks | `stdMCEstimator`, `cvEstimator`, `cvOptCoeff`, `cvOptCoeff_minimizes_empirical_variance`, `estimatorBias_cvEstimator_eq`, `meanSquaredError_cvEstimator_le`, `cvErrorBound_cvOpt_le`, `cvErrorBound_ge`, `-2/3` vs `-6/7` and `-4/5` vs `-12/13` |
| `ConcreteWitness.lean` | Sec. 3.2, 3.4 non-vacuity | `concrete_gaussian_cv_witness` on `Measure.infinitePi` |
| `LagrangeAnalysis.lean` | App. B.1 (`app:lag1`) | `cvReducedObjective`, `cvReducedLeadObjective`, partial derivatives, `cvReducedLeadObjective_critical_iff` |
| `PreAsymptoticLagrange.lean` | Sec. 4.3 `rem:6`, App. B.2 (`app:lag2`) | `preAsympErrorBound`, `preAsympCritX`/`Y`, `preAsympLeadObjective_critical_iff`, asymptotic/pre-asymptotic bounds, `concrete_gaussian_preAsympAsymp_witness`, `concrete_gaussian_preAsympPre_witness` |
| `IteratedIntegrals.lean` | Sec. 4.1, App. C (`lem:rk`) | `stratonovichDrift`, `rkI1`–`rkI5`, `parabDrive`, `rkParabolaApprox`, Taylor displacement estimates |
| `RungeKuttaExpansion.lean` | App. C (`eq:formula_zeta`) | `rkOp2_sub_norm_le`, `rkIterFtcSecondOrder`, `rkDriftIntegralExp`, `rkDiffIntegralExp` |
| `RungeKuttaSolver.lean` | Sec. 4.1, App. C (`lem:rk`) | `rkParabolaApprox_error_le`, `sec41ItoApprox`, `sec41RepairedApprox`, `errata_sec41_ito_drift_not_order_two`, `sec41RepairedApprox_error_le` |
| `DiscretizationSchemes.lean` | Sec. 3.1, 3.3, 4.1, App. A | `paperEulerGrid`, `sra1Grid`, `sra1FineTilt_eq_parabolicStdTilt`, `paperMilsteinGrid`, `paperMilsteinFDStep`, `parabRKSecondaryGrid`, conditioning (i)/(ii) `IdentDistrib`, Wiener coupling, Eq. `(12)` & App. A.2.1 counterexamples/repairs |
| `NumericalExamples.lean` | Sec. 4.1.1–4.1.2, 4.2, Figs. 1–3 | `ex1Flow`, `isGlobalDispersionFlow_ex1Flow`, `integral_ex1Solution_one`, `empiricalQuadraticError`, `ex2PDEResidual_eq_spaceTimeItoGenerator`, `ex2ExplicitPDE`, `doubleWellPotential`, `fig1_s2_cvErrorBound_bounds`, `fig3_s2_cvErrorBound_bounds` |
| `InhomogeneousGBM.lean` | Sec. 4.3 (`eq:igbm`, `eq:igbm_expression`) | `igbmProcess`, `igbmProcess_eq_geometricBrownianMotion`, `igbmCellIntegral`, `identDistrib_igbmCondParab_igbmFreeParab`, `igbmGaussLegendre3`, `gaussLegendre3_exact_of_natDegree_le_five`, `integral_igbmProcess_one` |
| `MultilevelControlVariate.lean` | Sec. 5 (`sec:multi`, `eq:defIMMpML`) | `paperMLMCEstimator`, `paperMLMC_bias_eq`, `variance_paperMLMC_eq`, `meanSquaredError_paperMLMC_le`, `paperMLMC_asymptotic_dominance`, `concrete_gaussian_paperMLMC_coupled_witness` |
