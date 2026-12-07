# Lecture Notes on Large Deviations in Non-Equilibrium Diffusive Systems (`arXiv:2505.15618v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bernard Derrida's Les Houches lecture notes *"Lecture notes on large
deviations in non-equilibrium diffusive systems"* (`arXiv:2505.15618v1`, *SciPost Phys. Lect. Notes*
106 (2025), DOI `10.21468/SciPostPhysLectNotes.106`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2505_15618`.

## Source & Attribution

- **Title**: *Lecture notes on large deviations in non-equilibrium diffusive systems*
- **Author(s)**: Bernard Derrida
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2505.15618 (`arXiv:2505.15618v1`); DOI: https://doi.org/10.21468/SciPostPhysLectNotes.106; SciPost Phys. Lect. Notes 106 (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers/arxiv_2505_15618.lean` and its 22 submodules are proved under standard
Lean axioms without external axiomatized theorems:

- **Microscopic stochastic and deterministic dynamics (Sections 1–8, 12.2, 13.2 & Appendix A)**:
  finite-configuration Gibbs ensembles, deterministic Gaussian isokinetic thermostats, Kramers
  Langevin stationarity, continuous-time finite-state Markov generators, detailed balance, Schnakenberg-type
  cycle affinities, open-boundary and periodic exclusion processes (`SSEP`, `ASEP`, `α`-SSEP), the
  two-state quantum dot (`L = 1`), Kipnis–Marchioro–Presutti (`KMP`) energy-redistribution kernels,
  and the zero-range process (`ZRP`) are formalized directly over concrete finite state spaces,
  matrices, and `MeasureTheory` / `PMF` carriers, together with current-tilted generators,
  Gallavotti–Cohen / Lebowitz–Spohn fluctuation symmetries, linear response, Einstein relations,
  Onsager reciprocity, and exact open-SSEP correlation closures.
- **Fluctuating hydrodynamics and Macroscopic Fluctuation Theory (Sections 9–19 & Appendix B)**:
  because the lecture notes treat continuum stochastic PDEs (`∂_t ρ = -∂_x j` with white noise) via
  path-integral heuristics leading to the Martin–Siggia–Rose and MFT action functionals, the
  continuum sections formalize the exact variational functionals, Fréchet / directional stationarity
  equations, Euler–Lagrange and Hamilton PDEs, integration-by-parts reductions, Green's-function
  pair correlations, ring generating-functional PDEs and diffusive scaling limits, Bregman and
  Derrida–Lebowitz–Speer density rate functionals, Bodineau–Derrida additivity and parametric jet
  expansions, ring travelling-wave dynamical phase transitions, and infinite-line quenched/annealed
  cumulant generating functions for smooth (`ContDiff` / `HasDerivAt`) trajectories and profiles.

## Module Architecture & Source Correspondence

| Module (`Papers.arxiv_2505_15618.*`) | Source Sections (`main.tex`, `arXiv:2505.15618v1`) | Key Formalized Results |
| :--- | :--- | :--- |
| `HeatBaths` | Secs. 1.1, 2.1, 2.2 (`\label{gibbs}`, `\label{N1}`–`\label{N4}`) | Gibbs canonical weights/PMFs, Gaussian thermostat kinetic-energy conservation and pushforward evolution (`deterministicEvolution`), Kramers Fokker–Planck Maxwell–Boltzmann stationarity |
| `MarkovDetailedBalance` | Secs. 2.3, 2.4 | Markov generator column-sum conservation, detailed balance vs. cycle product criterion, multi-bath generator decomposition, equilibrium when reservoir temperatures coincide |
| `OpenSSEP` | Secs. 1.2, 2.5, 3.3 | Open SSEP and ASEP bulk/reservoir generators, reservoir detailed balance with chemical potential, equilibrium Bernoulli product measure when $\rho_1 = \rho_2$, Dirichlet-form Gibbs uniqueness, and general finite-state and general-$L$ weak-contact steady-state convergence |
| `TiltedFluctuation` | Secs. 3.1, 3.3, 4, 4.1–4.2, 5 | Current-tilted Markov matrices, cumulant derivatives of $\mu(\lambda)$, similarity conjugation $P^{-1} M_\lambda P = M_{-\mu - \lambda}^T$, single- and multi-current fluctuation theorems |
| `QuantumDotASEP` | Secs. 3.2, 3.3, 4.2 | Exact `L = 1` quantum-dot eigenvalues, cumulant generating function, mean/variance, and finite-`L` open ASEP/SSEP affinity conjugation |
| `LinearResponseOnsager` | Secs. 6.1–6.3 | Fluctuation–dissipation relation $2 \widetilde{D} = B$, thermodynamic Einstein relation, and Onsager reciprocal symmetry $L_{1,2} = L_{2,1}$ from multi-current fluctuation symmetry |
| `SSEPTransport` | Secs. 7.1, 7.2, 8.1 | Fick/Fourier diffusive current scaling, exact steady-state open-SSEP profile $\langle n_i \rangle$, connected 2-point and 3-point correlations, $D(\rho) = 1$ and $\sigma(\rho) = 2\rho(1-\rho)$ |
| `GradientModels` | Sec. 8.2 | Gradient condition telescoping current and Green–Kubo collapse, gradient `α`-SSEP stationary product measure and exact transport coefficients $D(\rho) = 1 + 4\alpha\rho$, $\sigma(\rho) = 2\rho(1-\rho)(1+4\alpha\rho)$, KMP uniform kernel and transport coefficients |
| `ZeroRangeProcess` | Sec. 8.2 & App. A | Canonical and grand-canonical ZRP product laws, fugacity expectation identity, exact open-ZRP current, saddle-point free energy, and independent random walkers |
| `MacroscopicFluctuation` | Secs. 9, 11.1, 11.2, 19 & App. B (`\label{conservation}`, `\label{B1}`–`\label{B5}`) | Fluctuating hydrodynamics, MSR saddle-point elimination, MFT Lagrangian and quadratic completion, 1D and $d$-dimensional MFT Hamilton PDEs, and WASEP action |
| `PairCorrelations` | Secs. 10.1, 10.2 (`\label{steady-state}`, `\label{ssep-cor}`–`\label{ssep-cor1}`) | Hydrodynamic steady profile, spatial integration by parts for Green's-function long-range pair correlations, SSEP correlation kernel, and macroscopic particle-number variance |
| `MicroMacroRing` | Secs. 12.1, 12.2 | Ring joint density–current CGF evolution PDE, microscopic non-interacting and SSEP MGF evolution equations, diffusive scaling limit, and transport-coefficient uniqueness |
| `DensityLargeDeviations` | Secs. 13.1, 13.2 | Equilibrium Bregman density rate functional, Legendre duality with spatial CGF, microscopic spatial cumulant identities, and open-SSEP quadratic density variance |
| `MFTDensityRate` | Secs. 14, 14.1, 14.2 | MFT time-shift invariance, equilibrium time-reversed relaxation/excitation trajectories, out-of-equilibrium ZRP optimal MFT trajectories and local Bregman rate functional |
| `SSEPDensityMFT` | Sec. 14.3 | Derrida–Lebowitz–Speer non-local SSEP density rate functional, Euler–Lagrange ODE, backward-heat MFT Hamilton trajectory, stationary Hamilton–Jacobi equation, Green's-function expansion |
| `CurrentRateFluctuation` | Sec. 15 | Time-averaged MFT current rate functional, convexity of flat-profile current action, and macroscopic time-reversal fluctuation relation via Einstein boundary shift |
| `AdditivityPhaseTransitions` | Sec. 16 | Bodineau–Derrida additivity functional, Beltrami first integral, parametric $K$-expansions of optimal current and action, jet inversion, Legendre cumulant duality with stationarity, and non-monotonic witness |
| `AdditivityJetAsymptotics` | Sec. 16 | Direct small-$K$ integral $O(K^4)$ asymptotic expansion connecting `bdParamCurrent` and `bdParamRate` to `bdQuadCubicApprox` for general continuous transport coefficients |
| `CurrentPhaseTransitions` | Sec. 17 | Competing stationary branches and convex-envelope lowering, sinusoidal travelling-wave $O(\varepsilon^2)$ stability/instability theorem, SSEP stability, and flat-profile ring cumulant generating function |
| `InfiniteLineDiffusion` | Sec. 18 | Step-initial-condition heat equation solution via scaled $\mathrm{erfc}$ and half-line mass conservation for integrated origin current |
| `InfiniteLineQuenched` | Sec. 18 | Non-interacting crossing probability kernel $g(z)$, quenched MGF Riemann-sum convergence, and quenched cumulant integral formulas |
| `InfiniteLineAnnealed` | Sec. 18 | Annealed variational functional, unique optimal initial profile, Legendre transform current rate, and SSEP low-density quenched/annealed asymptotics |

## Formalization Notes

Nine minor typographical or constant-factor discrepancies were identified while formalizing
Bernard Derrida, *"Lecture notes on large deviations in non-equilibrium diffusive systems"*,
`arXiv:2505.15618v1` (*SciPost Phys. Lect. Notes* 106 (2025),
DOI `10.21468/SciPostPhysLectNotes.106`), against `main.tex`. Each
item below is minor and locally repairable: both the repaired statement used by downstream proofs
and a formal counterexample or discrepancy theorem for the literal printed expression are proved
under standard Lean axioms inside `namespace Papers.arxiv_2505_15618`.

---

### 1. Section 3.2 (`main.tex` lines 517–521): Right-Reservoir Entry Rate in Quantum-Dot Decomposition

- **Printed expression**: In the two-reservoir decomposition $M = M_1 + M_2$ of the $2 \times 2$
  quantum-dot Markov matrix (`L = 1`), the right-reservoir matrix $M_2$ is displayed as
  $$M_2 = \begin{pmatrix} -\beta & \gamma \\ \beta & -\gamma \end{pmatrix}$$
  with entry rate $\gamma$ instead of $\delta$, whereas the Master equation (`main.tex` lines
  500–503) and the tilted matrices $M_\lambda$ and $\widehat{M}_\lambda$ (`main.tex` lines 525–539)
  use right-reservoir entry rate $\delta$.
- **Formalization**: `Papers.arxiv_2505_15618.qdotRightGen` defines $M_2$ with $\delta$ and proves
  $M_1 + M_2 = M$ (`Papers.arxiv_2505_15618.qdotGen_eq_add`), while
  `Papers.arxiv_2505_15618.qdotRightGenPrinted` records the printed matrix and proves
  $M_1 + M_{2,\mathrm{printed}} \neq M$ whenever $\gamma \neq \delta$
  (`Papers.arxiv_2505_15618.qdotLeftGen_add_qdotRightGenPrinted_ne`,
  `Papers.arxiv_2505_15618.qdotLeftGen_add_qdotRightGenPrinted_example_ne` in
  `Papers/arxiv_2505_15618/QuantumDotASEP.lean`).

### 2. Section 8.1, Remark 3 (`main.tex` line 1088): Exponent in Connected Three-Point Correlation

- **Printed expression**: For $1 \le i < j < k \le L$, the steady-state connected three-point
  correlation of the open SSEP is printed as
  $$\langle n_i n_j n_k \rangle_c = -2 (\rho_1 - \rho_2)^3 \frac{(i + a - 1)(L + 1 + b - a - 2 j)(L - k + b)}{(L + a + b - 1)^3 (L + a + b - 2)^2 (L + a + b - 3)},$$
  with $(L + a + b - 2)^2$ in the denominator instead of $(L + a + b - 2)$ (compare Derrida,
  Lebowitz, and Speer, *J. Stat. Phys.* **126** (2007), eq. (44)).
- **Formalization**: `Papers.arxiv_2505_15618.ssepSteadyConn3Pt` uses the first power
  $(L + a + b - 2)$, verified on the exact stationary distribution
  `Papers.arxiv_2505_15618.ssepThreeWitnessProb` for $L = 3$,
  $(\alpha, \beta, \gamma, \delta) = (2, 1, 1, 1)$ (`Papers.arxiv_2505_15618.threeSiteConnCorr`),
  where $\langle n_0 n_1 n_2 \rangle_c = -2 / 270215$ differs from
  `Papers.arxiv_2505_15618.ssepSteadyConn3PtPrinted` ($= -12 / 2972365$, proved in
  `Papers.arxiv_2505_15618.threeSiteConnCorr_ssepThreeWitnessProb_ne_printed` in
  `Papers/arxiv_2505_15618/SSEPTransport.lean`).

### 3. Section 8.2 (`main.tex` lines 1138 and 1160): KMP Free-Energy Constant Sign and Bond Index

- **Printed expression**: Under the lecture notes' thermodynamic free-energy sign convention
  $-f(\rho) = \lim_{L \to \infty} \frac{1}{L} \log Z_L(L \rho)$ (`main.tex` lines 1571 and 2009),
  the KMP canonical partition function $Z_L(E) = E^{L-1} / (L-1)!$ satisfies
  $\lim_{L \to \infty} \frac{1}{L} \log Z_L(L \rho) = \log \rho + 1$, giving
  $f(\rho) = -1 - \log \rho$ rather than the printed $f(\rho) = 1 - \log \rho$ in `\label{kmp}`
  (`main.tex` line 1160; note both expressions have the same second derivative
  $f''(\rho) = 1 / \rho^2$, so the Einstein relation $2 D(\rho) = \sigma(\rho) f''(\rho)$ is
  unaffected). In addition, `main.tex` line 1138 writes $n_{i+1} (1 - n_1)$ as a typographical
  variant for $n_{i+1} (1 - n_i)$ (written $\langle n_i \rangle - \langle n_{i+1} \rangle$ four
  lines below at line 1142).
- **Formalization**: `Papers.arxiv_2505_15618.kmpFreeEnergy` defines $f(\rho) = -1 - \log \rho$,
  matching the asymptotic partition-function limit, while
  `Papers.arxiv_2505_15618.kmpFreeEnergyPrinted` records $1 - \log \rho$ and proves their
  discrepancy (`Papers.arxiv_2505_15618.kmpFreeEnergyPrinted_one_ne`,
  `Papers.arxiv_2505_15618.kmpFreeEnergyPrinted_ne_neg_lim` in
  `Papers/arxiv_2505_15618/GradientModels.lean`).

### 4. Section 14.3 (`main.tex` line 1723): Upper Integration Limit in Small-$(\rho_1 - \rho_2)$ Expansion of $F(x)$

- **Printed expression**: In the Remark expanding the auxiliary monotone profile $F(x)$ on $[0, 1]$
  to second order in $\Delta = \rho_1 - \rho_2$, the first Green's-function integral is printed with
  upper limit $\infty$:
  $$F(x) = \rho^*(x) - \frac{(\rho_1 - \rho_2)^2}{\rho_1 (1 - \rho_1)} \left[ x \int_x^\infty (1 - y)(\rho(y) - \rho^*(y))\,dy + (1 - x) \int_0^x y (\rho(y) - \rho^*(y))\,dy \right],$$
  rather than upper limit $1$ on the spatial domain $[0, 1]$ (compare Derrida, Lebowitz, and Speer,
  *J. Stat. Phys.* **107** (2002), eq. (1.13)).
- **Formalization**: `Papers.arxiv_2505_15618.ssepProfileGreen` and
  `Papers.arxiv_2505_15618.ssepPerturbF` use upper limit $1$, satisfying $F(0) = \rho_1$,
  $F(1) = \rho_2$, and the Euler–Lagrange ODE `\label{F(x)}` with a $\Delta$-uniform polynomial
  residual $\Delta^3 (r_0 + r_1 \Delta + r_2 \Delta^2 + r_3 \Delta^3)$
  (`Papers.arxiv_2505_15618.ssepPerturbF_boundaries_and_residual`), whereas
  `Papers.arxiv_2505_15618.ssepPerturbFPrinted` violates $F(1) = \rho_2$ for smooth perturbations
  supported outside $[0, 1]$
  (`Papers.arxiv_2505_15618.ssepPerturbFPrinted_boundary_counterexample` in
  `Papers/arxiv_2505_15618/SSEPDensityMFT.lean`).

### 5. Section 16 (`main.tex` line 1800): Missing $S_1$ Factor in Quadratic Term of $I(q)$

- **Printed expression**: Eliminating $K$ from the parametric additivity expansion `\label{Iq-add}`
  ($q = S_1 - S_2 K + \frac{3}{2} S_3 K^2 + O(K^3)$,
  $I = \frac{1}{2} S_1 S_2 K^2 - (S_1 S_3 + \frac{1}{2} S_2^2) K^3 + O(K^4)$) yields
  $$I(q) = \frac{S_1 (q - j^*)^2}{2 S_2} + \frac{S_2^2 - S_1 S_3}{2 S_2^3} (q - j^*)^3 + O((q - j^*)^4),$$
  consistent with the Legendre-dual cumulant expansion $\mu(\lambda) = j^* \lambda + \frac{S_2}{2 S_1} \lambda^2 + \dots$
  on `main.tex` line 1806. In `\label{IIq-dev}` (`main.tex` line 1800), the quadratic term is
  printed as $\frac{(q - j^*)^2}{2 S_2}$, omitting the factor $S_1$ in the numerator.
- **Formalization**: `Papers.arxiv_2505_15618.bdQuadCubicApprox` proves the exact jet inversion
  up to 3rd derivative (`Papers.arxiv_2505_15618.bdParam_jet_inversion_mod_fourth`), the direct
  small-$K$ integral $O(K^4)$ expansion of `bdParamCurrent` and `bdParamRate` for general
  continuous transport coefficients (`Papers.arxiv_2505_15618.bdParamRate_sub_bdQuadCubicApprox_bound`
  in `Papers/arxiv_2505_15618/AdditivityJetAsymptotics.lean`), and the $\lambda$-uniform polynomial
  Legendre duality remainder $\lambda^4 (c_0 + c_1 \lambda + c_2 \lambda^2)$ with $O(\lambda^3)$
  Legendre stationarity (`Papers.arxiv_2505_15618.bdLegendre_jet_duality_mod_fourth`), while
  `Papers.arxiv_2505_15618.bdQuadCubicApproxPrinted` and
  `Papers.arxiv_2505_15618.bdQuadCubicApproxPrinted_counterexample` witness the discrepancy at
  $D = 1$, $\sigma = 1$, $\rho_1 = 3$, $\rho_2 = 1$ ($S_1 = S_2 = S_3 = 2$) in
  `Papers/arxiv_2505_15618/AdditivityPhaseTransitions.lean`.

### 6. Section 17 (`main.tex` line 1855): Omitted Square on $D(\bar{\rho})$ in Ring Instability Criterion

- **Printed expression**: On `main.tex` line 1852, the $O(\varepsilon^2)$ coefficient of the MFT
  action for a sinusoidal travelling wave $\rho(x, \tau) = \bar{\rho} + \varepsilon \sin(2\pi(x - v\tau))$
  has numerator $8 \pi^2 \sigma(\bar{\rho}) D(\bar{\rho})^2 - q^2 \sigma''(\bar{\rho})$ (minimized
  at $v = q \sigma'(\bar{\rho}) / \sigma(\bar{\rho})$). Three lines below in `\label{trans}`
  (`main.tex` line 1855), the instability condition is printed as
  $8 \pi^2 \sigma(\bar{\rho}) D(\bar{\rho}) - q^2 \sigma''(\bar{\rho}) < 0$, omitting the exponent
  $2$ on $D(\bar{\rho})$.
- **Formalization**: `Papers.arxiv_2505_15618.ringInstabilityDiscr` formalizes
  $8 \pi^2 \sigma(\bar{\rho}) D(\bar{\rho})^2 - q^2 \sigma''(\bar{\rho})$ and proves both nonlinear
  local stability when positive
  (`Papers.arxiv_2505_15618.ringWaveSliceAction_gt_flat_of_quadCoeff_pos`)
  and instability when negative
  (`Papers.arxiv_2505_15618.ringWaveSliceAction_lt_flat_of_discr_neg`).
  At $D(\rho) = 5$, $\sigma(\rho) = 2 \rho^2$, $\bar{\rho} = 1$, $q = 19$, the printed inequality
  $80 \pi^2 - 1444 < 0$ holds even though $400 \pi^2 - 1444 > 0$ so the flat profile remains a
  strict local minimum across all wave speeds $v$
  (`Papers.arxiv_2505_15618.ringInstabilityDiscrPrinted_counterexample` in
  `Papers/arxiv_2505_15618/CurrentPhaseTransitions.lean`).

### 7. Section 18 (`main.tex` line 1934): Parameter $\lambda$ on Left-Hand Side of Quenched MGF

- **Formalization note**: In `\label{quenched}` (`main.tex` line 1934), the left-hand side writes
  $\langle e^{Q_t} \rangle_{\mathrm{quenched}}$ while the right-hand side product and line 1936
  carry the tilt parameter $\lambda$ ($\langle e^{\lambda Q_t} \rangle_{\mathrm{quenched}}$).
  `Papers.arxiv_2505_15618.quenchedLogFactor` and
  `Papers.arxiv_2505_15618.tendsto_quenchedLogFactor_tsum` in
  `Papers/arxiv_2505_15618/InfiniteLineQuenched.lean` formalize the $\lambda$-parametrized
  generating function matching the right-hand side and the cumulant expansion on `main.tex`
  lines 1936–1940.

### 8. Section 18 (`main.tex` line 1958): Optimal Initial Profile for Non-Interacting Annealed Fluctuations

- **Printed expression**: Maximizing the non-interacting annealed variational functional
  `\label{eQannealed}` with free-energy density $f(\rho) = \rho \log \rho - \rho$ (`f'(\rho) = \log \rho`)
  gives the Euler–Lagrange condition
  $\log(\rho_0(y) / \rho_a) = \log(1 + (e^\lambda - 1) g(y / \sqrt{t}))$, hence
  $\rho_0(y) = \rho_a (1 + (e^\lambda - 1) g(y / \sqrt{t}))$, whose substitution directly produces
  the annealed cumulant formula $\mu_{\mathrm{annealed}}(\lambda) = \rho_a \int_{-\infty}^0 (e^\lambda - 1) g(z)\,dz$
  on line 1945. On line 1958, the profile is printed as
  $\rho_0(x) = \rho_a \exp[(e^\lambda - 1) g(y / \sqrt{t})]$ (retaining the outer $\exp$ after
  cancelling $\log$ on the left, and writing $x$ on the left and $y$ on the right).
- **Formalization**: `Papers.arxiv_2505_15618.annealedOptProfile` proves unique pointwise and
  integral optimality (`Papers.arxiv_2505_15618.annealedVarIntegrand_eq_iff`,
  `Papers.arxiv_2505_15618.integral_Iic_annealedVarIntegrand_opt`), while
  `Papers.arxiv_2505_15618.printedAnnealedOptProfile` and
  `Papers.arxiv_2505_15618.not_isMax_printed_annealed_optProfile` prove strict suboptimality of
  the printed exponential profile at $\rho_a = 1, \lambda = 1, t = 1$ in
  `Papers/arxiv_2505_15618/InfiniteLineAnnealed.lean`.

### 9. Appendix A (`main.tex` line 2006): Single-Site Weight $v(m)$ in Grand-Canonical ZRP Normalization

- **Printed expression**: In Appendix A (`main.tex` line 2006), the grand-canonical normalization
  identity following saddle-point evaluation of $Z_L(N)$ is printed as
  $$1 = \exp(f(\rho) - \rho f'(\rho)) \sum_{m \ge 0} \exp(m f'(\rho)),$$
  omitting the single-site zero-range weight $v(m) = \prod_{k=1}^m u(k)^{-1}$ (`main.tex` line
  1998) inside the sum.
- **Formalization**: `Papers.arxiv_2505_15618.zrpGrandNormTrue` includes the weight $v(m)$
  (`Papers.arxiv_2505_15618.zrpWeight`) and verifies identity equal to $1$ on independent
  particles ($u(n) = n$, $v(m) = 1 / m!$, $f(\rho) = \rho \log \rho - \rho$ via
  `Papers.arxiv_2505_15618.zrpGrandNormTrue_natCast_rwFreeEnergy`), whereas
  `Papers.arxiv_2505_15618.zrpGrandNormPrinted` evaluates to $2 / \sqrt{e} \neq 1$ at
  $\rho = 1 / 2$ and diverges for $\rho \ge 1$
  (`Papers.arxiv_2505_15618.zrpGrandNormPrinted_rwFreeEnergy_half_ne_one`,
  `Papers.arxiv_2505_15618.not_summable_zrpGrandNormPrinted_rwFreeEnergy` in
  `Papers/arxiv_2505_15618/ZeroRangeProcess.lean`).
