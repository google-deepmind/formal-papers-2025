# Nearly Optimal Chaotic Desynchronization of Neural Oscillators (`arXiv:2509.19531v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms of the mathematical models, variational optimality conditions, phase-response-curve (PRC) control approximations, coupled neural population dynamics, and event-triggered energy statistics in Jeff Moehlis, Michael Zimet, and Faranak Rajabi, *Nearly Optimal Chaotic Desynchronization of Neural Oscillators* (`arXiv:2509.19531v1`).

## Source & Attribution

- **Title**: *Nearly Optimal Chaotic Desynchronization of Neural Oscillators*
- **Author(s)**: Jeff Moehlis, Michael Zimet, and Faranak Rajabi
- **Copyright**: Copyright © 2025 Jeff Moehlis, Michael Zimet, and Faranak Rajabi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.19531 (`arXiv:2509.19531v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2509_19531`:

1. **Phase-Reduced Oscillator Dynamics & Finite-Time Lyapunov Exponent (`PhaseDynamics.lean`)**:
   - Single-oscillator phase dynamics $\dot{\theta} = \omega + Z(\theta) u(t)$ with $\omega = 2\pi / T$, capacitive scaling $u(t) = I(t)/C$, directional isochron phase reduction (`PaperLib.Dynamics.PhaseReduction.Isochrons`), global Lipschitz bounds for $2\pi$-periodic $C^1$ PRCs, existence/uniqueness of phase trajectories via `ODE.nonautFlow`, and small-input $L^1$/$L^2$ bounds for $\theta(t) \approx \omega t$.
   - Two-oscillator phase difference $\phi = \theta_2 - \theta_1$, zero-separation invariance, non-collision, strict phase-order preservation, quadratic Taylor remainder bounds, finite-time Lyapunov exponent $\Lambda = T^{-1}\int_0^T Z'(\theta(s)) u(s)\,ds$ (`Dynamics.periodAverage`), linearized variational ODE $\dot{\psi} = Z'(\theta) u \psi$, global Grönwall $O(\phi_0^2)$ terminal error bound for all $\phi_0 \in \mathbb{R}$, and sensitivity derivative $e^{\Lambda T}$ at $\phi_0 = 0$.
   - Sinusoidal ($Z_{\sin}(\theta) = 0.5\sin\theta$), SNIPER ($Z_{\mathrm{sniper}}(\theta) = 0.3(1 - \cos\theta)$), and $M$-harmonic Fourier PRCs with analyticity, $2\pi$-periodicity, derivatives, non-constancy, and a non-degenerate benchmark (`exists_phaseDynamics_benchmark`).
2. **Optimal Control TPBVP, PRC Approximations & Synchronization (`OptimalControl.lean`)**:
   - Stimulus energy $\int_0^T u(t)^2\,dt$, desynchronization cost $G[u] = \int_0^T [u(t)^2 - \beta Z'(\theta(t)) u(t)]\,dt = E[u] - \beta T \Lambda$, periodic steering constraints $\theta(0) = 0$, $\theta(T) = 2\pi$, and Footnote 1 zero-control baseline ($\Lambda = 0, G[0] = 0$).
   - Canonical Pontryagin Hamiltonian (`Dynamics.pontryaginHamiltonian`), strict pointwise minimization at $u^* = [\beta Z'(\theta) + \lambda Z(\theta)]/2$, two-point boundary value problem (TPBVP), Hamiltonian conservation along TPBVP solutions, integrated Euler–Lagrange first-variation sufficiency and necessity (`integral_firstVariation_eq_of_endpoint_zero`, `isOptimalDesyncTPBVP_of_firstVariation_zero`), and exact TPBVP existence on `sinPRC` via Hamiltonian quadrature (`exists_isOptimalDesyncTPBVP_sinPRC`).
   - Analytical approximations $\tilde{u}_1^*(t) = \frac{\beta}{2} Z'(\omega t)$ and $\tilde{u}_2^*(t) = \frac{\beta}{2} Z'(\omega t) - \frac{\beta^2}{8\omega}[Z'(\omega t)]^2 Z(\omega t)$, leading-order costate $\lambda_c(t) = -\frac{\beta^2}{4\omega}[Z'(\omega t)]^2 + c$, Fundamental Theorem of Calculus proof that $\int_0^T Z'(\omega s) Z(\omega s)\,ds = 0$ makes $\Lambda_{\mathrm{approx}}(c)$ independent of $c$, closed-form formulas and approximate FTLEs on `sinPRC` ($\beta/16$) and `sniperPRC` ($9\beta/400$), strictly positive single-cycle energies for both $\tilde{u}_1^*$ and $\tilde{u}_2^*$, energy-matching rescaling $u_i^*(t)$, and negative-$\beta$ synchronization formulation ($\beta < 0$).
3. **Reduced Hodgkin–Huxley Model, Electrotonic Population Coupling & Event-Based Control (`HodgkinHuxley.lean`)**:
   - Removable-singularity extension of $x / (1 - e^{-x})$ via $(\int_0^1 e^{-sx}\,ds)^{-1}$, RHH gating kinetics ($a_m, b_m, m_\infty, a_n, b_n, n_\infty$), $C^1$ regularity, Appendix biophysical parameters, and positive invariance of $n(t) \in [0, 1]$.
   - All-to-all electrotonically coupled $N$-neuron RHH population with population mean voltage and voltage variance instantiated via `ProbabilityTheory.sampleMean` and `ProbabilityTheory.sampleVariance`, mean-voltage evolution (cancellation of conservative coupling currents), synchronized manifold invariance, exponential voltage-variance dissipation $\mathrm{Var}(V(t)) = e^{-2\alpha(t-a)}\mathrm{Var}(V(a))$, and an explicit $N = 100$ variance-decay witness.
   - Threshold-triggered single-cycle event-based control scheme, disjointness of $T$-separated cycle windows, exact multi-cycle horizon energy $\int_0^{T_{\mathrm{sim}}} u(t)^2\,dt = |\tau| \int_0^T w(s)^2\,ds$, and $N = 100$ population benchmarks.
4. **Gaussian Population Noise Ensemble & Table I Energy Statistics (`PopulationNoise.lean`)**:
   - Zero-mean Gaussian intrinsic noise law $\mathcal{N}(0, 2D)$ modeling $\eta_i = \sqrt{2D}\,\mathcal{N}(0, 1)$, mean-noise variance scaling $2D / N$ ($1/25$ at $N = 100, D = 2$), expected population dispersion $\frac{N-1}{N}(2D)$ ($99/25$), and concrete $100$-neuron probability space realization.
   - Canonical empirical sample statistics (`ProbabilityTheory.sampleMean`, `ProbabilityTheory.unbiasedSampleVariance`, `ProbabilityTheory.unbiasedSampleStdDev`), fixed-waveform multi-run event-triggered mean/standard-deviation/relative-excess scaling laws and $100$-run benchmark, Table I mean energy ordering ($78.63 < 83.02 < 99.49$), relative excess percentages, and formal verification of the Table I vs. prose $5.58\%$ vs. $5.8\%$ comparison documented under [Formalization Notes](#formalization-notes).

Figures 1–8 and Table I in Sections III–V of `cdc25.tex` report numerical shooting and stochastic population simulation outputs; this formalization proves the exact governing differential equations, variational optimality and existence results, analytical approximations, statistical moment laws, fixed-waveform energy accounting, and Table I arithmetic comparisons.

## Formalization Notes

1. **Table I relative excess energy for $u_2^*(t)$ (`cdc25.tex:304` vs. Table I at `cdc25.tex:313`, `arXiv:2509.19531v1`)**:
   - **Compiled claim**: In Section IV (`cdc25.tex:304`), referring to Table I (`\label{table:2}`, `cdc25.tex:313`), the prose states that when $u_2^*(t)$ is used in the 100-run event-based control benchmark, "this scheme only requires approximately $5.8\%$ more energy" than the optimal input $u^*(t)$.
   - **Formalization note**: Table I (`cdc25.tex:313`) reports mean energies `78.63` for $u^*(t)$ and `83.02` for $u_2^*(t)$. From those reported means, the relative excess energy is
     $$\frac{83.02 - 78.63}{78.63} \times 100\% = \frac{43900}{7863}\% \approx 5.5831\%,$$
     which lies strictly in $(5.5\%, 5.6\%)$. Even allowing full $\pm 0.005$ two-decimal rounding uncertainty in both Table I entries (`78.625 ≤ mOpt ≤ 78.635`, `83.015 ≤ mU2 ≤ 83.025`), the relative excess remains strictly below $5.65\%$ and cannot reach $5.8\%$.
   - **Formalized theorems** (standard Lean axioms only):
     - `Papers.arxiv_2509_19531.tableOne_u2_relativeExcessPercent_bounds` proves `5.5 < relativeExcessPercent tableOneU2Mean tableOneOptMean < 5.6`.
     - `Papers.arxiv_2509_19531.tableOne_u2_relativeExcessPercent_ne_claimed` proves `relativeExcessPercent tableOneU2Mean tableOneOptMean ≠ 5.8`.
     - `Papers.arxiv_2509_19531.tableOne_u2_relativeExcessPercent_rounding_lt_claimed` proves `relativeExcessPercent mU2 mOpt < 5.65 ∧ relativeExcessPercent mU2 mOpt ≠ 5.8` for all `mOpt, mU2` within `1 / 200` of the Table I entries.
   - **Impact**: Minor arithmetic difference in the prose summary of Table I; the exact figure ($5.58\%$) strengthens the paper's qualitative conclusion that $u_2^*(t)$ uses far less excess energy than $u_1^*(t)$ (`26.53%`, matching the text's `26.5%`).

## Module Map

- [`Papers/arxiv_2509_19531.lean`](Papers/arxiv_2509_19531/): Top-level umbrella importing all modules below.
- [`Papers/arxiv_2509_19531/PhaseDynamics.lean`](Papers/arxiv_2509_19531/PhaseDynamics.lean): Phase reduction, two-oscillator phase difference, finite-time Lyapunov exponent, global variational Grönwall bound, and benchmark PRCs.
- [`Papers/arxiv_2509_19531/OptimalControl.lean`](Papers/arxiv_2509_19531/OptimalControl.lean): Optimal control cost functional, Pontryagin / Euler–Lagrange TPBVP necessity and existence, analytical approximations $\tilde{u}_1^*$ and $\tilde{u}_2^*$, energy rescaling, and negative-$\beta$ synchronization.
- [`Papers/arxiv_2509_19531/HodgkinHuxley.lean`](Papers/arxiv_2509_19531/HodgkinHuxley.lean): Reduced Hodgkin–Huxley dynamics, electrotonic population coupling, and event-based threshold control.
- [`Papers/arxiv_2509_19531/PopulationNoise.lean`](Papers/arxiv_2509_19531/PopulationNoise.lean): Gaussian population noise ensemble, fixed-waveform multi-run energy statistics, and Table I comparisons.
