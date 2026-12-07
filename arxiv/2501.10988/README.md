# A numerical Fourier cosine expansion method with higher order Taylor schemes for fully coupled FBSDEs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Balint Negyesi and Cornelis W. Oosterlee, *"A numerical Fourier cosine expansion method with higher order Taylor schemes for fully coupled FBSDEs"* (`arXiv:2501.10988v1`).

## Formalization Notes

The notes below record verified mathematical statement discrepancies and minor typographical notes in `arXiv:2501.10988v1` (Balint Negyesi and Cornelis W. Oosterlee, *"A numerical Fourier cosine expansion method with higher order Taylor schemes for fully coupled FBSDEs"*).

### 1. Uncentered vs. Centered Time-Weighted Wiener Integral in Proposition 3.1

- **Location**: Section 3, Proposition 3.1, Eq. (24).
- **Note**: Proposition 3.1, Eq. (24), states the identity
  $$\mathbb{E}_n^x\Big[\Big(\int_{t_n}^{t_{n+1}} s\,\mathrm{d}W_s\Big) v(t_{n+1}, X_{n+1}^{\pi, \varphi, \zeta})\Big] = \frac{\Delta t_n}{2}\,\mathbb{E}_n^x\big[\Delta W_n\,v(t_{n+1}, X_{n+1}^{\pi, \varphi, \zeta})\big],$$
  whereas the proof (Eq. (25)) establishes the factor $\frac{\Delta t_n}{2}$ for the centered increment $\Delta B_n \coloneqq \int_{t_n}^{t_{n+1}} (s - t_n)\,\mathrm{d}W_s$. Since $\int_{t_n}^{t_{n+1}} s\,\mathrm{d}W_s = \Delta B_n + t_n\,\Delta W_n$, the prefactor $\frac{\Delta t_n}{2}$ holds for $\Delta B_n$ at every $t_n \ge 0$ and for $\int_{t_n}^{t_{n+1}} s\,\mathrm{d}W_s$ at $t_n = 0$, whereas for $t_n > 0$ the uncentered integral satisfies
  $$\mathbb{E}_n^x\Big[\Big(\int_{t_n}^{t_{n+1}} s\,\mathrm{d}W_s\Big) v(t_{n+1}, X_{n+1}^{\pi, \varphi, \zeta})\Big] = \Big(\frac{\Delta t_n}{2} + t_n\Big)\,\mathbb{E}_n^x\big[\Delta W_n\,v(t_{n+1}, X_{n+1}^{\pi, \varphi, \zeta})\big].$$
  In fact, the extra $+ t_n$ term is essential in the Crisan–Manolarakis scheme (Section 2.2, Eq. (12)): substituting $\frac{\Delta t_n}{2} + t_n$ into $\frac{4\Delta t_n + 6t_n}{(\Delta t_n)^2}\mathbb{E}_n^x[V_{n+1}\Delta W_n] - \frac{6}{(\Delta t_n)^2}\mathbb{E}_n^x[(\int_{t_n}^{t_{n+1}} s\,\mathrm{d}W_s) V_{n+1}]$ cancels $+6t_n$ and yields $\frac{1}{\Delta t_n}\mathbb{E}_n^x[V_{n+1}\Delta W_n]$, establishing the inclusion of Proposition 3.1 for all $t_n \ge 0$.
- **Counterexample and formalization**:
  - Counterexample at $t_n = 1/2 > 0$ on standard Brownian motion (`stdWienerInfinitePi`, `gluedWienerProcess`) with smooth radially decaying observable $v(y) = y \exp(-y^2 / 2)$: `Papers.arxiv_2501_10988.exists_crisan_uncentered_ibp_counterexample` in [`CrisanIntegrationByParts.lean`](Papers/arxiv_2501_10988/CrisanIntegrationByParts.lean).
  - Corrected integration-by-parts identities and full scheme inclusion for all $t_n \ge 0$: `Papers.arxiv_2501_10988.integral_weightedWienerIncrement_mul_comp_wienerIncrement`, `Papers.arxiv_2501_10988.integral_uncenteredWeightedWienerIncrement_mul_comp_wienerIncrement`, `Papers.arxiv_2501_10988.condExp_uncenteredWeightedWienerIncrement_mul_secondOrderTaylor_ae_eq`, and `Papers.arxiv_2501_10988.crisanManolarakis_in_zhaoTheta_ae_eq` in [`CrisanIntegrationByParts.lean`](Papers/arxiv_2501_10988/CrisanIntegrationByParts.lean).

### 2. Example 1 Drift Denominator and Driver Parenthesization

- **Location**: Section 4.1, Example 1 display.
- **Note**: In the transcription of Example 1 from Milstein and Tretyakov (2006) / Ruijter and Oosterlee (2016, Example 1), the drift prints $\mu(t, x, y, z) = x(1 + x^2) / (2 + x^2)$ instead of $x(1 + x^2) / (2 + x^2)^3$, and the driver places the term $-x^2 / (t + 1)$ inside the product $((1 + x^2) / (2 + x^2))^2 (1 - \frac{2x^2}{t+1} - \frac{x^2}{t+1})$ instead of outside that product as $((1 + x^2) / (2 + x^2))^2 (1 - \frac{2x^2}{t+1}) - \frac{x^2}{t+1}$. Under the compiled display, the stated decoupling pair $u(t, x) = \exp(-x^2 / (t + 1))$, $v(t, x) = -\frac{2x(1+x^2)}{(t+1)(2+x^2)}\exp(-x^2/(t+1))$ does not satisfy the coupled Feynman–Kac PDE (Section 1, Eq. (2)): at $(t, x) = (0, 1)$, the parabolic PDE residual equals $-\frac{17}{27} e^{-1} \ne 0$.
- **Counterexample and formalization**:
  - Compiled-display residual evaluation and non-solution proof: `Papers.arxiv_2501_10988.coupledPDEResidual_example1Compiled_at_zero_one`, `Papers.arxiv_2501_10988.coupledPDEResidual_example1Compiled_ne_zero`, and `Papers.arxiv_2501_10988.not_solvesCoupledFeynmanKacPDE_example1Compiled` in [`BenchmarkExamples.lean`](Papers/arxiv_2501_10988/BenchmarkExamples.lean).
  - Exact Feynman–Kac PDE verification under the Milstein–Tretyakov / Ruijter–Oosterlee coefficients for all $T > 0$: `Papers.arxiv_2501_10988.solvesCoupledFeynmanKacPDE_example1` in [`BenchmarkExamples.lean`](Papers/arxiv_2501_10988/BenchmarkExamples.lean).

### 3. Minor Typographical Notes (Hand-Checked Against Statements)

The following typographical slips in `arXiv:2501.10988v1` do not affect the formal definitions or theorems, which implement the intended mathematical expressions:

1. **General second-order step drift argument (Section 2.1, Eq. (6))**: prints $\bar{m}^{\varphi, \zeta}(t, x)(t - t_n)$, whereas the discrete step in Section 3, Eq. (13), and weak Taylor moment matching evaluate $\bar{m}^{\varphi, \zeta}$ at the left grid point $(t_n, x)$ (`secondOrderTaylorStep` in [`Discretization.lean`](Papers/arxiv_2501_10988/Discretization.lean)).
2. **Backward scheme argument suppression (Section 2.2, Eqs. (11)–(12))**: suppresses the spatial argument $x$ or $X_{n+1}^{\pi, \varphi, \zeta}$ in $\sigma$ and $f$ in the Zhao–Li–Zhang $\theta$-scheme (Eq. (11)), writes $y(t_{n+1}, x)$ in the Crisan–Manolarakis $Z$-step (Eq. (12)) for $y(t_{n+1}, X_{n+1}^{\pi, \varphi, \zeta})$, and writes $\theta_4 \le \theta_3$ in the discussion following Eq. (11) where the parameter constraints immediately above specify $|\theta_4| \le \theta_3$ (`IsZhaoThetaParam`, `zhaoThetaZStep`, `crisanManolarakisZStep` in [`Discretization.lean`](Papers/arxiv_2501_10988/Discretization.lean)).
3. **Noncentral $\chi^2$ characteristic function denominator (Section 3, proof of Lemma 3.1, Eq. (18))**: prints `/(1 - 2iu)^{-\nu/2}` instead of `/(1 - 2iu)^{\nu/2}` (equivalently `*(1 - 2iu)^{-\nu/2}`), and writes $\bar{\mu}^{\varphi, \zeta}$ for $\bar{m}^{\varphi, \zeta}$ in the preceding proof lines (Eq. (17)); Lemma 3.1 (Eq. (16)) itself is unaffected (`charFun_map_secondOrderTaylor` in [`CharacteristicMoments.lean`](Papers/arxiv_2501_10988/CharacteristicMoments.lean)).
4. **Order $k = 2$ cosine moment display (Section 3, following Lemma 3.2)**: omits `+` at the line break between the two real-part summands and leaves `(k - 1)` unspecialized instead of `2 - 1 = 1` (`integral_cos_mul_sq_secondOrderTaylor_gaussianReal` in [`CharacteristicMoments.lean`](Papers/arxiv_2501_10988/CharacteristicMoments.lean)).
5. **Bivariate Gaussian density display (Section 3, proof of Proposition 3.1, Eq. (27))**: omits division by $(\Delta t_n)^4 / 12$ in the exponent, writes $2\pi(\Delta t_n)^4 / 12$ for $2\pi\sqrt{(\Delta t_n)^4 / 12}$, and writes $\Delta t_n \xi^2$ for $\Delta t_n \eta^2$ in the subsequent differentiation and integration-by-parts displays (`integral_weightedWienerIncrement_mul_comp_wienerIncrement` in [`CrisanIntegrationByParts.lean`](Papers/arxiv_2501_10988/CrisanIntegrationByParts.lean)).
6. **Frequency factor $\pi$ in BCOS equations (Section 3, Eqs. (28)–(29), and Section 3.1, Picard initialization display)**: writes $\Phi_n^{\pi, \varphi, \zeta}(k / (b - a) \mid x)$ omitting $\pi$ in $k\pi / (b - a)$ (`bcosZStep`, `bcosYExplicitPart` in [`CoupledBCOSAlgorithm.lean`](Papers/arxiv_2501_10988/CoupledBCOSAlgorithm.lean)).
7. **Picard update formula (Section 3.1, Picard iterations paragraph)**: writes $y^{(0)}(t_{n+1}, x)$ for $y^{(0)}(t_n, x)$ in the initialization and omits the implicit driver term $\theta_1 \Delta t_n f(t_n, x, y^{(p)}(t_n, x), z(t_n, x))$ in the displayed Picard update (`bcosPicardGridStep` in [`CoupledBCOSAlgorithm.lean`](Papers/arxiv_2501_10988/CoupledBCOSAlgorithm.lean)).
8. **Algorithm 1 terminal $Z$-step and complexity expression (Section 3.1, Algorithm 1, and Section 3.2)**: Algorithm 1 (Step 3) omits $\partial_x g(x_i)$ and writes $N - 1$ for $K - 1$ (`IsTerminalControlFixedPoint` in [`CoupledBCOSAlgorithm.lean`](Papers/arxiv_2501_10988/CoupledBCOSAlgorithm.lean)); the overall complexity display in Section 3.2 prints $\mathcal{O}(N(N + N^2 + PN + N\log(N)))$ with $N$ in place of $K$ inside the parentheses (`bcosTotalOps` in [`CoupledBCOSAlgorithm.lean`](Papers/arxiv_2501_10988/CoupledBCOSAlgorithm.lean)).

## Source & Attribution

- **Title**: *A numerical Fourier cosine expansion method with higher order Taylor schemes for fully coupled FBSDEs*
- **Author(s)**: Balint Negyesi, Cornelis W. Oosterlee
- **Copyright**: Copyright © 2025 Balint Negyesi, Cornelis W. Oosterlee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.10988 (`arXiv:2501.10988v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Overview

Every declaration in this formalization lives inside `namespace Papers.arxiv_2501_10988` and is verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization covers all analytical definitions, lemmas, propositions, algorithmic constructions, error metrics, and benchmark PDE/Riccati equations in `arXiv:2501.10988v1`:

- **Sections 1–2 (Coupled FBSDEs, Decoupling Calculus, and Discrete-Time Schemes)**: decoupled coefficient compositions $\bar{f}^{\varphi, \zeta}(t, x) = f(t, x, \varphi(x), \zeta(x))$ with first- and second-order spatial chain rules; the coupled quasi-linear Feynman–Kac PDE and continuous-time martingale/conditional-expectation verification (`SolvesCoupledFeynmanKacPDE.isBSDEMartingaleSolution`); deterministic time partitions; general second-order Itô–Taylor forward schemes unifying Euler–Maruyama, Milstein, and simplified order 2.0 weak Taylor transitions with exact local first- and second-moment matching; and one-step higher-order backward BSDE discretizations (Zhao–Li–Zhang generalized $\theta$-scheme and Crisan–Manolarakis scheme).
- **Section 3 (Characteristic Functions & Gaussian Integration by Parts)**:
  - **Lemma 3.1** (`charFun_map_secondOrderTaylor`, `condExp_exp_secondOrderTaylor_ae_eq`): closed-form characteristic function of second-order Itô–Taylor Markov transitions proved via completing the square and the degree-1 noncentral $\chi'^2_1$ distribution.
  - **Lemma 3.2** (`bcosMomentIntegral_succ`, `bcosMomentIntegral_pos`, `integral_cos_mul_pow_secondOrderTaylor_gaussianReal`): Gaussian integration-by-parts recurrence for $J_k(x \mid u)$ and Fourier cosine moment specializations for $k \in \{0, 1, 2\}$.
  - **Proposition 3.1** (`integral_weightedWienerIncrement_mul_comp_wienerIncrement`, `integral_uncenteredWeightedWienerIncrement_mul_comp_wienerIncrement`, `crisanManolarakis_in_zhaoTheta_ae_eq`): Gaussian integration by parts for centered and uncentered time-weighted Wiener increments and exact inclusion of the Crisan–Manolarakis discretization in the generalized $\theta$-scheme at $(\theta_1 = 1/2, \theta_3 = 1 - \theta_2, \theta_4 = 0)$.
- **Sections 3.1–3.2 (Fourier Cosine Expansions, Type-II DCT, and Coupled BCOS Algorithm)**: finite halved-zero cosine series (`cosExpansion`), exact analytical first and second spatial derivative series (`cosExpansionDeriv1`, `cosExpansionDeriv2`), $L^2([a, b])$ cosine orthogonality, midpoint Type-II DCT recovery (`dctCoeff_cosExpansion`), quantitative $O(K^{-2})$ midpoint-quadrature error bounds (`abs_cosFourierCoeff_sub_dctCoeff_le_of_bounds`), explicit COS decoupling derivative identities, sup-norm Picard contraction (`contractingWith_bcosPicardGridStep`), the backward sweep of Algorithm 1 (`bcosBackwardSweep`), and operation counts (`bcosTotalOps`).
- **Section 4 (Error Estimators and Benchmark FBSDE Systems)**: discrete Monte Carlo strong $L^2$ and initial-time weak error estimators (`mcStrongErrorPathMax`, `mcStrongErrorZ`, `mcTotalStrongError`, `weakErrorY0`, `weakErrorZ0`, `totalWeakErrorT0`), exact analytical Feynman–Kac PDE verification for Examples 1 and 2 (`solvesCoupledFeynmanKacPDE_example1`, `solvesCoupledFeynmanKacPDE_example2`), and coupled Riccati ODE verification with a non-degenerate $(x, y, z)$-coupled witness for Example 3 (`solvesCoupledFeynmanKacPDE_example3_of_riccati`, `exists_solvesExample3Riccati_coupled_witness`). Empirical Monte Carlo simulation outputs and CPU runtime tables in Section 4 are numerical experiments rather than deductive mathematical claims; the mathematical formulas for all error metrics and benchmark equations are formalized.

See `## Formalization Notes` for verified statement discrepancies and typographical notes in `arXiv:2501.10988v1`.

## Module Map

| Module | Source Section | Summary |
|:--- |:--- |:--- |
| [`Papers.arxiv_2501_10988`](Papers/arxiv_2501_10988/) | All | Root export module importing all six formalization components. |
| [`Discretization.lean`](Papers/arxiv_2501_10988/Discretization.lean) | Sections 1–2 | Decoupled coefficient derivatives, coupled Feynman–Kac PDE, time partitions, Euler/Milstein/2.0-weak-Taylor steps, Zhao $\theta$-scheme, and Crisan $Z$-step. |
| [`CosineTransform.lean`](Papers/arxiv_2501_10988/CosineTransform.lean) | Section 3 | Halved-zero finite cosine series, exact 1st/2nd spatial derivative series, $L^2$ orthogonality, Type-II DCT recovery, and $O(K^{-2})$ quadrature error bounds. |
| [`CharacteristicMoments.lean`](Papers/arxiv_2501_10988/CharacteristicMoments.lean) | Section 3 | Lemma 3.1 transition characteristic function via noncentral $\chi'^2_1$, shifted COS kernel $\Phi$, Lemma 3.2 $J_k$ recurrence, and cosine moment identities. |
| [`CrisanIntegrationByParts.lean`](Papers/arxiv_2501_10988/CrisanIntegrationByParts.lean) | Sections 2.2, 3 | Centered/uncentered weighted Wiener increments, bivariate Gaussian covariance, Proposition 3.1 Crisan-in-Zhao inclusion, and $t_n > 0$ counterexample. |
| [`CoupledBCOSAlgorithm.lean`](Papers/arxiv_2501_10988/CoupledBCOSAlgorithm.lean) | Sections 3.1–3.2 | Coupled BCOS updates, explicit COS derivative substitutions, sup-norm Picard contraction, Algorithm 1 backward sweep, and operation counts. |
| [`BenchmarkExamples.lean`](Papers/arxiv_2501_10988/BenchmarkExamples.lean) | Sections 1–2, 4 | Continuous coupled Feynman–Kac BSDE verification, Monte Carlo strong/weak error estimators, and Examples 1–3 PDE/Riccati verifications. |
