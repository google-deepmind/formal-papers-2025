# A New Class of Finite Difference Methods: The Zigzag Schemes (`arXiv:2505.17969v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lorenzo Poggioni, Didier Clamond, and Yves D'Angelo, *"A new class of finite difference methods: The zigzag schemes"*, `arXiv:2505.17969v1` (2025).

All declarations live inside `namespace Papers.arxiv_2505_17969` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or conditional conjecture hypotheses.

## Scope

This formalization covers all analytical definitions, algebraic identities, asymptotic limits, spectral transfer functions ($\sigma$-factors), and von Neumann stability results in Sections 2–5 of `arXiv:2505.17969v1`:

- **Section 2 (Equations (1)–(11))**: Collocated and staggered centred finite difference weights $C_N^j, \breve{C}_N^j$, infinite-order limits $C_\infty^j = 2(-1)^{j+1}$ and $\breve{C}_\infty^j = 4(-1)^{j+1}/((2j-1)\pi)$, Lanczos $\sigma$-factor $\sigma_c(k, N)$, higher-order even and odd centred derivative operators $D^{(2p)}, D^{(2p+1)}$ and their pure-frequency Fourier formulas, and overflow-free `log1p` and $\Gamma$ representations of $(N!)^2 / ((N + j)!(N - j)!)$.
- **Section 3 (Equations (12)–(17))**: One-sided forward and backward finite difference weights $D_N^j$, first- and second-derivative operators, $\sigma$-factors $\sigma_{\mathrm{F/B}}(k, N)$, symmetry and Nyquist properties, and factorial divergence $|D_N^j| \sim N^j / j!$ as $N \to \infty$.
- **Section 4 (Figures 1–3, Equations (18)–(33))**: Alternating integer and half-integer zigzag stencils, exact Lagrange-derived collocated weights $Z_N^j$ and staggered weights $\breve{Z}_N^j$, $N$-th order polynomial and monomial exactness proofs for all $N \ge 1$ (resolving the open proof noted in Footnote 1 of the paper), closed-form factorial formulas, verification of all 36 entries of Figure 3 (`\label{TabCoeffsZigzag}`, called Table 3 in prose), infinite-order limits $Z_\infty^j$, Wallis/Stirling asymptotic decay $|Z_\infty^j| \sim 1 / \sqrt{\pi \lfloor j / 2 \rfloor}$ as $j \to \infty$, complex and real power series expansions for $\mathrm{arcsinh}(X)$ and $\log((1 + \sqrt{1 + X^2})/2)$ on $|X| \le 1$, infinite-series representation of $\sigma_Z(k, \infty)$ for all $k \ne 0$, and convergence $\sigma_Z(k, N) \to \sigma_Z(k, \infty)$ as $N \to \infty$ for all $k \in \mathbb{R}$ ($k_{\max} \ne 0$).
- **Sections 5.1–5.2 (Table 2, Figures 4–7, Equations (34)–(60))**: Traveling-wave solution and semi-discrete Fourier reduction for the linear advection equation $u_t + c u_x = 0$, explicit Euler and second-order Runge–Kutta (RK2, Table 2 `\label{ButcherTab}`) von Neumann amplification factors connected to `ButcherTableau.stabilityFunction`, and exact stability intervals and unconditional instability theorems for centred schemes ($N \ge 1$), forward schemes ($N = 1, 2, 3$), and forward-first zigzag schemes ($N = 1, 2, 3, 4$), including the exact critical CFL number $\lambda_c = -\sqrt[3]{2}(\sqrt[3]{3})^2 / 3$ and strict inclusion $[-1/2, 0] \subset [\lambda_c, 0]$.

Table 1 in Section 2.4 (empirical CPU timing benchmarks), Section 5.3 (numerical root-finding tables to $\pm 10^{-4}$ for RK3–RK7 integrators and order-$300$ staggered extrapolations), and Section 6 / Appendices A–I (discrete grid-simulation plots, numerical energy-loss experiments, and contour plot grids) contain non-theorem numerical benchmarks, tables, and plots rather than analytical theorems.

## Module Map

| Source Section (`zigzag.tex`) | Lean Module | Key Declarations |
| --- | --- | --- |
| Sections 2.1–2.4, Section 3 (Eqs. (1)–(17)) | `Papers/arxiv_2505_17969/ClassicalSchemes.lean` | `centredCoeff`, `centredCoeffInf`, `tendsto_centredCoeff`, `centredDiff1`, `centredDiff2`, `centredDiffEven`, `centredDiffOdd`, `centredDiffEven_exp_I`, `centredDiffOdd_exp_I`, `staggeredCentredCoeff`, `staggeredCentredCoeffInf`, `tendsto_staggeredCentredCoeff`, `centredSigma`, `centredFactorialRatio_eq_exp_sum_log1p`, `centredFactorialRatio_eq_exp_gamma`, `forwardCoeff`, `forwardDiff1`, `backwardDiff1`, `forwardBackwardSigma`, `tendsto_abs_forwardCoeff_div` |
| Section 4.1 (Figs. 1–3, Eqs. (18)–(25)) | `Papers/arxiv_2505_17969/ZigzagSchemes.lean` | `zigzagNode`, `zigzagNode_injective`, `zigzagCoeff`, `zigzagCoeff_polynomial_exact`, `zigzagDiff1`, `zigzagDiff1_monomial_exact`, `zigzagDiff2`, `zigzagDiff2_monomial_exact`, `zigzagCoeffPaper`, `zigzagCoeffClosedForm`, `zigzagCoeff_eq_closedForm`, `zigzagCoeffPaper_seven_six_ne_zigzagCoeff`, `zigzagCoeff_table_verified` |
| Section 4.3 (Eqs. (32)–(33)) | `Papers/arxiv_2505_17969/StaggeredZigzagSchemes.lean` | `staggeredZigzagNode`, `staggeredZigzagNode_injective`, `staggeredZigzagCoeff`, `staggeredZigzagCoeff_polynomial_exact`, `staggeredZigzagCoeffClosedForm`, `staggeredZigzagCoeff_eq_closedForm`, `staggeredZigzagDiff1`, `staggeredZigzagDiff1_monomial_exact` |
| Sections 4.1–4.2 (Eqs. (26)–(31)) | `Papers/arxiv_2505_17969/ZigzagSigma.lean` | `zigzagCoeffInf`, `tendsto_zigzagCoeff`, `tendsto_zigzagCoeffInf`, `zigzagSigma`, `zigzagDiff1_exp_I`, `zigzagSigma_conj`, `zigzagSigma_neg`, `zigzagSigma_zero`, `zigzagSigma_one_eq`, `zigzagSigma_two_eq`, `zigzagSigma_three_eq`, `zigzagSigma_four_eq`, `zigzagSigmaInf`, `zigzagArsinhTerm`, `zigzagArsinhTermPaper`, `zigzagArsinhTermPaper_two_ne` |
| Sections 4.1–4.2 (Eqs. (26), (30)–(31)) | `Papers/arxiv_2505_17969/ZigzagSeries.lean` | `tendsto_centralBinom_mul_sqrt`, `tendsto_abs_zigzagCoeffInf_even_mul_sqrt`, `tendsto_abs_zigzagCoeffInf_odd_mul_sqrt`, `tsum_zigzagArsinhTermC_eq_of_closedBall`, `tsum_zigzagLogHalfTermC_eq_of_closedBall`, `hasSum_zigzagArsinhTerm`, `hasSum_zigzagArsinhTerm_log`, `hasSum_zigzagLogHalfTerm` |
| Section 4.2 (Eq. (29)) | `Papers/arxiv_2505_17969/ZigzagSigmaInf.lean` | `zigzagSigmaInfTerm`, `hasSum_zigzagSigmaInf`, `tendsto_zigzagSigma` |
| Sections 5.1, 5.2.1–5.2.3 (Table 2, Figs. 4–7, Eqs. (34)–(56)) | `Papers/arxiv_2505_17969/VonNeumannStability.lean` | `advection_travelingWave_pde`, `semiDiscrete_fourier_ansatz`, `eulerAmplification`, `IsEulerStable`, `rk2MidpointTableau`, `rk2Amplification`, `IsRK2Stable`, `forwardSigma_one_eq`, `forwardSigma_two_eq`, `forwardSigma_three_eq`, `centred_euler_unstable`, `forward1_euler_stable_iff`, `forward2_euler_unstable`, `zigzag2_euler_unstable`, `centred_rk2_unstable`, `forward1_rk2_stable_iff`, `forward2_rk2_stable_iff`, `forward3_rk2_unstable` |
| Sections 5.2.4–5.2.6 (Fig. 7, Eqs. (57)–(60)) | `Papers/arxiv_2505_17969/ZigzagRK2Stability.lean` | `zigzag2RK2Poly`, `zigzag2RK2PolyPaper`, `zigzag2RK2AmpPaper`, `zigzag2RK2CriticalCFL`, `zigzag2RK2CriticalCFL_cube`, `zigzag2RK2CriticalCFL_lt_neg_half`, `normSq_zigzag2_rk2_sub_one`, `zigzag2RK2AmpPaper_erratum`, `zigzag2_rk2_paper_erratum`, `zigzag2RK2Poly_zero_lt_one_at_neg_one`, `zigzag2_rk2_stable_iff`, `zigzag2_rk2_stable_iff_cfl`, `zigzag3_rk2_stable_iff`, `zigzag4_rk2_unstable` |
| Root export | `Papers/arxiv_2505_17969.lean` | Public re-export of all eight modules |

## Formalization Notes

The notes below record typographical discrepancies identified in the compiled LaTeX source (`zigzag.tex`, version `arXiv:2505.17969v1`) during formalization, together with Lean 4 counterexamples and amended formulas.

---

### 1. Ceiling/Floor Parity Typo in Closed-Form Zigzag Weights (Section 4.1, Equation (25) `\eqref{defZNj}`)

- **Source location**: `zigzag.tex`, Section 4.1, Equation (25) (`\label{defZNj}`, lines 458–460) (`arXiv:2505.17969v1`).
- **Note**: For even indices $j = 2(\ell + 1) \ge 4$, Equation (25) (`\eqref{defZNj}`) writes
  $$Z_N^j = (-1)^{1 + j/2} \frac{j! \, N!}{(j/2)!^2 (N + j)!} \left\lfloor \frac{N}{2} \right\rfloor \left\lceil \frac{N+1}{2} \right\rceil \left\lceil \frac{N-3}{2} \right\rceil \left\lceil \frac{N+3}{2} \right\rceil \prod_{\ell=1}^{j/2-2} \left\lfloor \frac{N - 2\ell - 2}{2} \right\rfloor \left\lceil \frac{N + 2\ell + 4}{2} \right\rceil.$$
  When $N \ge 7$ is odd and $4 \le j \le N - 1$ is even, $\lceil (N - 3)/2 \rceil$ exceeds $\lfloor (N - 2)/2 \rfloor$ by $1$ and $\lceil (N + 2\ell + 4)/2 \rceil$ exceeds $\lceil (N + 2\ell + 3)/2 \rceil$ by $1$. At $(N, j) = (7, 6)$, the printed formula gives $35 / 2574$, whereas the exact Lagrange weight tabulated in Figure 3 (`\label{TabCoeffsZigzag}`, referred to as Table 3 in the paper's prose) of the same paper is $5 / 429$.
- **Counterexample and formalization**:
  - Verbatim formula: `Papers.arxiv_2505_17969.zigzagCoeffPaper`
  - Amended formula: `Papers.arxiv_2505_17969.zigzagCoeffClosedForm`
  - Counterexample theorem: `Papers.arxiv_2505_17969.zigzagCoeffPaper_seven_six_ne_zigzagCoeff` (`zigzagCoeffPaper 7 6 = 35 / 2574`, `zigzagCoeff 7 6 = 5 / 429`, `zigzagCoeff_table_verified`)
  - Repaired equivalence theorem: `Papers.arxiv_2505_17969.zigzagCoeff_eq_closedForm` (in `Papers/arxiv_2505_17969/ZigzagSchemes.lean`).

---

### 2. Factorial Exponent Typo in the $\mathrm{arcsinh}$ Series (Section 4.2, Equation (30))

- **Source location**: `zigzag.tex`, Section 4.2, Equation (30) (lines 508–509) (`arXiv:2505.17969v1`).
- **Note**: In the Taylor series expansion of $\mathrm{arcsinh}(X)$ used to evaluate the infinite-order zigzag $\sigma$-factor $\sigma_Z(k, \infty)$ (Equation (29)), Equation (30) prints $(\ell!)^2$ instead of $((\ell - 1)!)^2$ in the denominator of the $\ell$-th summand (and omits the factor $X^{2\ell - 1} / (2\ell - 1)$ on the left-hand side of the summand identity). At $\ell = 2$ and $X = 1$, the printed term evaluates to $-1 / 8$ instead of the exact coefficient $-1 / 6$.
- **Counterexample and formalization**:
  - Verbatim term: `Papers.arxiv_2505_17969.zigzagArsinhTermPaper`
  - Repaired term: `Papers.arxiv_2505_17969.zigzagArsinhTerm`
  - Counterexample theorem: `Papers.arxiv_2505_17969.zigzagArsinhTermPaper_two_ne` (`zigzagArsinhTermPaper 2 1 = -1 / 8`, `zigzagArsinhTerm 2 1 = -1 / 6`, in `Papers/arxiv_2505_17969/ZigzagSigma.lean`)
  - Repaired series convergence theorems: `Papers.arxiv_2505_17969.hasSum_zigzagArsinhTerm`, `Papers.arxiv_2505_17969.hasSum_zigzagArsinhTerm_log`, and `Papers.arxiv_2505_17969.tsum_zigzagArsinhTermC_eq_of_closedBall` (in `Papers/arxiv_2505_17969/ZigzagSeries.lean`).

---

### 3. Exponent, Leading Coefficient, and Global-Maximum Remarks in Second-Order Zigzag RK2 Stability (Section 5.2.4, Equation (58) `\eqref{condZZorder2}`)

- **Source location**: `zigzag.tex`, Section 5.2.4, Equation (58) (`\label{condZZorder2}`, lines 768–773) and the displayed polynomial $P(\lambda)$ (lines 775–789) (`arXiv:2505.17969v1`).
- **Note**:
  1. Equation (58) (`\eqref{condZZorder2}`) prints $4 \mathrm{e}^{4\mathrm{i}\pi\kappa}$ instead of $4 \mathrm{e}^{\mathrm{i}\pi\kappa}$ inside the RK2 amplification factor for the second-order forward-first zigzag scheme. At $\lambda = -1/2 \in [\lambda_c, 0]$ and $\kappa = 1/2 \in [-1, 1]$, the printed expression evaluates to $85 / 72 > 1$, violating $|G| \le 1$ inside the stability interval and disagreeing with the true RK2 amplification factor for every grid spacing $\Delta x \ne 0$.
  2. In the subsequent polynomial $P(\lambda)$, the linear-in-$\lambda$ coefficient omits the factor $72$ on $\cos(\kappa \pi)^2$, printing $\cos(\kappa \pi)^2 - 144 \cos(\kappa \pi) + 72$ instead of $72 \cos(\kappa \pi)^2 - 144 \cos(\kappa \pi) + 72 = 72(1 - \cos(\kappa \pi))^2$. Consequently, the printed polynomial evaluates at $\kappa = 0$ ($\cos(\kappa \pi) = 1$) to $324 \lambda^3 - 71 \lambda + 216$ rather than the stated value $324 \lambda^3 + 216$.
  3. The prose following $P(\lambda)$ remarks that $\kappa = 0$ is a global maximum of $P$ on $[-1, 1]$ whenever $\lambda \le \lambda_c := -\sqrt[3]{2}(\sqrt[3]{3})^2 / 3$. For $\lambda < \lambda_c$ (for instance $\lambda = -1$), $\kappa = 0$ is a local rather than global maximum of $P_{\mathrm{corr}}(\cdot, \lambda)$ on $[-1, 1]$, since $P_{\mathrm{corr}}(0, -1) = -108 < 56 = P_{\mathrm{corr}}(1, -1)$. Because $P_{\mathrm{corr}}(0, \lambda) = 324 \lambda^3 + 216 < 0$ already violates $\lambda P_{\mathrm{corr}}(0, \lambda) \le 0$ for every $\lambda < \lambda_c$, the stated stability interval $\lambda \in [\lambda_c, 0]$ remains exact.
  With $4 \mathrm{e}^{\mathrm{i}\pi\kappa}$ and the corrected $72 \cos(\kappa \pi)^2$ term, the exact squared-modulus expansion satisfies
  $$|G(\lambda, \kappa)|^2 - 1 = \frac{\lambda}{324} (1 - \cos(\pi \kappa))^2 P_{\mathrm{corr}}(\kappa, \lambda),$$
  which evaluates at $\kappa = 0$ to $324 \lambda^3 + 216$ and yields the exact stability interval $\lambda \in [\lambda_c, 0]$.
- **Counterexample and formalization**:
  - Verbatim printed amplification expression & polynomial: `Papers.arxiv_2505_17969.zigzag2RK2AmpPaper`, `Papers.arxiv_2505_17969.zigzag2RK2PolyPaper`
  - Repaired polynomial: `Papers.arxiv_2505_17969.zigzag2RK2Poly`
  - Exact identity, counterexamples & stability theorems: `Papers.arxiv_2505_17969.normSq_zigzag2_rk2_sub_one`, `Papers.arxiv_2505_17969.zigzag2RK2AmpPaper_erratum`, `Papers.arxiv_2505_17969.zigzag2_rk2_paper_erratum`, `Papers.arxiv_2505_17969.zigzag2RK2Poly_zero_lt_one_at_neg_one`, `Papers.arxiv_2505_17969.zigzag2_rk2_stable_iff`, and `Papers.arxiv_2505_17969.zigzag2_rk2_stable_iff_cfl` (in `Papers/arxiv_2505_17969/ZigzagRK2Stability.lean`).

## Source & Attribution

- **Title**: *A new class of finite difference methods: The zigzag schemes*
- **Author(s)**: Lorenzo Poggioni, Didier Clamond, Yves D'Angelo
- **Copyright**: Copyright © 2025 Lorenzo Poggioni, Didier Clamond, Yves D'Angelo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.17969 (`arXiv:2505.17969v1`, submitted 2025-05-23, updated 2025-05-26); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2505_17969.lean` and `Papers/arxiv_2505_17969/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from `arXiv:2505.17969v1`. No endorsement by or affiliation with the original authors, copyright holders, or arXiv is implied.
