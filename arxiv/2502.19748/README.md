# Age-Structured Predator-Prey Model with Role Reversal (`arXiv:2502.19748v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Luis Suarez, Maria K. Cameron, William F. Fagan, and Doron Levy, *A predator-prey model with age-structured role reversal* (`arXiv:2502.19748v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero unproved gaps.

## Formalization Notes

This section records mathematical statement discrepancies between the compiled LaTeX source (`main.tex`, `arXiv:2502.19748v2`) and the formalized results in `Papers/arxiv_2502_19748/`. Every entry below includes a compiling counterexample under the paper's standing assumptions and a proved repair.

### 1. KMRE Renewal-Cohort Characteristic Argument Order (Section 2.2, `main.tex:270–276`, `arXiv:2502.19748v2`)

- **Compiled statement**: The second branch of the method-of-characteristics formula at `main.tex:273` writes
  `u(t_0, t_0 + \tau) = (\int_0^\infty B(\tau') u(t_0, \tau') \, d\tau') \exp(-\int_0^\tau \mu(\tau') \, d\tau')` for `t \equiv t_0 + \tau \ge \tau`,
  placing the birth time `t_0` in the time slot and `t_0 + \tau` in the age slot instead of evaluating `u` at time `t_0 + \tau` and age `\tau`.
- **Note**: For the smooth KMRE solution `u(t, \tau) = e^{t - 2\tau}` with `\mu \equiv 1`, `B \equiv 2`, and bounded integrable `u_0(\tau) = e^{-2\tau}` (which satisfies Eqs. (2.2) and (2.3) since `\int_0^\infty 2 e^{-\tau}\,d\tau = 2 \in (1, \infty)`), at `t_0 = 0` and `\tau = 1` the left-hand side evaluates to `u(0, 1) = e^{-2}` whereas the right-hand side evaluates to `e^{-1}` (`kmre_renewal_compiled_counterexample` in `Papers/arxiv_2502_19748/Defs.lean`).
- **Formalization & repair**: `Defs.lean` proves `kmre_initial_characteristic_formula` for the first branch `u(t, t + \tau_0)`, `kmre_renewal_characteristic_survival` for the repaired renewal characteristic `u(t_0 + \tau, \tau) = (\int_0^\infty B(\tau') u(t_0, \tau')\,d\tau') \exp(-\int_0^\tau \mu(\tau')\,d\tau')`, and `kmre_renewal_compiled_counterexample` witnessing that the repaired identity holds identically while the compiled argument order fails at `(t_0, \tau) = (0, 1)`.

### 2. Theorem 1 Predator Positivity and `O(h)` Convergence Rate (Section 3.3, Theorem 1, `main.tex:413–418`, `arXiv:2502.19748v2`)

- **Compiled statement**: Theorem 1 (Section 3.3, `main.tex:413–418`) assumes `x_0 > 0`, that `u_0` is nonnegative, piecewise smooth, and compactly supported on `[0, \tau_{0,\max}]`, and that `\tilde{B}` and `\mu_B` are continuous, positive, and bounded on finite intervals; it concludes that the solution exists, is unique, and "is positive" on `[0, T^*]`, and that the numerical solution converges to the exact solution as `h \to 0` with `O(h)` error in the `\mathcal{X}`-norm defined in Eq. (3.13).
- **Note**:
  1. Mere nonnegativity `0 \le u_0(\tau)` permits `u_0 \equiv 0`, for which the unique solution satisfies `u(t, \tau) = 0` for all `t \in [0, T^*]` and `\tau \ge 0` (witnessed by `thm1_counterexample_zero_u0` in `Papers/arxiv_2502_19748/PositivityMain.lean`).
  2. Even when `u_0 > 0` on `[0, \tau_{0,\max})`, compact age support implies `u(t, \tau) = 0` for `\tau > \tau_{0,\max} + t` (and for `\tau \ge \tau_{0,\max} + t` whenever `u_0(\tau) = 0` on `[\tau_{0,\max}, \infty)`), so strict positivity of `u(t, \tau)` can hold only on the open-topped trapezoid `\{(t, \tau) : t \in [0, T^*], 0 \le \tau < \tau_{0,\max} + t\}` (witnessed by `thm1_counterexample_outside_trapezoid` in `Papers/arxiv_2502_19748/PositivityMain.lean` using `u_0(\tau) = (1 - \tau)^2` on `[0, 1)` and `0` on `[1, \infty)`).
  3. While numerical convergence as `h \to 0` holds under continuity alone on `[0, \infty)` (`ContinuousOn B_tilde (Ici 0)`, `ContinuousOn μ_B (Ici 0)`), the `O(h)` error rate fails in general without piecewise smoothness of `\tilde{B}` and `\mu_B` (invoked implicitly in Appendix A.5, `main.tex:1165, 1189`): taking the continuous positive bounded lacunary rate `lacunaryMuB` (`1 \le \mu_B \le 5`) and `\tilde{B} \equiv 1`, every compiled assumption of Theorem 1 (Section 3.3) holds while no uniform `O(h)` error bound holds in either the `\mathcal{X}`-norm of Eq. (3.13) on the full horizon or on any dyadic sub-horizon (witnessed by `thm1_counterexample_non_oh_continuous_muB` in `Papers/arxiv_2502_19748/OrderCounterexample.lean`).
- **Formalization & repair**: `thm1` (`Papers/arxiv_2502_19748/PositivityMain.lean`) formalizes existence, uniqueness, strict prey positivity `0 < x t`, global predator nonnegativity `0 \le u t \tau`, compact age support, guaranteed rational commensurable horizons `T_star`, and both global `h \to 0` convergence and dyadic convergence in `PreyPredatorSpace` (`ContinuousConvergence.lean`) under the exact compiled hypotheses (with continuity `ContinuousOn ... (Ici 0)` on `[0, \infty)`). Adding `0 < \tau_{0,\max}` and `\forall \tau \in [0, \tau_{0,\max}), 0 < u_0(\tau)`, `lemma_u_pos_trapezoid` and `thm1_strict_pos_trapezoid` prove strict positivity `0 < u t \tau` on `0 \le \tau < \mathrm{maxAge}\,\tau_{0,\max}\,t`, vanishing outside the trapezoid, and continuous convergence. Adding `IsPiecewiseSmoothOn B_tilde` and `IsPiecewiseSmoothOn μ_B`, `thm1_oh_convergence_repair` and `thm1_strict_pos_trapezoid_oh_repair` (`PositivityMain.lean`) recover the uniform `O(h)` error bound and dyadic `O(h)` Cauchy discrepancy.

### 3. DDE Reduction Maturation Flux and Survival Integrals (Section 5, `main.tex:543–565`, `arXiv:2502.19748v2`)

- **Compiled statements**:
  1. Eq. (5.3) (`main.tex:545`) writes `M_B := \int_0^{\tau} \mu_B(\tau)\, d\tau` with upper integration limit `\tau` instead of `\tau^*`.
  2. For `t < \tau^*`, Eq. (5.4e) (`main.tex:563–564`) writes
     `u(t,\tau^*) = u_0(\tau^* - t)\exp(-\frac{g\tau^*}{2}[x(\tau^* - t) + x(t)] - M_B - \frac{\mu_M\tau^*}{2}(e^{-\rho x(\tau^* - t)} + e^{-\rho x(t)}))`,
     using step width `\tau^*`, endpoint `x(\tau^* - t)`, and full mortality `M_B` instead of integrating from `0` to `t` along `s \mapsto (s, \tau^* - t + s)` with endpoints `x(0)` and `x(t)`, step width `t`, and base mortality `\int_{\tau^* - t}^{\tau^*} \mu_B(\tau)\,d\tau`.
- **Note**: At `t = 0 < \tau^*`, every characteristic solution satisfies `u(0, \tau^*) = u_0(\tau^*)`, whereas `compiledDdeMaturationFlux` evaluates to `u_0(\tau^*) \exp(-\dots) < u_0(\tau^*)` whenever `\tau^* > 0`, `\mu_M > 0`, `g \ge 0`, `M_B \ge 0`, `x(0) \ge 0`, `x(\tau^*) \ge 0`, and `u_0(\tau^*) > 0` (`compiledDdeMaturationFlux_zero_lt_init` in `Papers/arxiv_2502_19748/ModelReductions.lean`, together with the non-degenerate positive-prey/positive-birth `IsCharacteristicSolution` witness `exists_characteristicSolution_compiledDdeMaturationFlux_ne` in `Papers/arxiv_2502_19748/PositivityMain.lean`).
- **Formalization & repair**: `ModelReductions.lean` proves `hasDerivAt_log_sharpCohort` (matching Eq. (5.1) with juvenile predation coefficient `-g`), defines `juvenileBaseMortality` over `[0, \tau^*]`, preserves the compiled `v2` expression as `compiledDdeMaturationFlux` (showing exact agreement with `repairedDdeMaturationFlux` for `t \ge \tau^*` via `compiledDdeMaturationFlux_eq_repaired_of_ge` while exhibiting the `t = 0` discrepancy for `t < \tau^*`), and formalizes the initial-consistent formula `repairedDdeMaturationFlux` satisfying `repairedDdeMaturationFlux_zero_eq_init` (`repairedDdeMaturationFlux ... 0 = u 0 \tau^*`).

### 4. Section 3.2 Discrete Subpopulation Index Lag (Section 3.2, Eqs. (3.6)–(3.7), `main.tex:385–386`, `arXiv:2502.19748v2`)

- **Compiled statements**: Eqs. (3.6) and (3.7) (`main.tex:385–386`) write `Y_1[n + 1]` and `Y_2[n + 1]` on the left-hand side using `U[n, \cdot]` on the right-hand side, while Eqs. (3.10)–(3.11) (`main.tex:392–393`) define `Y_1[0]` and `Y_2[0]` from `u_0(h\cdot) = U[0, \cdot]`.
- **Note**: Under the literal recurrence (`compiledLiteralEulerTrajectory` in `Papers/arxiv_2502_19748/Discretization.lean`), `Y_1[1] = Y_1[0]` and `Y_2[1] = Y_2[0]`, lagging `X[n + 1]` one step behind `U[n, \cdot]` for `n \ge 1` (contradicting the synchronous `Y_1[n], Y_2[n]` usage in Appendix A.5, `main.tex:1204`). For concrete positive Theorem 1 parameters with `h = 1, N_1 = 1, N_2 = 3, T = 2` (so `n = 2` remains strictly within `[0, T]` and `maxAge τ_0max T = N_2 * h`), `compiled_discreteY_lag_counterexample` (`Discretization.lean`) witnesses both the `n = 1` lag (`Y_1^{\mathrm{lit}}[1] = 1 < discreteY1 ... (U 1)`) and `compiledLiteralEulerPrey ... 2 = 21 / 2 < eulerPrey ... 2`.
- **Formalization & repair**: `eulerPreyStep` and `eulerTrajectory` (`Discretization.lean`) evaluate `discreteY1 h N_1 (U n)` and `discreteY2 h N_1 N_2 (U n)` synchronously at step `n`, matching Eq. (3.3) and Appendix A.5 (`eulerTrajectory_continuous_convergence`, `eulerTrajectory_convergence_rate`).

### 5. Appendix A.3 Starvation-Rate Lipschitz Bound on `\Omega_R` (Appendix A.3, `main.tex:976, 987`, `arXiv:2502.19748v2`)

- **Compiled statement**: In the proof of Lemma A.3 (`main.tex:976, 987`), `\mu_M e^{-\rho x}` on `\Omega_R = \{(x, u) \in \mathcal{X} : \|(x, u)\|_{\mathcal{X}} \le R\}` is bounded by `\mu_M \max\{1, e^{-\rho R}\}`.
- **Note & formalization**: Because `\Omega_R` permits `x \in [-R, R]`, `e^{-\rho x}` attains `e^{|\rho| R}` (at `x = -R` when `\rho > 0`, and at `x = R` when `\rho < 0`), strictly exceeding `\max\{1, e^{-\rho R}\} = 1` whenever `\rho > 0` and `R > 0` (the paper's standing assumption `\rho > 0`, `main.tex:298`). `rhsLipschitzConst` (`Papers/arxiv_2502_19748/BanachLipschitz.lean`) uses the sharp bound `|\mu_M| \exp(|\rho| R)` (and `|r|, |a|, |s|, |b|, |g|, |\mu_M|, |\rho|`) valid across all `(x, u), (y, v) \in \Omega_R`.

### 6. Saturated Prey Upper Bound Initial Hypothesis (Section 7.1, `main.tex:696`, `arXiv:2502.19748v2`)

- **Compiled statement**: Section 7.1 (`main.tex:696`) concludes from `x' \le x(r + s\hat{y}_1) - a x^2` that `x(t) \le a^{-1}(r + s\hat{y}_1)` without explicitly writing the initial-condition hypothesis `x(0) \le a^{-1}(r + s\hat{y}_1)`.
- **Note & formalization**: Under the paper's initial value `x(0) = 0.5` and Table 2 parameter ranges (`r \ge 0.1`, `a \le 0.05`, `s \ge 0`, `\hat{y}_1 = 10`), `x(0) \le a^{-1}(r + s\hat{y}_1)` holds automatically, whereas for arbitrary `x(0)` the invariant upper bound is `\max(x(0), a^{-1}(r + s\hat{y}_1))`. `ModelReductions.lean` formalizes both `saturatedPrey_upper_bound_max` (unconditional `\max(x 0, M_p / a)` bound) and `saturatedPrey_upper_bound` (recovering `M_p / a` when `x 0 \le M_p / a`).

## Source & Attribution

- **Title**: *A predator-prey model with age-structured role reversal*
- **Author(s)**: Luis Suarez, Maria K. Cameron, William F. Fagan, Doron Levy
- **Copyright**: Copyright © 2026 Luis Suarez, Maria K. Cameron, William F. Fagan, Doron Levy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.19748 (`arXiv:2502.19748v2`); arXiv q-bio.PE (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Results

This formalization covers all mathematical definitions, analytical constructions, model reductions, and convergence/uniqueness/existence/positivity theorems in Sections 2–7 and Appendices A–B of `arXiv:2502.19748v2`:

- **Section 2 (Model Formulation & Li–Liu–Wei Comparison)**: `llwField`, equilibria `E_0` and `E_1`, Fréchet Jacobian at `E_0` with prey-axis eigenvector and factored characteristic polynomial; KMRE characteristic derivative, initial-cohort formula (`kmre_initial_characteristic_formula`), renewal-cohort survival (`kmre_renewal_characteristic_survival`) and argument-order counterexample (`kmre_renewal_compiled_counterexample`); smooth logistic indicators `\varphi_{\nu,\{\tau\ge\tau^*\}}`, `\varphi_{\nu,\{\tau<\tau^*\}}`, birth and mortality kernels, and the characteristic initial-value problem `IsCharacteristicSolution` together with the age-parametrized renewal-characteristic equivalence (`hasDerivWithinAt_renewalCohort_age_iff`).
- **Section 3 & Appendices A.1–A.8 (Well-Posedness, Discretization & Positivity)**:
  - Compact age support `u(t,\tau) = 0` for `\tau > \tau_{0,\max} + t` and Banach product structure on `\mathcal{X}(\tau_{\max}) = \mathbb{R} \times_{\ell^1} L^1([0, \tau_{\max}])`, with local Lipschitz continuity and linear growth of the evolution operator.
  - Forward-Euler + composite-trapezoidal numerical scheme (Eqs. (3.3)–(3.11)), lag counterexample (`compiled_discreteY_lag_counterexample`), piecewise-linear age embedding, and mesh-independent ball-retention time `lemma_mintime`.
  - Piecewise-Lipschitz quadrature error bounds, time-Lipschitz and spatial piecewise-Lipschitz regularity of characteristic solutions, global `O(h)` convergence in `\mathcal{X}`, uniform `O(h)` dyadic mesh discrepancy (Eq. (3.15) and Appendix A.5), and Cauchy convergence (`tendsto_dyadic_eulerTrajectory`).
  - Continuous-rate numerical convergence (`eulerTrajectory_continuous_convergence`, `tendsto_dyadic_eulerTrajectory_of_continuous` under `ContinuousOn B_tilde` and `ContinuousOn μ_B` via Weierstrass approximation and additive Volterra Grönwall) and counterexample to uniform `O(h)` order (`thm1_counterexample_non_oh_continuous_muB`).
  - Cylinder exit-time geometry (`cylinderExitTime`), characteristic predator reconstruction (`reconstructPredator`), and local existence (`lemma_existence`).
  - `\mathcal{Y}`-space functional, Volterra Grönwall estimate, and unconditional uniqueness (`lemma_unique`, `characteristicSolution_unique`).
  - Prey strict positivity (`lemma_x_pos`), predator nonnegativity (`lemma_u_nonneg`), Theorem 1 (`thm1`, with guaranteed rational commensurable horizons and continuous `PreyPredatorSpace` convergence), strict positivity on the open-topped trapezoid `0 \le \tau < \tau_{0,\max} + t` (`lemma_u_pos_trapezoid`, `thm1_strict_pos_trapezoid`), piecewise-smooth `O(h)` repairs (`thm1_oh_convergence_repair`, `thm1_strict_pos_trapezoid_oh_repair`), `C^1` regularity along characteristics and discontinuity propagation along `t = \tau` and `t = \tau - \tau_j`, and an explicit joint intended-domain witness for the Table 2 parameters (`table2_intendedDomain_witness`).
- **Sections 4–7 & Appendix B (ODE/DDE Reductions, Saturated Rates & Range-Adjusted LDA)**:
  - Age-integrated juvenile and adult balance laws, age-averaged closure (`reducedOdeField_ageAvg_eq`), and reduction to `llwField`.
  - Characteristic log-derivative, trapezoidal cohort survival, compiled DDE maturation flux (`compiledDdeMaturationFlux`), constant-equilibrium `\tau^*`-dependence (`compiledDdeMaturationFlux_const_eq`), positive-prey/positive-birth discrepancy witness (`exists_characteristicSolution_compiledDdeMaturationFlux_ne`), and initial-consistent repair (`repairedDdeMaturationFlux`, `## Formalization Notes`).
  - Concrete numerical rates (`cutoffBaseBirth`, `expBaseDeath`, `twoStageInitAge`), saturated responses (`saturatedPreyRhs`, `saturatedBirthRate`) with ODE dominance and upper-bound inequalities (`saturatedPreyRhs_le`, `saturatedPrey_upper_bound_max`, `saturatedPrey_upper_bound`, `saturatedBirthRate_le`, `deathRate_expBaseDeath_ge`), `[0, 1]`-normalized LHS range decomposition (`lhs_range_decomposition`), four-regime discriminant rank bound (`rank_betweenClassScatter_four_categories`), and range-adjusted scatter, Fisher–Rayleigh quotient, and generalized eigenvector correspondence.

Numerical simulation outputs, Matlab solver figures, and empirical LHS/LDA parameter-sweep plots in Sections 6–7 are not mathematical theorems and are outside the formal scope.

## Module Map

- `Papers/arxiv_2502_19748/Defs.lean` — Core definitions, Li–Liu–Wei ODE analysis, KMRE characteristic calculus and renewal-argument counterexample, smooth indicators, `IsPiecewiseSmoothOn`, and `IsCharacteristicSolution` (including age-parametrized renewal equivalence).
- `Papers/arxiv_2502_19748/BanachLipschitz.lean` — Maximal age support (`Appendix A.1`), `PreyPredatorSpace` Banach structure (`Appendix A.2`), and local Lipschitz/growth estimates (`Appendices A.3–A.4`).
- `Papers/arxiv_2502_19748/ModelReductions.lean` — Stage-structured ODE reduction (`Section 4`), DDE reduction, equilibrium `\tau^*`-dependence, and repair (`Section 5`), concrete and saturated rate analysis with dominance bounds (`Sections 6.1, 7.1`), and LHS + range-adjusted LDA correspondence (`Section 7.2, Appendix B`).
- `Papers/arxiv_2502_19748/CharacteristicUniqueness.lean` — `\mathcal{Y}`-space functional, renewal IBP and Volterra Grönwall estimates, and unconditional uniqueness (`Appendix A.6`).
- `Papers/arxiv_2502_19748/CharacteristicExistence.lean` — Characteristic predator reconstruction, cylinder exit-time geometry, and local existence (`Appendix A.5`).
- `Papers/arxiv_2502_19748/Discretization.lean` — Composite trapezoidal quadrature bridge, Forward-Euler scheme (`Section 3.2`) with lag counterexample (`compiled_discreteY_lag_counterexample`), piecewise-linear age interpolant, and uniform ball-retention time (`Appendix A.4`).
- `Papers/arxiv_2502_19748/PiecewiseQuadrature.lean` — Discrete Grönwall, piecewise-smooth trapezoidal quadrature and `L^1` interpolation/shift bounds, and `exactStateLp`.
- `Papers/arxiv_2502_19748/SolutionRegularity.lean` — Time-Lipschitz and spatial piecewise-Lipschitz bounds for characteristic solutions (`Appendix A.5`).
- `Papers/arxiv_2502_19748/EulerConvergence.lean` — Global `O(h)` Forward-Euler error estimate, dyadic mesh `O(h)` bound, and Cauchy convergence (`Appendix A.5`).
- `Papers/arxiv_2502_19748/ContinuousConvergence.lean` — Global `h \to 0` and dyadic convergence in `PreyPredatorSpace` under continuity alone of `\tilde{B}` and `\mu_B`.
- `Papers/arxiv_2502_19748/OrderCounterexample.lean` — Lacunary continuous mortality counterexample refuting the unqualified `O(h)` rate in Theorem 1 without piecewise smoothness.
- `Papers/arxiv_2502_19748/PositivityMain.lean` — Prey and predator positivity (`Appendices A.7–A.8`), Theorem 1 with continuous convergence (`Section 3.3`), trapezoidal positivity and `O(h)` repairs, non-degenerate Section 5 DDE witness, counterexamples, characteristic `C^1` and jump propagation, and the Table 2 joint witness.

## Upstream Prerequisites

Reusable prerequisites imported from `PaperLib`:

- `PaperLib.NumericalAnalysis.Approximation.Trapezoidal` — Composite trapezoidal rule and affine exactness.
- `PaperLib.Statistics.Classification.LinearDiscriminant` — Multi-class LDA scatter matrices, ANOVA identity, rank bound, and Fisher–Rayleigh variational characterization.
