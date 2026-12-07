# Formalizing Neuromorphic Control Systems: A General Proposal and A Rhythmic Case Study

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Taisia Medvedeva, Alessio Franci, and Fernando Castaños**, *Formalizing Neuromorphic Control Systems: A General Proposal and A Rhythmic Case Study* (`arXiv:2506.10203v1`).

## Formalization Notes

The notes below record two Section 3 hypothesis clarifications/strengthenings and three Section 4 mathematical statement discrepancies encountered while formalizing Taisia Medvedeva, Alessio Franci, and Fernando Castaños, *Formalizing Neuromorphic Control Systems: A General Proposal and A Rhythmic Case Study* (`arXiv:2506.10203v1`, https://arxiv.org/abs/2506.10203).

---

### 1. Proposition 1 (Section 3.1, lines 288–326 of `main.tex` in `arXiv:2506.10203v1`)

#### Source Statement
Assumption 1 assumes that for a sinusoidal output $y(t) = A\sin(\omega t)$ ($A, \omega > 0$), the actuation event set $\mathcal{A} = \{\tau \in \mathbb{R} \mid g_{\mathrm{a}}(y(\tau), \dot{y}(\tau)) = 0\}$ is at most countable and satisfies the odd-symmetry conditions for $g_{\mathrm{a}}$ and $\hat{\alpha}_{\mathrm{a}}$. Proposition 1 states that the resulting burst control map $y \mapsto u$ with constant burst width $\beta$ has a well-defined describing function $N_\beta(A, \omega) = (b_1 + j a_1)/A$ with zero average $a_0 = 0$.

#### Formalization Adjustment
Countability alone allows Zeno accumulation points of $\mathcal{A}$ within a period $[0, 2\pi/\omega)$, where infinitely many overlapping pulses $\Pi_{\beta, \tau}(t)$ can cause the series defining $u(t)$ to diverge or fail to be Lebesgue integrable. To rule out Zeno accumulation and obtain genuine finite-support summability and interval integrability of $u(t)$, $u(t)\cos(\omega t)$, and $u(t)\sin(\omega t)$, the formalization adds the explicit finite-events-per-period hypothesis
$$(\mathcal{A} \cap [0, 2\pi/\omega))\text{ is finite}$$
(`(actuationEvents g_a (sinusoid A ω) (sinusoidDeriv A ω) ∩ Set.Ico 0 (2 * Real.pi / ω)).Finite`) in `Papers.arxiv_2506_10203.fourierA0_eq_zero` and `Papers.arxiv_2506_10203.describingFunction_wellDefined` (in [`Papers/arxiv_2506_10203/RhythmicDesign.lean`](Papers/arxiv_2506_10203/RhythmicDesign.lean)). In the Section 4.1 pendulum case study, this hypothesis is discharged directly by `Papers.arxiv_2506_10203.actuationEvents_pendulum_inter_period_finite` since $\mathcal{A} \cap [0, 2\pi/\omega) = \{0, \pi/\omega\}$.

---

### 2. Corollary 1 (Section 3.2, lines 422–428 of `main.tex` in `arXiv:2506.10203v1`)

#### Source Statement
Corollary 1 assumes that, in addition to the hypotheses of Proposition 2, the amplitude map $\hat{A}$ is monotonically increasing and satisfies $\hat{A}(\beta^\star) = A^\star$ for some $\beta^\star \ge 0$, and concludes that $\mathrm{Sgn}(A^\star - \hat{A}(\beta(\rho_\tau)))$ in the burst-width recursion simplifies to $\mathrm{Sgn}(\beta^\star - \beta(\rho_\tau))$.

#### Formalization Adjustment
Non-strict monotonicity (`Monotone`) allows flat plateaus where $\hat{A}(\beta) = \hat{A}(\beta^\star) = A^\star$ for some $\beta \ne \beta^\star$. At any such point, $\mathrm{Sgn}(A^\star - \hat{A}(\beta)) = \mathrm{Sgn}(0) = [-1, 1]$, whereas $\mathrm{Sgn}(\beta^\star - \beta)$ is a singleton ($\{+1\}$ or $\{-1\}$), so the inclusion $\mathrm{Sgn}(A^\star - \hat{A}(\beta)) \subseteq \mathrm{Sgn}(\beta^\star - \beta)$ fails. In [`Papers/arxiv_2506_10203/RhythmicDesign.lean`](Papers/arxiv_2506_10203/RhythmicDesign.lean), the formalization strengthens monotonicity to strict monotonicity—either locally on a domain $D$ containing $\beta^\star$ and the sampled burst widths (`StrictMonoOn A_hat D` in `Papers.arxiv_2506_10203.setSignum_sub_comp_of_strictMonoOn` and `Papers.arxiv_2506_10203.beta_recursion_of_strictMonoOn`) or globally (`StrictMono A_hat` in `Papers.arxiv_2506_10203.setSignum_sub_comp_of_strictMono` and `Papers.arxiv_2506_10203.beta_recursion_of_strictMono`)—under which $\mathrm{Sgn}(A^\star - \hat{A}(\beta)) = \mathrm{Sgn}(\beta^\star - \beta)$ holds identically. A concrete witness with locally strictly increasing $\hat{A}(\beta) = \beta^2$ on $D = [0, \infty)$ is provided by `Papers.arxiv_2506_10203.beta_recursion_of_strictMonoOn_witness`.

---

### 3. Proposition 3 (Section 4.1, lines 439 and 459–478 of `main.tex` in `arXiv:2506.10203v1`)

#### Source Statement
Section 4 (`main.tex:439`) introduces the controlled pendulum parameters with damping ratio $\xi \in [0, 1]$, undamped natural frequency $\omega_{\mathrm{n}} > 0$, and input gain $\lambda > 0$, and Proposition 3 (`main.tex:459–461`) states that for every $\beta > 0$, there exists a unique amplitude $A$ and frequency $\omega$ satisfying the harmonic balance equation $N_\beta(A, \omega) P(j\omega) - 1 = 0$.

#### Discrepancy Analysis
The proof of Proposition 3 relies on $-\angle P(j\omega)$ being strictly increasing and continuous on $(0, \infty)$ with values in $(0, \pi)$, which holds for every strictly positive damping ratio $\xi > 0$. At the undamped boundary $\xi = 0 \in [0, 1]$, however, the linearized frequency response
$$P(j\omega) = \frac{\lambda}{\omega_{\mathrm{n}}^2 - \omega^2}$$
is purely real and nonzero for all $\omega \ne \omega_{\mathrm{n}}$ (and has a pole at $s = j\omega_{\mathrm{n}}$ when $\omega = \omega_{\mathrm{n}}$), whereas for all $A > 0$ and $\omega \in (0, \pi/\beta)$ the controller describing function has strictly positive imaginary part
$$\mathrm{Im}\, N_\beta(A, \omega) = \frac{2}{A\pi}\sin(\omega\beta) > 0.$$
Consequently, for $\omega \ne \omega_{\mathrm{n}}$, $\mathrm{Im}\big(N_\beta(A, \omega) P(j\omega)\big) \ne 0$, and at the undamped resonance pole $\omega = \omega_{\mathrm{n}}$, $P(j\omega_{\mathrm{n}})$ is singular (in Lean's totalized division `div_zero`, $P(j\omega_{\mathrm{n}}) = 0$ yields $N_\beta(A, \omega_{\mathrm{n}}) \cdot 0 - 1 = -1 \ne 0$). Thus the harmonic balance equation $N_\beta(A, \omega) P(j\omega) = 1$ admits no solution $(A, \omega) \in (0, \infty) \times (0, \pi/\beta)$ at $\xi = 0$.

#### Lean Counterexample and Amended Statements
In [`Papers/arxiv_2506_10203/PendulumFast.lean`](Papers/arxiv_2506_10203/PendulumFast.lean):
- **Undamped boundary counterexample ($\xi = 0$)**: `Papers.arxiv_2506_10203.pendulum_harmonicBalance_no_sol_of_damping_zero` proves that for any $\omega_{\mathrm{n}} > 0$, $\lambda > 0$, $\beta > 0$, $A > 0$, and $\omega \in (0, \pi/\beta)$, no harmonic balance solution exists at $\xi = 0$; `Papers.arxiv_2506_10203.pendulum_damping_zero_counterexample` instantiates this on the benchmark pendulum parameters $\omega_{\mathrm{n}} = 8$, $\lambda = 15$, $\beta = 0.1$ with $\xi = 0 \in [0, 1]$.
- **Amended existence and uniqueness ($\xi > 0$)**: `Papers.arxiv_2506_10203.pendulum_harmonicBalance_existsUnique` and `Papers.arxiv_2506_10203.pendulum_harmonicBalance_complex_existsUnique` prove existence and uniqueness of $(A, \omega) = (\hat{A}(\beta), \hat{\omega}(\beta)) \in (0, \infty) \times (0, \pi/\beta)$ for all $\xi > 0$, $\omega_{\mathrm{n}} > 0$, $\lambda > 0$, and $\beta > 0$, witnessed on the benchmark parameters by `Papers.arxiv_2506_10203.pendulum_benchmark_hatA_hatOmega`.

---

### 4. Proposition 5 (Section 4.2, lines 585–603 of `main.tex` in `arXiv:2506.10203v1`)

#### Source Statement
Proposition 5 states that for $g_0 \ge g_2 > 0$ and $g_1 \in (0, 1)$, the fixed point
$$\tilde{\beta}_{\mathrm{fix}} = -\frac{g_0 - g_2}{1 - g_1}$$
of the difference inclusion
$$\tilde{\beta}_{k+1} \in -g_0 + g_1 \tilde{\beta}_k - g_2 \mathrm{Sgn}(\tilde{\beta}_k)$$
is globally asymptotically stable.

#### Discrepancy Analysis
When the strict inequality $g_0 > g_2 > 0$ holds, $\tilde{\beta}_{\mathrm{fix}} < 0$ lies strictly inside the open negative half-line $\mathbb{R}_- = (-\infty, 0)$, where $\mathrm{Sgn}(\tilde{\beta}_k) = \{-1\}$ is single-valued and the dynamics reduce to the affine contraction $\tilde{\beta}_{k+1} - \tilde{\beta}_{\mathrm{fix}} = g_1 (\tilde{\beta}_k - \tilde{\beta}_{\mathrm{fix}})$. Moreover, every trajectory starting at $\tilde{\beta}_0 \ge 0$ decreases at each step by at least $g_0 - g_2 > 0$ and therefore enters $\mathbb{R}_-$ in finitely many steps, yielding both Lyapunov stability and global attractivity.

At the boundary case $g_0 = g_2 > 0$ (which is the bifurcation threshold $\gamma = \gamma^\star$ discussed in Section 4.2, lines 640–645), the fixed point is $\tilde{\beta}_{\mathrm{fix}} = 0$, which lies on the discontinuity of $\mathrm{Sgn}$. Every trajectory still converges to $0$ (global attractivity holds), because positive states drop by at least $2g_0$ per step into $(-\infty, 0]$, non-positive states remain non-positive, and any strictly negative state decays geometrically as $g_1^m \tilde{\beta}_N \to 0$. However, Lyapunov stability and invariance of $\{0\}$ fail:
1. **Failure of Lyapunov stability from the right**: For any $\delta > 0$ and any initial condition $\tilde{\beta}_0 \in (0, \delta)$, $\mathrm{Sgn}(\tilde{\beta}_0) = \{+1\}$, so the first iterate jumps to $\tilde{\beta}_1 = g_1 \tilde{\beta}_0 - (g_0 + g_2) = g_1 \tilde{\beta}_0 - 2 g_0$. Taking $\tilde{\beta}_0 \to 0^+$ gives $|\tilde{\beta}_1 - \tilde{\beta}_{\mathrm{fix}}| \to 2 g_0 > 0$.
2. **Multivalued branching at the origin**: At $\tilde{\beta}_0 = 0 = \tilde{\beta}_{\mathrm{fix}}$, $\mathrm{Sgn}(0) = [-1, 1]$, so $-g_0 + g_1 \cdot 0 - g_2 \mathrm{Sgn}(0) = [-2g_0, 0]$ contains non-equilibrium states such as $\tilde{\beta}_1 = -2g_0 \ne 0$.

#### Lean Counterexample and Amended Statements
In [`Papers/arxiv_2506_10203/SlowDynamics.lean`](Papers/arxiv_2506_10203/SlowDynamics.lean):
- **Counterexample at $g_0 = g_2$**: `Papers.arxiv_2506_10203.prop5_boundary_not_lyapunovStable` instantiates the physical parameters $c = \ln 2 > 0$, $\omega^\star = \pi > 0$, $\beta^\star = 2 > 0$, and $\gamma = \sqrt{2} > 0$ (for which $g_0 = g_2 = 1$, $g_1 = 1/2 \in (0, 1)$, and $\tilde{\beta}_{\mathrm{fix}} = 0$) and proves that for $\varepsilon = 1$ and every $\delta > 0$, there exists an error trajectory with $|\tilde{\beta}_0 - \tilde{\beta}_{\mathrm{fix}}| < \delta$ and $|\tilde{\beta}_1 - \tilde{\beta}_{\mathrm{fix}}| \ge 1$, as well as a trajectory starting at $\tilde{\beta}_0 = 0$ with $\tilde{\beta}_1 = -2$.
- **Amended global asymptotic stability theorem ($g_0 > g_2 > 0$)**: `Papers.arxiv_2506_10203.errorFixedPoint_globallyAsymptoticallyStable_of_lt` proves finite-time entry into $\mathbb{R}_-$, global convergence $\lim_{k \to \infty} \tilde{\beta}_k = \tilde{\beta}_{\mathrm{fix}}$, and Lyapunov stability for all $g_0 > g_2 > 0$ and $g_1 \in (0, 1)$, witnessed on physical parameters by `Papers.arxiv_2506_10203.errorFixedPoint_gas_physical_witness`.
- **Global attractivity at the boundary ($g_0 = g_2 > 0$)**: `Papers.arxiv_2506_10203.isErrorTrajectory_tendsto_zero_of_eq` proves that at $g_0 = g_2 > 0$ with $g_1 \in (0, 1)$, every trajectory starting from any $\tilde{\beta}_0 \in \mathbb{R}$ converges to $\tilde{\beta}_{\mathrm{fix}} = 0$ (with geometric decay $\tilde{\beta}_k = g_1^k \tilde{\beta}_0$ on $\mathbb{R}_-$ via `Papers.arxiv_2506_10203.isErrorTrajectory_tendsto_zero_of_eq_of_neg`).

---

### 5. Proposition 6 (Section 4.2, lines 607–620 of `main.tex` in `arXiv:2506.10203v1`)

#### Source Statement
Proposition 6 states that for $g_2 > g_0 > 0$ and $g_1 \in (0, 1)$, the solutions of the difference inclusion
$$\tilde{\beta}_{k+1} \in -g_0 + g_1 \tilde{\beta}_k - g_2 \mathrm{Sgn}(\tilde{\beta}_k)$$
satisfy the ultimate bound
$$\limsup_{k \to \infty} |\tilde{\beta}_k| \le \frac{g_0 + g_2}{1 + g_1}.$$

#### Discrepancy Analysis
The four-case proof in lines 614–620 of `main.tex` shows that for $V_k = |\tilde{\beta}_k|$, the one-step Lyapunov difference $\Delta V_k = V_{k+1} - V_k$ is strictly negative whenever $|\tilde{\beta}_k| > B := \frac{g_0 + g_2}{1 + g_1}$. However, for a discontinuous discrete-time map, $\Delta V_k < 0$ outside $[-B, B]$ does not imply $\limsup_{k \to \infty} V_k \le B$ unless $[-B, B]$ is positively invariant. When $\tilde{\beta}_k \in (0, B)$, we have $\mathrm{Sgn}(\tilde{\beta}_k) = \{+1\}$ and
$$\tilde{\beta}_{k+1} = g_1 \tilde{\beta}_k - (g_0 + g_2) \in \left(-(g_0 + g_2),\; -\frac{g_0 + g_2}{1 + g_1}\right) = (-(g_0 + g_2), -B),$$
so $|\tilde{\beta}_{k+1}| > B$ overshoots the bound $B$ in a single step upon crossing $0$ from below into $(0, g_2 - g_0)$ and then jumping back to the negative side.

#### Lean Counterexample and Amended Statements
In [`Papers/arxiv_2506_10203/SlowDynamics.lean`](Papers/arxiv_2506_10203/SlowDynamics.lean):
- **3-periodic counterexample with strictly positive physical burst widths**: `Papers.arxiv_2506_10203.prop6_periodic_orbit_counterexample` instantiates the physical parameters $c = \ln(4/3) > 0$, $\omega^\star = \pi > 0$, $\beta^\star = 4 > 0$, and $\gamma = 4/\sqrt{3} > 0$, yielding $g_0 = 1$, $g_1 = 3/4 \in (0, 1)$, and $g_2 = 2 > g_0$, with $\frac{g_0 + g_2}{1 + g_1} = \frac{12}{7}$. The 3-periodic sequence `periodicCounterexampleSeq` given by
  $$\tilde{\beta}_{3m} = \frac{4}{37}, \quad \tilde{\beta}_{3m+1} = -\frac{108}{37}, \quad \tilde{\beta}_{3m+2} = -\frac{44}{37}$$
  satisfies $\tilde{\beta}_k \ne 0$ and strictly positive physical burst widths $\beta_k = \beta^\star + \tilde{\beta}_k \in \{152/37, 40/37, 104/37\} \subset (0, \infty)$ at every step, satisfies both `ErrorInclusionStep` and `BetaFirstStep`, and has
  $$\limsup_{k \to \infty} |\tilde{\beta}_k| = \frac{108}{37} > \frac{12}{7} = \frac{g_0 + g_2}{1 + g_1}.$$
- **Four-case Lyapunov decrease theorem**: `Papers.arxiv_2506_10203.prop6_lyapunov_decrease` proves the paper's exact four-case property: whenever $|\tilde{\beta}_k| > \frac{g_0 + g_2}{1 + g_1}$, every next state $\tilde{\beta}_{k+1}$ satisfies $|\tilde{\beta}_{k+1}| < |\tilde{\beta}_k|$.
- **Amended global ultimate bound and exact sharpness**: `Papers.arxiv_2506_10203.prop6_ultimate_bound_repaired` proves that $[-(g_0 + g_2), g_2 - g_0] \subseteq [-(g_0 + g_2), g_0 + g_2]$ is positively invariant and that every solution of the difference inclusion satisfies
  $$\limsup_{k \to \infty} |\tilde{\beta}_k| \le g_0 + g_2.$$
  `Papers.arxiv_2506_10203.prop6_ultimate_bound_sharp` proves that this universal bound is sharp via the 2-periodic trajectory `sharpTwoPeriodicSeq` $(0, -4, 0, -4, \dots)$ for $c = \ln 2, \omega^\star = \pi, \beta^\star = 2, \gamma = 3\sqrt{2}$ ($g_0 = 1, g_1 = 1/2, g_2 = 3$), which attains $\limsup_{k \to \infty} |\tilde{\beta}_k| = 4 = g_0 + g_2$.

## Source & Attribution

- **Title**: *Formalizing Neuromorphic Control Systems: A General Proposal and A Rhythmic Case Study*
- **Author(s)**: Taisia Medvedeva, Alessio Franci, Fernando Castaños
- **Copyright**: Copyright © 2025 Taisia Medvedeva, Alessio Franci, Fernando Castaños (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.10203 (`arXiv:2506.10203v1`); arXiv eess.SY (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All definitions, assumptions, propositions, corollaries, and proofs in `arXiv:2506.10203v1` (Sections 2, 3, and 4) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom extensions or open-conjecture hypotheses. All paper-specific declarations reside in the `Papers.arxiv_2506_10203` namespace, using canonical Mathlib (`MeasureTheory.Measure.dirac`, `MeasureTheory.MemLp`, `Complex.arg`, `EReal`) and `PaperLib` (`PaperLib.Optimization.Control.DescribingFunction`, `PaperLib.Optimization.MonotoneOperator.MaximalMonotone`) carriers and bridges.

Two Section 3 hypothesis clarifications/strengthenings (finiteness of actuation events per period in Proposition 1 and strict monotonicity in Corollary 1) and three Section 4 statement discrepancies — the undamped boundary $\xi = 0 \in [0, 1]$ in Proposition 3, the bifurcation boundary $g_0 = g_2$ in Proposition 5, and one-step discrete-time overshoot across zero in the ultimate bound of Proposition 6 — are documented in `## Formalization Notes` alongside both the sharp amended theorems and compiling counterexamples on physical system parameters. Proposition 7 (Section 4.3) is formalized verbatim for the paper's explicit piecewise performance index $J$ in `eq:J`. Numerical simulation plots and heatmaps (Figs. 2–5) are empirical illustrations and are not formalized as theorems.

## Section-to-Module Mapping

| Paper Section | Module | Summary |
|:--- |:--- |:--- |
| Section 2: General Architecture & Core Section 3 Definitions | [`Papers/arxiv_2506_10203/Defs.lean`](Papers/arxiv_2506_10203/Defs.lean) | Dirac delta event functionals via `MeasureTheory.Measure.dirac` (`diracDelta`), signed actuation and adaptation spike trains over general event sets (`actuationSignal`, `adaptationSignal`), rectangular burst pulses (`burstPulse`), neuromorphic burst control signal (`controlSignal`, eq. (1)), adaptation burst width and causal reduction (`burstWidth`, `causalBurstWidth`, `burstWidth_eq_causalBurstWidth`, eqs. (2)–(3)), extended $\mathcal{L}_{qe}$ spaces via `MeasureTheory.MemLp` (`InExtendedLp`), `EReal`-valued neuromorphic and rhythmic control objectives (`SatisfiesNeuromorphicObjective`, `periodicErrorOp`, `amplitudeErrorOp`, `SatisfiesRhythmicObjective`, eqs. (4)–(5)) with non-vacuity (`satisfiesRhythmicObjective_sinusoid`) and unbounded-signal rejection (`not_satisfiesNeuromorphicObjective_unbounded`), plus Section 3 specifications (`ActuationEventSpec`, `describingFunction`, `SatisfiesHarmonicBalance`, `setSignum`, `AdaptationEventSpec`, `precedingEvent`, `adaptiveTransferFunction`, `adaptiveImpulseResponse`). |
| Section 3: Rhythmic Neuromorphic Control Design | [`Papers/arxiv_2506_10203/RhythmicDesign.lean`](Papers/arxiv_2506_10203/RhythmicDesign.lean) | Fast-timescale periodicity and half-wave anti-symmetry of burst actuation (`controlSignal_periodic`, `controlSignal_add_half_period`), finite-support summability and genuine interval integrability from finite events per period (`controlSignal_summable_of_finite_per_period`, `intervalIntegrable_controlSignal_of_finite_per_period`), bridges to `PaperLib.Optimization.Control.DescribingFunction` (`describingFunction_eq_paperLib`, `satisfiesHarmonicBalance_iff_isHarmonicBalanceSol`), zero DC component and Proposition 1 (`fourierA0_eq_zero`, `describingFunction_wellDefined`), Laplace transform identity $\mathcal{L}\{h\}(s) = H(s)$ for $\mathrm{Re}(s) > -c$ (`laplaceTransform_adaptiveImpulseResponse`), semigroup factorization (`adaptiveImpulseResponse_add`), and Proposition 2 / Corollary 1 (`causalBurstWidth_step_eq`, `beta_recursion`, `beta_recursion_of_strictMonoOn`, `beta_recursion_of_strictMono`, `beta_recursion_of_strictMonoOn_witness`). |
| Section 4.1: Case Study — Fast Dynamics & Self-Sustained Oscillations | [`Papers/arxiv_2506_10203/PendulumFast.lean`](Papers/arxiv_2506_10203/PendulumFast.lean) | Nonlinear controlled pendulum ODE and linearized transfer function (`SatisfiesPendulumODE`, `pendulumTransferFunction`, `pendulumFreqResponse`, `norm_pendulumFreqResponse`, `neg_arg_pendulumFreqResponse`, eq. (17)), concrete instantiation of Assumption 1 (`pendulumTrigger`, `pendulumPolarity`, `actuationEventSpec_pendulum`), bridge from the full event-train control signal `pendulumControl` to `pendulumPeriodControl` (`controlSignal_pendulum_eq_periodControl`), exact first-harmonic Fourier integrals $a_1 = \frac{2}{\pi}\sin(\omega\beta)$ and $b_1 = \frac{2}{\pi}(1 - \cos(\omega\beta))$ (`fourierA1_pendulumControl`, `fourierB1_pendulumControl`), describing function magnitude and phase linked to `Complex.norm` and `Complex.arg` (`norm_describingFunction_pendulumControl`, `arg_describingFunction_pendulumControl`, eq. (18)), Proposition 3 (`satisfiesHarmonicBalance_pendulum_iff`, `pendulum_harmonicBalance_existsUnique`, `pendulum_harmonicBalance_complex_existsUnique`, `hatOmega`, `hatA`, `pendulum_benchmark_hatA_hatOmega`, eqs. (19)–(20)), and the undamped boundary ($\xi = 0$) counterexample (`pendulum_harmonicBalance_no_sol_of_damping_zero`, `pendulum_damping_zero_counterexample`). |
| Section 4.2: Case Study — Slow Dynamics & Discrete-Time Behavior | [`Papers/arxiv_2506_10203/SlowDynamics.lean`](Papers/arxiv_2506_10203/SlowDynamics.lean) | Discrete-time burst-width recursion and error difference inclusion bridged from Section 3.2 (`BetaFirstStep`, `ErrorInclusionStep`, `IsErrorTrajectory`, `coeffG0`, `coeffG1`, `coeffG2`, `betaFirstStep_iff_errorInclusionStep`, `causalBurstWidth_single_event_mem_betaFirstStep`, `causalBurstWidth_single_event_mem_betaFirstStep_of_adaptationSpec`, eqs. (21)–(24)), maximal monotonicity of $\mathrm{Sgn}$ and resolvent bridge to `PaperLib.Optimization.MonotoneOperator.MaximalMonotone` (`isMaximalMonotone_setSignum`, `resolvent_setSignum_eq`), Proposition 4 (`signumResolvent`, `mem_id_add_smul_setSignum_iff`, `errorFixedPoint_unique`, eq. (25)), Proposition 5 (`errorFixedPoint_globallyAsymptoticallyStable_of_lt`, `errorFixedPoint_gas_physical_witness`, `isErrorTrajectory_tendsto_zero_of_eq`, `prop5_boundary_not_lyapunovStable`, eq. (26)), Proposition 6 (`prop6_lyapunov_decrease`, `prop6_ultimate_bound_repaired`, `prop6_ultimate_bound_sharp`, `prop6_periodic_orbit_counterexample`), and Hopf-like bifurcation threshold $\gamma^\star$ (`gammaBifurcation`, `coeffG2_eq_coeffG0_iff`). |
| Section 4.3: Parameter Optimization | [`Papers/arxiv_2506_10203/Optimization.lean`](Papers/arxiv_2506_10203/Optimization.lean) | Steady-state and ultimate-bound performance indices (`costJs`, `costJu`, `costJ`, `worstCaseCostJ`, eqs. (29)–(30)), inner supremum characterization across the three parameter regimes (`worstCaseCostJ_of_lt`, `worstCaseCostJ_of_mem_Ioc`, `worstCaseCostJ_of_le`), Proposition 7 establishing global minimax optimality of $\gamma_{\mathrm{opt}}$ (`gammaOpt`, `prop_optimization`, eq. (31)), zero-uncertainty coincidence with the bifurcation threshold (`gammaOpt_eq_gammaBifurcation_of_eq`, `costJ_gammaOpt_eq_zero_of_eq`), and benchmark non-vacuity witnesses (`prop_optimization_benchmark_witness`). |
