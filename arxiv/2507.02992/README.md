# Optimal Breakaways in Cycling: Balancing Energy Expenditure and Crash Risk (`arXiv:2507.02992v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of J. Chico-Vázquez and I. M. Griffiths, *A mathematical model for optimal breakaways in cycling: balancing energy expenditure and crash risk* (`arXiv:2507.02992v1`).

## Formalization Notes

The notes below record seven minor statement discrepancies between the printed LaTeX expressions in the compiled source of J. Chico-Vázquez and I. M. Griffiths (*A mathematical model for optimal breakaways in cycling: balancing energy expenditure and crash risk*, `arXiv:2507.02992v1`, `cycling_project.tex`) and the mathematical derivations formalized under standard Lean axioms in `Papers.arxiv_2507_02992`. Because `\documentclass[twocolumn]{svjour_blank}` is compiled without `numbook`, equations are numbered globally `(1)`–`(53)`. Each discrepancy has a formalized counterexample witness satisfying all standing parameter assumptions alongside the amended statement.

---

### 1. Non-dimensional energy scale exponent (§2.2, eq. (6), line 227)

- **Printed statement**: Equation (6) writes
  $$\hat{E} = \left(\frac{\langle \hat{C}_d\rangle \rho A \langle \hat{P}(0)\rangle L^3}{2}\right)^{1/3} E$$
  (`paperPrintedEnergyScale` in `GoverningEquations.lean`), with power $\langle \hat{P}(0)\rangle^1$ inside the cube root.
- **Derived relation**: Under the accompanying scalings $\hat{P} = \langle \hat{P}(0)\rangle P$ and $\hat{t} = T_0 t$ with $T_0 = (\langle \hat{C}_d\rangle \rho A L^3 / (2\langle \hat{P}(0)\rangle))^{1/3}$ (`timeScale`), the cumulative energy integral $\hat{E}(\hat{t}) = \int_0^{\hat{t}} \hat{P}(\hat{t}')\,\mathrm{d}\hat{t}'$ (eq. (5)) transforms with scale factor
  $$\hat{E}_0 = \langle \hat{P}(0)\rangle T_0 = \left(\frac{\langle \hat{C}_d\rangle \rho A \langle \hat{P}(0)\rangle^2 L^3}{2}\right)^{1/3}$$
  (`energyScale` in `GoverningEquations.lean`), ensuring unit dimensionless energy $E = 1$ (eq. (11)) for a unit-power flat peloton over $t \in [0, 1]$.
- **Lean verification & counterexample**:
  - `energyScale_eq_pZeroAvg_mul_timeScale` and `dimEnergy_rescaled_eq` prove $\hat{E}(\hat{t}) = \hat{E}_0 E(t)$ for all positive parameters.
  - `paperPrintedEnergyScale_eq_iff` proves `paperPrintedEnergyScale = energyScale ↔ ⟨P̂(0)⟩ = 1`.
  - `paperPrintedEnergyScale_benchmark_discrepancy` exhibits the discrepancy at the paper's physical values ($\langle \hat{C}_d\rangle = 1$, $\rho = 1.225$, $A = 0.4$, $L = 10^5$, $\langle \hat{P}(0)\rangle = 150\text{ W}$).

---

### 2. Prose sign of the finish-time difference $\Delta t$ (§2.4, line 323 vs. §3, eq. (22), line 379)

- **Printed statement**: Following eq. (17) for the objective $\mathcal{M} = -\beta \Delta t + (1 - \beta)\mathcal{P}$, the prose in §2.4 states $\Delta t = t_f - t_p$ while simultaneously stating that $\mathcal{M}$ should be small when the breakaway rider finishes far ahead of the peloton ($t_f < t_p$). Equation (22) and all later sections define $\Delta t = 1 - t_f = t_p - t_f$.
- **Derived relation**: Minimization of $\mathcal{M} = -\beta \Delta t + (1 - \beta)\mathcal{P}$ requires $\Delta t = t_p - t_f$ (`timeAhead`, and `unitTimeAhead t_f = 1 - t_f` at $t_p = 1$) so that earlier finishes ($t_f < t_p$, $\Delta t > 0$) reduce $\mathcal{M}$.
- **Lean verification & counterexample**:
  - `timeAhead_prose_sign_discrepancy` proves that whenever $t_f < t_p$ and $0 < \beta$, replacing `timeAhead t_p t_f` with `t_f - t_p` reverses the inequality relative to finishing with the peloton ($\Delta t = 0$).
  - `timeAhead_prose_sign_benchmark` instantiates this sign reversal at $t_p = 1$, $t_f = 9/10$, $\beta = 1/2$, $\mathcal{P} = 1/20$.

---

### 3. Lurking-power inequality for near-front riders (§3, line 340)

- **Printed statement**: Section 3 remarks that by the choice of non-dimensionalization, $P_{l,i} = C_{d,i} < 1$ for every $i > 1$.
- **Derived relation**: Because $C_{d,i} = \hat{C}_{d,i} / \langle \hat{C}_d\rangle$, strict monotonicity gives $C_{d,i} < C_{d,1}$ for every $i \ge 2$ (`dimlessDrag_lt_dimlessDrag_one`) and $C_{d,N} < 1$ at the rear of any multi-rider peloton (`dimlessDrag_last_lt_one`), whereas $C_{d,i} < 1$ holds if and only if $\hat{C}_{d,i} < \langle \hat{C}_d\rangle$ (`dimlessDrag_lt_one_iff`). Riders close to the front of a large peloton still have drag strictly above the peloton mean.
- **Lean verification & counterexample**:
  - `dimlessDrag_two_gt_one_benchmark` proves $1 < C_{d,2}$ on the paper's benchmark parameters ($\hat{C}_d^{\min} = 0.05$, $\hat{C}_d^{\max} = 0.9$, $\lambda = 0.25$, $N = 75$).

---

### 4. Inner-layer drag exponent sign and inertial timescale (Appendix A, eqs. (38)–(39), lines 695–704)

- **Printed statement**: Appendix A places an attacking rider starting behind the peloton head at $\zeta_i(0) = -(i - 1) < 0$ moving forward to $\zeta_i = 0$ at the front, while eq. (39) prints $C_{d,i}(\zeta_i) = (\hat{C}_d^{\min} + (\hat{C}_d^{\max} - \hat{C}_d^{\min})e^{-\lambda \zeta_i})/\langle \hat{C}_d\rangle$ (`paperPrintedInnerDrag` in `InnerPelotonLayer.lean`) and line 695 scales $t = t_a + \epsilon^2 \tilde{\tau}$ with $\delta = \gamma \epsilon^2$.
- **Derived relation**:
  1. For signed offset $\zeta_i \le 0$ behind the peloton front, the trailing distance is $-\zeta_i \ge 0$, so consistency with eq. (2) (`dimDragProfile`) gives exponent $+\lambda \zeta_i$ (`innerPelotonDrag`, proved in `innerPelotonDrag_eq_dimDragProfile`), keeping sheltered drag strictly below solo drag $\hat{C}_d^{\max} / \langle \hat{C}_d\rangle$ and yielding a unique peloton-transit trajectory reaching $\zeta_i(\tau_d) = 0$ with positive exit speed (`existsUnique_innerTransit_exit`). Under the printed sign $-\lambda \zeta_i > 0$, sheltered drag exceeds solo drag.
  2. With $\delta = \gamma \epsilon^2$, balancing $\epsilon m_i\,\mathrm{d}^2 x_i / \mathrm{d}t^2$ (eq. (9)) against $O(1)$ net propulsive force in eq. (38) while preserving $\mathrm{d}x_i/\mathrm{d}t = 1 + O(\epsilon^{1/2})$ corresponds to the inner timescale $t = t_a + \epsilon^{3/2} \tau$; under the printed scaling $t = t_a + \epsilon^2 \tilde{\tau}$, the inertial left-hand side evaluates to $\epsilon^{-1}\gamma m_i \zeta_i''(\tilde{\tau})$ rather than $\gamma m_i \zeta_i''(\tilde{\tau})$.
- **Lean verification & counterexample**:
  - `innerPelotonDrag_lt_cMax_lt_paperPrintedInnerDrag` proves `innerPelotonDrag < cMax / cDragAvg < paperPrintedInnerDrag` for every $\zeta < 0$ when $\hat{C}_d^{\min} < \hat{C}_d^{\max}$, $0 < \langle \hat{C}_d\rangle$, and $0 < \lambda$.
  - `paperPrintedInnerTimescale_inertial_mismatch` and `paperPrintedInnerTimescale_benchmark_discrepancy` (`InnerPelotonLayer.lean`) exhibit the $\epsilon^{-1}$ inertial mismatch of the printed $t = t_a + \epsilon^2 \tilde{\tau}$ scaling at $\epsilon = 1/200$ along the inner-transit ODE solution, while `innerTransit_distinguished_limit` verifies the exact $\epsilon^{3/2}$ rescaling identity and $\mathrm{d}x/\mathrm{d}t \to 1$ as $\epsilon \to 0^+$.

---

### 5. Outer post-escape velocity solution and large-time limit (Appendix A, eqs. (40)–(41), lines 706–715)

- **Printed statement**: After deriving the outer displacement equation $m_i X_i'' = P_i(1 + X_i')^{-1} - C_{d,i}(0)(1 + X_i')^2$ (eq. (40), so $m_i v_i' = P_i v_i^{-1} - C_d(0) v_i^2$, `IsOuterVelocitySolution`), eq. (41) prints
  $$v_i(\tau) = \frac{P_i v_f}{C_d(0) v_f + (P_i - C_d(0) v_f)e^{-P_i \tau / m_i}}$$
  (`paperOuterVelocity` in `AttackMicrostructure.lean`) and line 714 writes $v_\infty \equiv P_i / C_d(0)$.
- **Derived relation**: `paperOuterVelocity` solves the linear-power Bernoulli ODE $m_i v_i' = P_i v_i - C_d(0) v_i^2$ (`hasDerivAt_paperOuterVelocity`) and converges to $P_i / C_d(0)$ (`tendsto_paperOuterVelocity_atTop`), rather than solving `IsOuterVelocitySolution`. The true reciprocal-power ODE has equilibrium $(P_i / C_d(0))^{1/3}$ matching $v_a$ in §3, admits the implicit first integral `outerVelocityPotential` (`hasDerivAt_outerVelocityPotential`, `outerVelocity_implicit_solution`), and possesses a unique global smooth solution converging to $(P_i / C_d(0))^{1/3}$ (`outerVelocitySolution`, `existsUnique_isOuterVelocitySolution`, `tendsto_outerVelocitySolution_atTop`).
- **Lean verification & counterexample**:
  - `paperOuterVelocity_not_isOuterVelocitySolution` proves `paperOuterVelocity` fails `IsOuterVelocitySolution` on $[0, \infty)$ for every positive parameter choice with $v_f \neq 1$.
  - `paperOuterVelocity_benchmark_discrepancy` exhibits the failure and distinct equilibrium limit on $P_a = 3.6$, $C_d(0) = 1.43$, $m = 1$, $v_f = 1.6$.

---

### 6. Derivative of $\Delta t(x_a)$ and label typo in Appendix B (eqs. (44)–(45), lines 807 & 811)

- **Printed statement**: Equation (44) (line 807) writes
  $$\frac{\partial \Delta t}{\partial x_a} = 1 + \frac{3}{2}\left(\frac{1 - x_a}{E^\ast - C_{d,i}}\right)^{1/2} C_{d,1}^{1/2} - \frac{C_{d,i} C_{d,1}^{1/2}}{2}\left(\frac{1 - x_a}{E^\ast - C_{d,i}}\right)^{3/2}$$
  (`paperAppendixDeltaTDeriv`), omitting $x_a$ multiplying $C_{d,i}$ inside $E^\ast - C_{d,i} x_a$ and printing $+1$ instead of $-1$. Equation (45) (line 811) labels the evaluation $\frac{1}{2}(1 - C_{d,i}/C_{d,1})$ as $\left.\frac{\partial \mathcal{P}}{\partial x_a}\right|_{x_a = x_a^{\min}}$ instead of $\left.\frac{\partial \Delta t}{\partial x_a}\right|_{x_a = x_a^{\min}}$.
- **Derived relation**: Differentiating eq. (23) gives
  $$\frac{\partial \Delta t}{\partial x_a} = -1 + \frac{3}{2}\eta C_{d,1}^{1/2} - \frac{C_{d,i} C_{d,1}^{1/2}}{2}\eta^3, \qquad \eta = \left(\frac{1 - x_a}{E^\ast - C_{d,i} x_a}\right)^{1/2}$$
  (`hasDerivAt_deltaTByPos` in `SimpleBreakaway.lean`), whose evaluation at $\eta(x_a^{\min}) = C_{d,1}^{-1/2}$ (eq. (46)) is indeed $\left.\frac{\partial \Delta t}{\partial x_a}\right|_{x_a = x_a^{\min}} = \frac{1}{2}(1 - C_{d,i}/C_{d,1})$ (`hasDerivAt_deltaTByPos_minAttackPos`).
- **Lean verification & counterexample**:
  - `appendix_deltaT_deriv_discrepancy` (`SimpleBreakawayOptimality.lean`) proves `paperAppendixDeltaTDeriv ≠ (1 / 2) * (1 - C_{d,i} / C_{d,1})` at $x_a = x_a^{\min}$ on the paper's benchmark values $C_{d,1} = 1.43$, $C_{d,i} = 0.46$, $E^\ast = 1.2$.

---

### 7. Trailing `= 0` in elevated inertial ODEs and speed prose slip (Appendix C, eqs. (49) & (51), lines 834, 842, 856)

- **Printed statement**: Equations (49) and (51) (lines 834 and 842) append `= 0` to the right-hand side of the inertial equations of motion $\epsilon \ddot{x}_p = P v_p^{-1} - v_p^2 - \gamma \sin\theta(x_p) = 0$ and $\epsilon m_i \ddot{x}_i = P_i v_i^{-1} - C_{d,i} v_i^2 - m_i \gamma \sin\theta(x_i) = 0$. In addition, line 856 writes that the rider's power $P_i(t)$ maintains $v_i = 1$ before the breakaway and $v_i = P_a$ after the breakaway.
- **Derived relation**:
  1. For any trajectory with $\epsilon > 0$, $m_i > 0$, and non-zero acceleration $\dot{v} \neq 0$, the force-balance right-hand side equals $\epsilon m_i \dot{v} \neq 0$ (`IsDimElevatedRiderTrajectory`, `IsElevatedPelotonTrajectory`, `IsElevatedRiderTrajectory` in `ElevationDynamics.lean`). Only in the quasi-steady limit $\epsilon = 0$ does the right-hand side vanish identically.
  2. On an undulating course in the quasi-steady regime ($\epsilon = 0$), the pre-attack peloton speed solves $v_p^3 + \gamma\sin(\theta(x)) v_p = 1$ and the post-attack solo speed solves $C_{d,1} v_i^3 + m_i \gamma \sin(\theta(x)) v_i = P_a$ (`quasiSteadyElevatedSpeed`).
- **Lean verification & counterexample**:
  - `inertial_elevated_nonzero_accel_ne_zero` and `isElevatedRiderTrajectory_rhs_ne_zero_of_accel_ne_zero` prove in general that the force-balance right-hand side is non-zero whenever $\epsilon > 0$, $m > 0$, and $\dot{v} \neq 0$, and `elevated_inertial_rhs_nonzero_benchmark` (`ElevationDynamics.lean`) exhibits explicit smooth accelerated trajectories satisfying `IsElevatedPelotonTrajectory` and `IsElevatedRiderTrajectory` on $[0, 1]$ with positive power at $\epsilon = 1/200$, $m = 1$, $C_{d,1} = 1.43$, $\gamma = 40$ whose force-balance right-hand side is non-zero everywhere on $[0, 1]$.
  - `isElevatedPelotonTrajectory_quasiSteady_eq` and `isElevatedRiderTrajectory_quasiSteady_eq` establish the exact terrain-dependent quasi-steady velocity formulas, and `elevated_speed_prose_benchmark_discrepancy` (`ElevationDynamics.lean`) proves `quasiSteadyElevatedSpeed 1 4 1 ≠ 1` (pre-attack uphill peloton speed) and `quasiSteadyElevatedSpeed (143/100) 0 (18/5) ≠ 18/5` and `quasiSteadyElevatedSpeed (143/100) 4 (18/5) ≠ 18/5` (post-attack solo speeds on flat and uphill sectors).

## Source & Attribution

- **Title**: *A mathematical model for optimal breakaways in cycling: balancing energy expenditure and crash risk*
- **Author(s)**: J. Chico-Vázquez, I. M. Griffiths
- **Copyright**: Copyright © 2025 J. Chico-Vázquez, I. M. Griffiths (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.02992 (`arXiv:2507.02992v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source covered**: `cycling_project.tex` (up to `\end{document}`) and `sections/appendix_complex_crash.tex`, covering §§2–5 and Appendices A–D, excluding commented-out draft passages.
- **Analytical formalization of numerical plots**: Parameter sweeps and SciPy `solve_ivp` ODE simulations plotted in Figures 2–9 are formalized through their exact underlying analytical equations, existence and uniqueness theorems, monotonicity and comparative-statics proofs, asymptotic limits, and concrete benchmark theorems evaluated on the paper's representative parameters ($N = 75$, $i = 5$, $C_{d,1} = 1.43$, $C_{d,i} = 0.46$, $\omega = 0.5$, $\mathbb{P}(C) = 2$, $\gamma = 40$, etc.) rather than floating-point numerical solver runs.
- **Statement discrepancies**: Seven formalization notes and statement discrepancies between printed equations/prose in `arXiv:2507.02992v1` and their mathematical derivations are documented with compiling counterexamples and amended formulations in `## Formalization Notes`.

## Module Map

All declarations live strictly inside `namespace Papers.arxiv_2507_02992` and are re-exported by [`Papers/arxiv_2507_02992.lean`](Papers/arxiv_2507_02992/):

| Module | Paper Sections | Contents |
|:--- |:--- |:--- |
| [`GoverningEquations.lean`](Papers/arxiv_2507_02992/GoverningEquations.lean) | §2.1–§2.4, §3, Appendix D | Peloton averaging, grid geometry, exponential drafting drag `dimDragProfile` / `dimlessDrag`, dimensional & dimensionless equations of motion, integral energy scaling `energyScale`, general & exponential crash propagation `generalCondCrashProb` / `condCrashProb` / `raceCrashProb`, simple-attack crash probability, finish-time advantage `timeAhead`, and objective `breakawayObjective`. |
| [`SimpleBreakaway.lean`](Papers/arxiv_2507_02992/SimpleBreakaway.lean) | §3, Appendix B | Constant-power profile `simplePowerProfile`, quasi-steady solo speed `attackVelocity`, earliest/minimum attack position `earliestAttackPos` / `minAttackPos`, energy-preserving attack power `requiredAttackPower`, finish-time advantages `deltaTByPower` / `deltaTByPos`, large-power limit `tendsto_deltaTByPower_atTop`, substitution variable `etaOfPos`, exact derivative `hasDerivAt_deltaTByPos`, and kink at `x_a^{min}`. |
| [`SimpleBreakawayOptimality.lean`](Papers/arxiv_2507_02992/SimpleBreakawayOptimality.lean) | §4.1–§4.2, Appendix B | Crash-adjusted objective `simpleAttackObjective`, inverse `η`-maps `posOfEta` / `powerOfEta`, depressed cubic `depressedCubicLHS`, strict convexity, critical risk threshold `criticalRisk ∈ (0, 1)`, root existence/uniqueness `optimalEta`, and unique global minimizer `optimalAttackPos` (`isMinOn_optimalAttackPos`, `eq_optimalAttackPos_of_isMinOn`). |
| [`SimpleBreakawayStatics.lean`](Papers/arxiv_2507_02992/SimpleBreakawayStatics.lean) | §3, §4.2.1–§4.2.4 | Winning thresholds `minWinningEnergy_sInf` ($\mathcal{E}_{\min}(\beta)$) and `minWinningRisk_sInf` ($\beta_{\min}(E^\ast)$), non-viability for $E^\ast \le C_{d,i}$, comparative statics in $\beta$, $E^\ast$, and $\omega$, extremal limits $\beta = 0$, $\beta = 1$, and $\beta \to 1^-$, and benchmark verification `simpleBreakaway_paper_benchmark`. |
| [`FatigueBreakaway.lean`](Papers/arxiv_2507_02992/FatigueBreakaway.lean) | §5.1–§5.2 | Exponential fatigue power `fatiguePowerProfile`, total energy `fatigueTotalEnergy`, peak-power inversion `maxAttackPowerTimeDep`, trajectory `fatigueVelocity` / `fatiguePosition`, exhaustion time `fatigueExhaustionTime`, implicit finish time `fatigueFinishTime`, compactness of feasible sets `isCompact_feasibleFatigueSet`, minimizer existence `exists_min_fatigueObjective`, $\mu \to 0^+$ endurance and $\mu \to +\infty$ peak-power $\Theta(\mu)$ asymptotics, and benchmark verification `fatigueBreakaway_paper_benchmark`. |
| [`InnerPelotonLayer.lean`](Papers/arxiv_2507_02992/InnerPelotonLayer.lean) | Appendix A | Inner peloton-transit drag `innerPelotonDrag`, work integral `innerTransitWork`, exact exit kinetic energy `innerTransit_exit_velocity_sq`, unconditional exit-time ODE existence and uniqueness `existsUnique_innerTransit_exit`, `ε^{3/2}` distinguished-limit rescaling `innerTransit_distinguished_limit`, and timescale discrepancy `paperPrintedInnerTimescale_benchmark_discrepancy`. |
| [`AttackMicrostructure.lean`](Papers/arxiv_2507_02992/AttackMicrostructure.lean) | Appendix A | Outer displacement/velocity ODEs `IsOuterDisplacementSolution` / `IsOuterVelocitySolution`, analysis of printed Bernoulli formula `paperOuterVelocity`, repaired potential `outerVelocityPotential`, global unique solution `existsUnique_isOuterVelocitySolution`, and convergence to `(P_i / C_d(0))^{1/3}`. |
| [`ElevationDynamics.lean`](Papers/arxiv_2507_02992/ElevationDynamics.lean) | Appendix C | Gravity-to-drag ratio `gravityParam` (`γ ≈ 40`), elevated equations of motion `IsDimElevatedRiderTrajectory` / `IsElevatedPelotonTrajectory` / `IsElevatedRiderTrajectory`, constant-grade peloton trajectories `isElevatedPelotonTrajectory_const_grade`, uphill delay and downhill speedup witnesses `elevated_peloton_finishTime_benchmark_witness`, course steepness `courseSteepness`, unique positive quasi-steady speed `quasiSteadyElevatedSpeed`, clamped lurking power `clampedLurkingPower`, steep-descent speed reversal across `elevatedCritSlope`, and benchmark verification `elevation_paper_benchmark`. |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2507_02992'
lake exe axioms --module 'Papers.arxiv_2507_02992'
```
