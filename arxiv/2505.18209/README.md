# Optimal Control of Covid-19 Interventions in Public Health Management (`arXiv:2505.18209v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Isabella Kemajou-Brown, Romario Gildas Foko Tiomela, Olawale Nasiru Lawal,
Samson Adekola Alagbe, and Serges Love Teutu Talla, *"Optimal Control of Covid-19 Interventions in
Public Health Management"*, `arXiv:2505.18209v1` (submitted 2025-05-22).

## Source & Attribution

- **Title**: *Optimal Control of Covid-19 Interventions in Public Health Management*
- **Author(s)**: Isabella Kemajou-Brown, Romario Gildas Foko Tiomela, Olawale Nasiru Lawal, Samson Adekola Alagbe, Serges Love Teutu Talla
- **Copyright**: Copyright © 2025 Isabella Kemajou-Brown, Romario Gildas Foko Tiomela, Olawale Nasiru Lawal, Samson Adekola Alagbe, Serges Love Teutu Talla (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.18209 (`arXiv:2505.18209v1`, version `arXiv:2505.18209v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All declarations live in `namespace Papers.arxiv_2505_18209` and are proved **under standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms, external
megatheorems, or conditional conjecture hypotheses.

The formalization covers all mathematical definitions, remarks, lemmas, propositions, and theorems
compiled in `Optimal_Control_Max.tex` (`arXiv:2505.18209v1`):

- **Section 2 (Preliminaries)**: interval function spaces $C([a,b])$, $C^1([a,b])$, $PC([a,b])$,
  and $PC^1([a,b])$; general and control-affine control systems; Lagrange and Bolza functionals;
  Pontryagin's Maximum Principle (constrained Hamiltonian extremality and interior stationarity on
  piecewise-$C^1$ state/costate and piecewise-continuous control trajectories); and Filippov–Cesari
  existence of optimal controls for control-affine Bolza problems over compact convex control sets.
- **Section 3.1 (COVID-19 Compartmental Model)**: seven-compartment state dynamics
  $x = (S, E, I_a, I_s, H, R, D) \in \mathbb{R}^7$ (`EuclideanSpace ℝ (Fin 7)`), nine Lebesgue
  measurable public-health controls $u = (u_1, \dots, u_9) : \mathbb{R} \to [0, u_{\max}]^9$
  (`0 ≤ uMax ≤ 1 / 4`), control-affine decomposition $f_0(t, x, u) = f_1(x) + f_2(x) u$, mass
  conservation, forward invariance of the nonnegative population simplex
  $\Delta_N = \{x \ge 0 : \sum_i x_i = N\}$, Carathéodory global trajectory existence and $L^1$
  stability, and backward linear Carathéodory adjoint equations.
- **Section 3.2 (Cost Minimization $J_1$)**: quadratic cost integrand $\mathcal{L}_1$, exact convex
  combination identity, convexity and quadratic coercivity, existence of a globally optimal
  admissible control (`exists_optimal_costControl`), seven-component backward adjoint system with
  zero terminal transversality conditions $\alpha_i(T) = 0$, unconstrained stationary ratios
  $\omega_1^*, \dots, \omega_9^*$, and three-branch box-clamped Pontryagin characterization
  (`charac_costOptimalControl`).
- **Section 3.3 (Effectiveness Maximization $J_2$)**: discounted linear effectiveness integrand
  $\mathcal{L}_2$, control affinity (hence simultaneous convexity and concavity), existence of a
  globally optimal admissible control (`exists_optimal_effectivenessControl`), seven-component
  backward adjoint system with discounted state-weight forcing, switching functions
  $\partial \mathcal{H}/\partial u_i$, and bang-bang plus singular-arc optimality conditions
  (`charac_effectivenessOptimalControl`, `effectivenessOptimalControl_singular_conditions`).
- **Section 3.4 (Feasibility Maximization $J_3$)**: discounted quadratic feasibility functional
  $J_3$, its linear-in-$u$ concave-envelope relaxation on $[0, u_{\max}]^9$, relaxed optimal
  control existence and bang-bang transfer to $J_3$, unconditional global optimality of full effort
  $u^* \equiv u_{\max}$ above an explicit weight threshold, backward adjoint system, unconstrained
  global minimization of $\mathcal{H}$ at $\tilde{u}_i = e^{\sigma t}\omega_i^*$, and repaired
  bang-bang Pontryagin switching characterization (`charac_feasibilityOptimalControl`).

Where statements in `arXiv:2505.18209v1` require mathematical refinement (boundary vs. interior
Pontryagin stationarity, control-affinity in Proposition `ExistContr`, `uMax ≤ 1 / 4` for
compartmental nonnegativity under simultaneous outflow controls, and convex-quadratic maximization
in Section 3.4), this package provides both Lean counterexamples to the unrefined statements and
formal proofs of the repaired theorems; see [Formalization Notes](#formalization-notes). Figure 1
(`COVID19_Spread.PNG`, lines 264–269) is an
illustrative seven-compartment schematic (`S`, `E`, `Ia`, `Is`, `H`, `R`, `D`) whose transition and
contact arrows match `\eqref{diff}` (`uncontrolledCovidField`, extended with controls in
`\eqref{contsyst1}` / `covidField`). Section 4 (`\label{conclusion}`, lines 1333–1338) consists
solely of prose concluding remarks and contains no mathematical statements, numerical simulations, or
empirical plots.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2505_18209.lean` | Top-level umbrella re-exporting all submodules |
| `Papers/arxiv_2505_18209/ControlSystems.lean` | Spaces `contSpace`, `c1Space`, `pcSpace`, `pc1Space`; `IsControlSystem` and `IsControlAffineField` |
| `Papers/arxiv_2505_18209/PontryaginPrinciple.lean` | `lagrangeFunctional`, Bolza identity, and `repaired_pmp_bolza_min` / `repaired_pmp_bolza_max` |
| `Papers/arxiv_2505_18209/ControlExistence.lean` | `IsControlAffineAdmissible` and `exists_optimalControl_controlAffine_{min,max}` |
| `Papers/arxiv_2505_18209/ControlCounterexamples.lean` | `prelim_pmp_boundary_counterexample` and `prelim_existContr_counterexample` |
| `Papers/arxiv_2505_18209/Model.lean` | `CovidParams`, `controlBox`, `covidField`, `covidDrift`, `covidControlMatrix`, and `covidStateJacobian` |
| `Papers/arxiv_2505_18209/SimplexBlowup.lean` | `literal_box_inward_and_growth_failure` and `literal_box_simplex_escape_and_blowup` on `[0, 1]^9` |
| `Papers/arxiv_2505_18209/Adjoint.lean` | `covidTraj`, `covidTraj_mem_massSimplex`, `covidAdjointTraj`, and `covid_adjoint_firstOrder_bound` |
| `Papers/arxiv_2505_18209/CostControl.lean` | Cost objective $J_1$: `exists_optimal_costControl` and `charac_costOptimalControl` |
| `Papers/arxiv_2505_18209/EffectivenessControl.lean` | Effectiveness objective $J_2$: `convexOn_effectivenessLagrangian`, `exists_optimal_effectivenessControl`, and `charac_effectivenessOptimalControl` |
| `Papers/arxiv_2505_18209/FeasibilityControl.lean` | Feasibility objective $J_3$: concave relaxation, `exists_optimal_feasibilityControl_of_large_weights`, and `charac_feasibilityOptimalControl` |
| `Papers/arxiv_2505_18209/FeasibilityCounterexamples.lean` | `not_concaveOn_feasibilityLagrangian`, `feasibility_not_weak_usc`, and `characTheoContr3_counterexample` |

## Formalization Notes

This document records statement discrepancies identified while formalizing Isabella Kemajou-Brown,
Romario Gildas Foko Tiomela, Olawale Nasiru Lawal, Samson Adekola Alagbe, and Serges Love Teutu
Talla, *"Optimal Control of Covid-19 Interventions in Public Health Management"*,
`arXiv:2505.18209v1` (`Optimal_Control_Max.tex`, submitted
2025-05-22). Each item below pairs a compiled statement in `arXiv:2505.18209v1` with a verified
counterexample on standard mathematical carriers and the corresponding repaired theorem in
`namespace Papers.arxiv_2505_18209`, all proved under standard Lean axioms.

---

### 1. Boundary Controls vs. Unconstrained Stationarity in Pontryagin's Maximum Principle

- **Compiled location**: Section 2, unlabelled Proposition *"Pontryagin's
  Maximum Principle"* (`Optimal_Control_Max.tex`, lines 166–201; see also the companion Remark on
  lines 204–214, citing Pontryagin [28] and Lewis [23]).
- **Discrepancy**: Line 173 introduces an open set $U \subseteq \mathbb{R}^r$ alongside a general
  control constraint set $\mathcal{U}$, and condition (i) of the Proposition (line 180) states the
  first-order stationarity equation $\frac{\partial H}{\partial u}(t, x(t), u(t), \alpha(t)) = 0$
  for optimal controls $u \in PC([a,b]; \mathcal{U})$ without requiring $u(t) \in \mathrm{int}(\mathcal{U})$.
  On closed bounded control sets such as $[0, u_{\max}]^m$ used throughout Section 3, optimal
  controls frequently saturate the boundary with $\frac{\partial H}{\partial u} \neq 0$, where the
  true necessary condition is the pointwise Hamiltonian extremality stated in the Remark on lines
  207–211.
- **Verified counterexample**: `Papers.arxiv_2505_18209.prelim_pmp_boundary_counterexample`
  (`Papers/arxiv_2505_18209/ControlCounterexamples.lean`) considers $[a, b] = [0, 1]$, compact
  convex control set $\mathcal{U} = [0, 1]$, dynamics $f(t, x, u) = 0$, running cost
  $g(t, x, u) = u$, and terminal payoff $\phi(x) = 0$. Both $u^* \equiv 0$ (global minimizer) and
  $u^* \equiv 1$ (global maximizer) lie in $PC([0, 1]; \mathcal{U})$ with smooth constant state
  trajectories, yet $\frac{\partial H}{\partial u}(t, x(t), u^*(t), \alpha(t)) = 1 \neq 0$ for
  every costate $\alpha$ and every $t \in [0, 1]$.
- **Repaired formalization**: `Papers/arxiv_2505_18209/PontryaginPrinciple.lean` establishes
  pointwise Hamiltonian minimization and maximization over general control sets together with
  piecewise-$C^1$ backward adjoint existence (`repaired_pmp_bolza_min`, `repaired_pmp_bolza_max`),
  and deduces interior stationarity `fderiv ℝ (fun w ↦ H(t, x*(t), w, α(t))) (u*(t)) = 0` whenever
  $u^*(t) \in \mathrm{int}(\Omega)$ (`fderiv_pontryaginHamiltonian_eq_zero_of_isMinOn`,
  `fderiv_pontryaginHamiltonian_eq_zero_of_isMaxOn`).

---

### 2. Control-Affinity in Proposition `ExistContr`

- **Compiled location**: Section 2, Proposition `\label{ExistContr}`
  (*"Existence of an optimal control"*, `Optimal_Control_Max.tex`, lines 230–256, citing Fleming
  and Rishel [14] and Cesari [12]).
- **Discrepancy**: Proposition `ExistContr` states that if (i) $\mathcal{U} \subset \mathbb{R}^m$
  is closed, convex, and bounded, (ii) $f(x, u)$ is $C^1$ and linearly bounded in $(x, u)$, (iii)
  $L(t, x, u)$ is convex (resp. concave) in $u$ for each $(t, x)$, and (iv) $L$ satisfies a
  superlinear growth bound in $\|u\|$, then $\min_{u \in \mathcal{U}} J(u)$ (resp.
  $\max_{u \in \mathcal{U}} J(u)$) is attained. In Fleming and Rishel [14, Theorem III.4.1] and
  Cesari [12, Chapter 9], weak convergence of minimizing/maximizing controls preserves the ODE
  constraint only when $f(x, u)$ is affine in $u$ (or when the augmented velocity-cost orientor is
  convex). Without control-affinity in $u$, chattering controls can converge weakly to an interior
  control whose trajectory differs from the limit of the state trajectories.
- **Verified counterexample**: `Papers.arxiv_2505_18209.prelim_existContr_counterexample`
  (`Papers/arxiv_2505_18209/ControlCounterexamples.lean`) sets $T = 1$, $\mathcal{U} = [-1, 1]$,
  $x_0 = (0, 0) \in \mathbb{R}^2$, smooth globally linearly bounded dynamics
  $f(x, u) = (u, u^2 / (1 + u^2))$, terminal payoff $\phi(x) = 0$, and smooth control-independent
  (hence concave in $u$) Lagrangian $L(t, x, u) = \arctan(x_2) - x_1^2 \le 1 \cdot (u^2)^{2/2} + 2$
  ($b_0 = 1 > 0$, $b_1 = 2 > 0$, $b_2 = 2 > 1$). Conditions (i)–(iv) hold globally, square-wave controls
  $u_k(t) \in \{-1, 1\}$ drive $J(u_k) \to \int_0^1 \arctan(t/2)\,dt$, and every admissible pair
  satisfies $J(u) < \int_0^1 \arctan(t/2)\,dt$, so the supremum is never attained.
- **Repaired formalization**: `Papers/arxiv_2505_18209/ControlExistence.lean` adds control-affinity
  $f(x, u) = F_0(x) + \sum_{k=1}^m u_k F_k(x)$ (which is satisfied by the COVID-19 system
  `\eqref{affine-funct}` in Section 3) and proves optimal control attainment for both convex
  minimization and concave maximization (`exists_optimalControl_controlAffine_min`,
  `exists_optimalControl_controlAffine_min_of_linearGrowth`,
  `exists_optimalControl_controlAffine_max`,
  `exists_optimalControl_controlAffine_max_of_linearGrowth`).

---

### 3. Control Upper Bound `uMax` vs. `[0, 1]^9` Positivity and Global Existence

- **Compiled location**: Section 3.1, controlled state system
  `\eqref{contsyst1}` and unit-cube admissible set $\mathcal{U}$ (`Optimal_Control_Max.tex`, lines
  381–410), together with Section 3.2, `\eqref{affine-funct}` and Theorem `\label{control1}`
  condition (ii) (`Optimal_Control_Max.tex`, lines 431–630).
- **Discrepancy**: Lines 400–403 define $\mathcal{U}$ with componentwise bounds $0 \le u_i(t) \le 1$
  for $i = 1, \dots, 9$, while `\eqref{contsyst1}` and `\eqref{affine-funct}` contain the combined
  factors $1 - u_1 + u_2 - u_3 - u_4 - u_5$ (multiplying infection out of $S$ into $E$),
  $1 - u_3 - u_4 - u_5$ (multiplying waning immunity $\tau_{r,s} R$), and $1 - u_7 - u_8$
  (multiplying transitions out of $I_s$). When $u \in [0, 1]^9$ has e.g. $u_3 = u_4 = u_5 = 1$,
  these factors become negative ($1 - u_3 - u_4 - u_5 = -2 < 0$), causing positive trajectories on
  the population simplex to cross $S = 0$ into $S < 0$, invalidating the $0 \le S, E, \dots, D \le N$
  bounds used in lines 501–628 to prove linear growth of the bilinear incidence term, and producing
  finite-time Riccati blowup.
- **Verified counterexamples**: In `Papers/arxiv_2505_18209/SimplexBlowup.lean`:
  - `Papers.arxiv_2505_18209.literal_box_inward_and_growth_failure` shows that on `[0, 1]^9`,
    `literalCovidField` fails boundary inwardness on `ODE.massSimplex (Fin 7) p.N` and fails global
    linear growth on $\mathbb{R}^7$.
  - `Papers.arxiv_2505_18209.literal_box_simplex_escape_and_blowup` exhibits strictly positive
    epidemiological parameters `blowupParams`, a strictly positive initial state
    `blowupInitialState` in `ODE.massSimplex (Fin 7) 1`, and the constant admissible control
    `blowupControl = ![0, 0, 1, 1, 1, 0, 0, 0, 0] ∈ [0, 1]^9` under which every continuous solution
    exits the nonnegative orthant before $t = 1/200$ and ceases to exist continuously before $t = 7$.
- **Repaired formalization**: Following lines 405–409 ($u \in [0, u_{\max}]^9$), `CovidParams` in
  `Papers/arxiv_2505_18209/Model.lean` imposes `0 ≤ uMax ≤ 1 / 4`, ensuring that
  $1 - u_1 + u_2 - u_3 - u_4 - u_5 \ge 0$, $1 - u_3 - u_4 - u_5 \ge 1/4 > 0$, $1 - u_6 \ge 3/4 > 0$,
  $1 - u_7 - u_8 \ge 1/2 > 0$, and $1 - u_9 \ge 3/4 > 0$ for all $u \in [0, u_{\max}]^9$. Under this
  bound, `covidField_inward` (`Model.lean`) and `covidTraj_mem_massSimplex` (`Adjoint.lean`) yield
  global existence, uniqueness, and simplex invariance on $[0, T]$ for every measurable control in
  `controlBox p.uMax`.

---

### 4. Feasibility Maximization (`J_3`): Convex Quadratic Integrand and Theorem `characTheoContr3`

- **Compiled location**: Section 3.4 (*"Feasibility Objective Function"*), equations
  `\eqref{objective3}` and `\eqref{optimiz3}` (`Optimal_Control_Max.tex`, lines 1133–1146), and
  Theorem `\label{characTheoContr3}` with `\eqref{characSyst}` and proof (`Optimal_Control_Max.tex`,
  lines 1165–1328).
- **Discrepancy**:
  1. *Existence under convex-quadratic maximization*: Equation `\eqref{objective3}` defines
     $J_3(u) = \int_0^T [\lambda_1 E + \lambda_2 I_a + \lambda_3 I_s + \lambda_4 H + \frac{1}{2}\sum_{i=1}^9 b_i u_i(t)^2] e^{-\sigma t}\,dt$
     with positive weights $b_i > 0$, and line 1146 states that existence of a maximizer
     $J_3(u^*) = \max_{u \in \mathcal{U}} J_3(u)$ follows analogously to Theorem `control1`. Because
     $+\frac{1}{2} b_i u_i^2 e^{-\sigma t}$ is strictly convex rather than concave in $u$,
     $\mathcal{L}_3$ is not concave in $u$ and $J_3$ is not weakly sequentially upper
     semicontinuous on $L^2([0, T]; [0, u_{\max}]^9)$.
  2. *Pontryagin maximization vs. unconstrained stationarity and `[0, uMax]` clipping*: In Theorem
     `characTheoContr3` and lines 1271–1327, the Hamiltonian $\mathcal{H}$ has positive quadratic
     Hessian $\frac{\partial^2 \mathcal{H}}{\partial u_i^2} = b_i e^{-\sigma t} > 0$, so solving
     $\frac{\partial \mathcal{H}}{\partial u_i} = 0$ yields the unconstrained global *minimizer*
     $\tilde{u}_i = e^{\sigma t}\omega_i^*$ of $u_i \mapsto \mathcal{H}$ rather than its maximizer
     on $[0, u_{\max}]$. In addition, lines 1290–1308 drop the factor $e^{\sigma t}$ from line 1286
     and write $u_i^* = \max\{\omega_i^*, u_{i_{\max}}\}$ (`u_{i_{max}}` if $\omega_i^* < u_{i_{\max}}$,
     $\omega_i^*$ if $u_{i_{\max}} \le \omega_i^*$), which exceeds $u_{\max}$ (leaving the
     admissible control set $[0, u_{\max}]$) whenever $\omega_i^* > u_{\max}$.
- **Verified counterexamples**: In `Papers/arxiv_2505_18209/FeasibilityCounterexamples.lean`:
  - `Papers.arxiv_2505_18209.not_concaveOn_feasibilityLagrangian` proves that for every
    $u_{\max} > 0$, `feasibilityLagrangian w t x` is not concave on `controlBox uMax`.
  - `Papers.arxiv_2505_18209.feasibility_not_weak_usc` constructs admissible $\{0, u_{\max}\}$
    square-wave controls converging weakly in $L^1([0, T])$ to $\bar{u} \equiv u_{\max}/2$ whose
    state trajectories converge uniformly on $[0, T]$ while $\lim_{n \to \infty} J_3(u_n) > J_3(\bar{u})$.
  - `Papers.arxiv_2505_18209.characTheoContr3_counterexample` exhibits strictly positive
    epidemiological parameters (`feasCounterParams`), a strictly positive initial simplex state
    (`feasCounterInitialState`), positive feasibility weights (`feasCounterWeights`), and horizon
    `feasCounterHorizon > 0` for which `feasibilityObj` attains its global maximum at an admissible
    control `uStar` (bang-bang a.e. by `charac_feasibilityOptimalControl`), while
    $\omega_1^*(t) > u_{\max}$ on a nonempty interval $[0, t_0] \subset [0, T]$ ($0 < t_0 < T$,
    violating admissibility of $\max\{\omega_1^*, u_{\max}\}$) and the formula in `\eqref{characSyst}`
    disagrees with `uStar` on a subset of $[0, T]$ of positive Lebesgue measure.
- **Repaired formalization**: `Papers/arxiv_2505_18209/FeasibilityControl.lean` proves:
  - `exists_optimal_feasibilityRelaxedControl` and `isMax_feasibilityObj_of_bangBang_relaxed`:
    global attainment for the concave-envelope relaxation `feasibilityRelaxedObj` (replacing $u_i^2$
    by $u_{\max} u_i$ on $[0, u_{\max}]$), which transfers directly to `feasibilityObj` whenever the
    relaxed maximizer is bang-bang;
  - `exists_optimal_feasibilityControl_of_large_weights`: unconditional global maximization of
    `feasibilityObj` by constant full effort $u^* \equiv u_{\max}$ whenever each $b_i$ exceeds the
    explicit bound `feasibilityLargeWeightThreshold`;
  - `isMinOn_feasibilityHamiltonian_stationaryPoint`: $\tilde{u}(t) = e^{\sigma t}\omega^*(t)$ is
    the global minimizer of $u \mapsto \mathcal{H}(t, x^*(t), u, \alpha(t))$ on $\mathbb{R}^9$; and
  - `charac_feasibilityOptimalControl`: any optimal control $u^*$ maximizing `feasibilityObj`
    satisfies the seven-component backward adjoint ODE `\eqref{adjointSyst1}` with $\alpha(T) = 0$,
    pointwise maximization of `feasibilityHamiltonian` over `controlBox p.uMax` almost everywhere on
    $[0, T]$, bang-bang saturation $u_k^*(t) \in \{0, u_{\max}\}$ almost everywhere (for
    $u_{\max} > 0$), and the exact threshold law $u_k^*(t) = u_{\max}$ almost everywhere where
    $e^{\sigma t}\omega_k^*(t) < u_{\max}/2$ and $u_k^*(t) = 0$ almost everywhere where
    $e^{\sigma t}\omega_k^*(t) > u_{\max}/2$.
