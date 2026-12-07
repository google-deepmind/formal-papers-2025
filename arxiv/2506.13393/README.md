# Using Model Predictive Control To Reduce Traffic Emissions on Urban Freeways

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, theorems, corollaries, and
optimal-control derivations from `arXiv:2506.13393v1`.

## Formalization Notes

### Source Paper Notes and Statement Discrepancies (`arXiv:2506.13393v1`)

- **Paper**: Alexander Hammerl, Ravi Seshadri, Thomas Kjær Rasmussen, and Otto Anker Nielsen,
  *Using Model Predictive Control To Reduce Traffic Emissions on Urban Freeways*,
  `arXiv:2506.13393v1` (`math.OC`, 2025), https://arxiv.org/abs/2506.13393.
- **Compiled TeX file**: `elsarticle-template-num.tex`.

### 1. Denominator Sign and Numerator Exponent in the BLN Gradient Bounds (Equations (28)–(29))

- **Location**: Section 4, Equation (28) (`elsarticle-template-num.tex`, line 533) and
  Equation (29) (`elsarticle-template-num.tex`, line 538), compared with Equation (30)
  (`elsarticle-template-num.tex`, line 637).
- **Statement in compiled TeX**:
  From the finite-acceleration segment travel time
  $$\tau_f(t) = \frac{v_{\mathrm{VSL}}(t) - v(t)}{A_0} +
    \frac{l - \dfrac{v_{\mathrm{VSL}}^2(t) - v^2(t)}{2 A_0}}{v_{\mathrm{VSL}}(t)}
    = \frac{l}{v_{\mathrm{VSL}}(t)} +
      \frac{\bigl(v_{\mathrm{VSL}}(t) - v(t)\bigr)^2}{2 A_0\,v_{\mathrm{VSL}}(t)}$$
  for $v_{\mathrm{VSL}}(t) > v(t)$, the Bardos-Leroux-Nédélec (BLN) no-overtaking condition
  $1 + \frac{d\tau_f}{dt}(t) \ge 0$ is written in Equation (28) (line 533) as
  $$v'_{\mathrm{VSL}}(t) \le
    \frac{1 - \dfrac{v_{\mathrm{VSL}}(t) - v(t)}{A_0\,v_{\mathrm{VSL}}(t)}\,v'(t)}
         {\dfrac{v_{\mathrm{VSL}}^2(t) - v^2(t) - 2 A_0 l}{2 A_0\,v_{\mathrm{VSL}}^2(t)}},$$
  and its zero-$v'(t)$ upper-bound specialization is written in Equation (29) (line 538) as
  $$v'_{\mathrm{VSL}}(t) \le
    \frac{2 A_0\,v_{\mathrm{VSL}}(t)}{2 A_0 l - \bigl(v_{\mathrm{VSL}}^2(t) - v^2(t)\bigr)},$$
  whereas in the optimal control program Equation (30) (line 637) the same
  path constraint is written with numerator $2 A_0\,v(t)^2$:
  $$a(t) \le h\bigl(v(t)\bigr) :=
    \frac{2 A_0\,v(t)^2}{2 A_0 L - \bigl[v(t)^2 - u_0(t)^2\bigr]}.$$
- **Analysis and formalization**:
  Differentiating $\tau_f(t)$ with respect to $t$ yields
  $$\frac{d\tau_f}{dt}(t) =
    \frac{v_{\mathrm{VSL}}(t)^2 - v(t)^2 - 2 A_0 l}{2 A_0\,v_{\mathrm{VSL}}(t)^2}\,
      v'_{\mathrm{VSL}}(t)
    - \frac{v_{\mathrm{VSL}}(t) - v(t)}{A_0\,v_{\mathrm{VSL}}(t)}\,v'(t).$$
  In the physical regime where vehicles complete acceleration within the corridor of length $l$
  ($\frac{v_{\mathrm{VSL}}(t)^2 - v(t)^2}{2 A_0} < l$, so
  $2 A_0 l - (v_{\mathrm{VSL}}(t)^2 - v(t)^2) > 0$), the coefficient of $v'_{\mathrm{VSL}}(t)$ in
  $\frac{d\tau_f}{dt}(t)$ is negative. Solving $1 + \frac{d\tau_f}{dt}(t) \ge 0$ for
  $v'_{\mathrm{VSL}}(t)$ therefore flips the denominator sign to
  $2 A_0 l - (v_{\mathrm{VSL}}(t)^2 - v(t)^2) > 0$:
  $$v'_{\mathrm{VSL}}(t) \le
    \frac{1 - \dfrac{v_{\mathrm{VSL}}(t) - v(t)}{A_0\,v_{\mathrm{VSL}}(t)}\,v'(t)}
         {\dfrac{2 A_0 l - \bigl(v_{\mathrm{VSL}}^2(t) - v^2(t)\bigr)}
                {2 A_0\,v_{\mathrm{VSL}}^2(t)}}.$$
  When $v'(t) = 0$, this expression reduces directly to Equation (30) (line 637),
  $$h\bigl(v_{\mathrm{VSL}}(t)\bigr) =
    \frac{2 A_0\,v_{\mathrm{VSL}}(t)^2}
         {2 A_0 l - \bigl(v_{\mathrm{VSL}}(t)^2 - v(t)^2\bigr)},$$
  confirming that Equation (28) left the denominator sign unflipped and Equation (29) omitted the
  exponent $2$ on $v_{\mathrm{VSL}}(t)$ in the numerator.
- **Lean declarations**:
  - Exact derivative and equivalence:
    `Papers.arxiv_2506_13393.hasDerivAt_corridorTravelTime_of_gt`,
    `Papers.arxiv_2506_13393.one_add_deriv_corridorTravelTime_nonneg_iff`,
    `Papers.arxiv_2506_13393.blnGradientBoundRaw_zero_eq_blnGradientCap`
    (in `Papers/arxiv_2506_13393/OptimalControlMPC.lean`).
  - Counterexamples and relations to the printed formulas (28) and (29):
    `Papers.arxiv_2506_13393.blnGradientBoundRawPrinted_eq_neg`,
    `Papers.arxiv_2506_13393.blnGradientBoundRawPrinted_counterexample`,
    `Papers.arxiv_2506_13393.blnGradientCap_eq_mul_ApproxPrinted`,
    `Papers.arxiv_2506_13393.blnGradientBoundApproxPrinted_ne_blnGradientCap`
    (in `Papers/arxiv_2506_13393/OptimalControlMPC.lean`).

### 2. Boundary-Arc Sign in the Euler Variational Inequality (Section 4, item (iii))

- **Location**: Section 4, item (iii) (`elsarticle-template-num.tex`, lines 680–706).
- **Statement in compiled TeX**:
  After stating the Euler variational inequality
  $$\left.\frac{\partial \widetilde{H}}{\partial a}\right|_{a = \dot{v}^*(t)}
    \bigl(w - \dot{v}^*(t)\bigr) \ge 0, \qquad \forall\, w \le h\bigl(x(t), v^*(t)\bigr),$$
  line 703 states that this reduces to a boundary arc $\dot{v}^*(t) = h(x(t), v^*(t))$
  "whenever $\partial_a \widetilde{H} > 0$".
- **Analysis and formalization**:
  Testing the variational inequality at $w = \dot{v}^*(t) - 1 \le h(x(t), v^*(t))$ yields
  $-\partial_a \widetilde{H} \ge 0$, i.e., $\partial_a \widetilde{H} \le 0$. Thus
  $\partial_a \widetilde{H} > 0$ is incompatible with the variational inequality for every
  $a^* \le h$, and the active boundary-arc regime is $\partial_a \widetilde{H} < 0$.
- **Lean declarations**:
  - Disproof of the printed positive-derivative regime and repaired boundary-arc statement:
    `Papers.arxiv_2506_13393.dHda_nonpos_of_satisfiesEulerVariationalInequality`,
    `Papers.arxiv_2506_13393.not_satisfiesEulerVariationalInequality_of_pos`,
    `Papers.arxiv_2506_13393.eq_cap_of_satisfiesEulerVariationalInequality_of_neg`
    (in `Papers/arxiv_2506_13393/OptimalControlMPC.lean`).

### 3. Minor Typographic Note in Equation (8)

- **Location**: Section 2, Equation (8) (`elsarticle-template-num.tex`, line 200).
- **Note**: Immediately after defining convective vehicle acceleration on line 187 as
  $\frac{dv}{dt} = \frac{\partial v}{\partial t} + v \cdot \frac{\partial v}{\partial x}$, the
  BA-phase branch of Equation (8) on line 200 prints
  $\frac{\partial v}{\partial x} + v \frac{\partial v}{\partial x} = A(v)$ in place of
  $\frac{\partial v}{\partial t} + v \frac{\partial v}{\partial x} = A(v)$ (which is also used in
  the conservation system Equation (9) on lines 206–214). On any spatially uniform
  accelerating flow $v(x, t) = v_0 + A_0 t$ ($A_0 > 0$), the true convective acceleration equals
  $A_0$, whereas the printed expression vanishes identically.
- **Lean declarations**:
  - Amended definitions and material-derivative chain rule:
    `Papers.arxiv_2506_13393.convectiveAccel`, `Papers.arxiv_2506_13393.IsInBAPhase`
    (in `Papers/arxiv_2506_13393/Defs.lean`), and
    `Papers.arxiv_2506_13393.hasDerivAt_velocity_along_trajectory`
    (in `Papers/arxiv_2506_13393/TrafficFlowModel.lean`).
  - Counterexample to the printed Equation (8) BA-phase left-hand side:
    `Papers.arxiv_2506_13393.printedBAPhase_eq8_counterexample`
    (in `Papers/arxiv_2506_13393/TrafficFlowModel.lean`).

## Source & Attribution

- **Title**: *Using Model Predictive Control To Reduce Traffic Emissions on Urban Freeways*
- **Author(s)**: Alexander Hammerl, Ravi Seshadri, Thomas Kjær Rasmussen, Otto Anker Nielsen
- **Copyright**: Copyright © 2025 Alexander Hammerl, Ravi Seshadri, Thomas Kjær Rasmussen, Otto Anker Nielsen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.13393 (`arXiv:2506.13393v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) above are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, theorems, corollaries, and analytical derivations from
Sections 2–5 of `arXiv:2506.13393v1` are formalized inside `namespace Papers.arxiv_2506_13393`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2**: Integral and differential conservation of vehicles
  (Equations (1)–(2)), Lighthill-Whitham-Richards (LWR) quasilinear transport equivalence
  (Equations (3)–(4)), Lebacque demand-supply entropy flux and its agreement with the Godunov flux
  for unimodal fundamental diagrams (Equations (5)–(7)), convective acceleration along vehicle
  trajectories and the two-phase equilibrium/bounded-acceleration characterization (Equation (8)),
  the BA-phase hyperbolic conservation law with relaxation, its upper-triangular Jacobian matrix
  $D\Phi(U) = \begin{pmatrix} V & K \\ 0 & V \end{pmatrix}$, characteristic polynomial
  $(\lambda - V)^2$, and characteristic speeds $\lambda_1(U) = \lambda_2(U) = V$ (Equation (9)),
  virtual leader-follower spacing, headway speed-difference, density, and flow (Equation (10)),
  Taylor expansions for $\Delta v_{H,\tau}$, $\Delta x_\tau$, and $k_\tau$ (Lemma 1, Equations
  (11)–(13)), the parametric derivative formula $\frac{dq_\tau}{dk_\tau}$ (Lemma 2, Equations
  (14)–(17)), linearity of the vehicle trajectory in the $(k, q)$ phase plane with slope
  $-x_0'(t)$ (Theorem 1), backward acceleration wave speed
  non-positivity, stationary detector flow across an EQ-to-BA phase transition (Theorem 2),
  and the stationary detector $(k, q)$-plane straight line with slope $-r$ (Corollary 1).
- **Section 3**: Upstream point-queue boundary inflow rule, supply and
  empty-queue non-negativity bounds, and integral mass conservation (Equations (22)–(23)), and
  strict positivity of the COPERT V Tier 3 Euro 5 petrol passenger car denominator quadratics and
  hot-exhaust emission factors $E_{\mathrm{CO}}(v)$, $E_{\mathrm{NO}_x}(v)$, and
  $E_{\mathrm{HC}}(v)$ over the physical speed range $v \in [10, 130]\,\text{km/h}$ (Equations
  (24)–(26)).
- **Section 4**: Triangular fundamental diagram intersection and
  monotonicity of the VSL capacity branch $q_{\mathrm{cap}}(v) = k_j \frac{v w}{v + w}$,
  positivity of the weighted per-vehicle running cost $C(\tau)$ (Equation (27)),
  derivation of the Bardos-Leroux-Nédélec (BLN) no-overtaking
  speed-limit gradient bound from $1 + \frac{d\tau_f}{dt} \ge 0$ (Equations (28)–(30),
  with documented counterexamples in [Formalization Notes](#formalization-notes) for the printed
  denominator sign in Equation (28) and linear numerator exponent in Equation (29)),
  constant-acceleration BA kinematics
  $v(D) = \sqrt{v_c^2 + 2 A_0 D}$ and exact differentiation of the closed-form detector flow,
  density, and FIFO virtual waiting-time ODEs in Equation (30),
  equivalence of the Pontryagin-Gamkrelidze normal-cone Euler variational inequality and
  complementarity conditions on $(-\infty, h(x, v)]$ (Equation (32)) via `Optimization.normalCone`
  together with the boundary-arc and interior-arc reductions (including the printed sign
  discrepancy in Section 4, item (iii), logged in [Formalization Notes](#formalization-notes)),
  and receding-horizon MPC sampling schedule properties (Algorithm 1).
- **Section 5**: Continuity, non-negativity, peak value, and compact
  support of the piecewise-linear Interstate I-880 N corridor demand profile $d(t)$, relative
  regret sign characterization, and joint intended-domain non-vacuity of the corridor,
  fundamental-diagram, emission, running-cost, and BLN gradient-cap hypotheses on the I-880 N
  benchmark parameters. Empirical multiple-shooting simulation plots and Monte Carlo ANOVA summary
  tables (Tables 1–3, Figures 3–6) are numerical experiments rather than mathematical theorems.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2506_13393/Defs.lean` | Core definitions and `@[simp]` evaluation lemmas for Sections 2–5 |
| `Papers/arxiv_2506_13393/TrafficFlowModel.lean` | Proofs for Section 2: conservation laws, Lebacque/Godunov flux, BA Jacobian & eigenvalues, Lemma 1, Lemma 2, Theorem 1, Theorem 2, and Corollary 1 |
| `Papers/arxiv_2506_13393/OptimalControlMPC.lean` | Proofs for Sections 3–5: point-queue dynamics, COPERT V Euro 5 emission positivity, triangular FD & VSL capacity branch, BLN gradient cap & formalization notes counterexamples, constant-acceleration and FIFO state ODEs, Pontryagin-Gamkrelidze normal-cone optimality, MPC schedule, and I-880 N non-vacuity |
| `Papers/arxiv_2506_13393.lean` | Root umbrella module re-exporting all submodules |
