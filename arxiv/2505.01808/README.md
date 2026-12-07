# Integrated Optimization of Operations and Capacity Planning Under Uncertainty for Drayage Procurement in Container Logistics (`arXiv:2505.01808v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record verified mathematical discrepancies found in the compiled LaTeX source
`draft.tex` of Georgios Vassos, Richard Lusby, and Pierre Pinson,
*Integrated optimization of operations and capacity planning under uncertainty for drayage
procurement in container logistics* (`arXiv:2505.01808v1`), together with compiling Lean 4
counterexamples and amended theorems inside `namespace Papers.arxiv_2505_01808.DrayageProcurement`
(abbreviated `DrayageProcurement.*` below).

### 1. Non-Uniqueness of Optimal Capacities under Concave Objective (Section 4.2, line 434)

- **Source statement (`arXiv:2505.01808v1`, Section 4.2, line 434)**:
  After stating that Problem `\eqref{eq:strategic}` ($\max \{V_1^*(s_1, x) - v(x) : x \in \mathcal{X}\}$)
  is a concave maximization problem, the text concludes: *"Consequently, there exists a unique
  solution for selecting the optimal capacities from an initial state $s_1$ prior to the
  commencement of operations."*
- **Note**:
  Concavity of $x \mapsto V_1^*(s_1, x) - v(x)$ over a convex feasible set $\mathcal{X}$ implies
  that the set of maximizers is convex (and nonempty when $\mathcal{X}$ is compact and the
  objective is upper semicontinuous), but does not guarantee uniqueness. Moreover, under the
  paper's own portfolio-contract model (Section 3.1.2, line 283), spot-market carriers incur zero
  reservation premium ($v_t^k = 0$ for $k \in CO$). Consequently, increasing a spot carrier's
  reserved capacity above its active operational usage leaves both $V_1^*(s_1, x)$ and $v(x)$
  unchanged, producing infinitely many optimal capacity schedules—including in the paper's own
  4-period illustrative example (Section 5.2.2, Table 2).
- **Lean counterexamples**:
  - `DrayageProcurement.erratum_strategic_capacity_not_unique` (`CapacityOptimization.lean`):
    genuine 1-period, 1-lane, 2-carrier (strategic + zero-premium spot) instance on the compact
    convex box $[0, 10]^2$ satisfying all standing assumptions (`erratumUnusedSpotContract_standingAssumptions`),
    with two distinct globally optimal capacity vectors.
  - `DrayageProcurement.erratum_strategic_capacity_not_unique_pos_spot` (`CapacityOptimization.lean`):
    non-uniqueness when spot capacity is strictly utilized in the optimal operational plan.
  - `DrayageProcurement.illustrative_xStar_not_unique` (`IllustrativeExample.lean`):
    in the paper's own 4-period Table 2 instance, both Table 2's $x^*$ and the distinct schedule
    $x^{\mathrm{alt}}$ with spot capacities $(10, 10, 10, 10)$ attain the exact global minimum
    total cost $439.2$.
- **Amended statements**:
  - `DrayageProcurement.concaveOn_strategicCapacityObjective`,
    `DrayageProcurement.concaveOn_expectedStrategicCapacityObjective`,
    `DrayageProcurement.convex_argmax_strategicCapacityObjective`, and
    `DrayageProcurement.exists_max_of_upperSemicontinuousOn_compact` (`CapacityOptimization.lean`):
    the capacity objective is concave and its set of optimal capacities is convex (and nonempty on
    nonempty compact $\mathcal{X}$ under upper semicontinuity).
  - `DrayageProcurement.unique_optimalCapacity_of_strictConvexOn` and
    `DrayageProcurement.existsUnique_optimalCapacity_of_strictConvexOn` (`CapacityOptimization.lean`):
    uniqueness holds when the reservation cost $v$ is strictly convex on $\mathcal{X}$ (making the
    objective strictly concave).

### 2. Non-Monotonicity of Exit Holding and Backorder Cost (Section 4.1, line 311)

- **Source statement (`arXiv:2505.01808v1`, Section 4.1, line 311)**:
  The text states that at an exit point $j$, *"the holding and backorder cost, denoted by
  $h_{j,t} : \mathbb{R} \to \mathbb{R}^+$, is similarly a convex and non-decreasing function of
  $S_{j,t}$,"* and immediately gives the piecewise-linear specification
  $h_j(S_{j,t}) = CD_j S_{j,t}^+ + CB_j S_{j,t}^-$ with $CD_j > 0$, $CB_j > 0$,
  $S_{j,t}^+ = \max(S_{j,t}, 0)$, and $S_{j,t}^- = -\min(S_{j,t}, 0)$.
- **Note**:
  Because backorders correspond to negative exit states $S_{j,t} < 0$, the term $CB_j S_{j,t}^-$
  decreases with slope $-CB_j < 0$ on $(-\infty, 0]$. Hence $h_j$ is convex and nonnegative on
  $\mathbb{R}$, non-decreasing on $[0, \infty)$, and strictly decreasing on $(-\infty, 0]$; it is
  not non-decreasing on $\mathbb{R}$.
- **Lean counterexample**:
  - `DrayageProcurement.piecewiseExitHolding_not_monotone` (`DynamicsAndContracts.lean`):
    for any $CD_j \in \mathbb{R}$ and $CB_j > 0$, evaluating at $-1 \le 0$ gives
    $h_j(-1) = CB_j > 0 = h_j(0)$, disproving monotonicity on $\mathbb{R}$.
- **Amended statements**:
  - `DrayageProcurement.convexOn_piecewiseExitHolding` and
    `DrayageProcurement.piecewiseExitHolding_nonneg` (`DynamicsAndContracts.lean`):
    $h_j$ is convex and nonnegative on $\mathbb{R}$ for all $CD_j \ge 0$ and $CB_j \ge 0$.

### 3. Index Shift in Iterated Bellman Representation (Section 4.1.3, Eq. `\label{eq:backdp2}`, line 404; Section 5.2.3, line 566)

- **Source statement (`arXiv:2505.01808v1`, Eq. `\label{eq:backdp2}`, line 404; repeated line 566)**:
  Equation `\eqref{eq:dp}` (lines 341–342) initializes backward induction at the post-horizon
  terminal value $V_{\tau+1}$ and recurses for $t = \tau, \dots, 1$. Equation `\eqref{eq:backdp2}`
  rewrites this for a time-homogeneous Bellman operator as $V_{\tau - t} = B^t(V_\tau)$ (and line
  566 writes $V_{\tau - t} = \widetilde{B}_N^t(V_\tau)$ for $t = \tau, \dots, 1$).
- **Note**:
  Both indices are shifted by $-1$ relative to `\eqref{eq:dp}`: applying $B$ repeatedly $\tau$
  times to $V_\tau = B(V_{\tau+1})$ performs $\tau + 1$ Bellman backups instead of $\tau$, yielding
  a different value function from $V_1 = B^\tau(V_{\tau+1})$.
- **Lean counterexample**:
  - `DrayageProcurement.twoPeriodMDP_backdp2_shift_ne` (`DynamicProgramming.lean`):
    on the time-homogeneous 2-period MDP `twoPeriodMDP`, $B^2(V_2)(0) = 23/64 \ne 13/8 = V_1(0)$.
- **Amended statements**:
  - `DrayageProcurement.optimalValueRem_eq_iterate_bellmanStep` and
    `DrayageProcurement.optimalValue_eq_iterate_bellmanStep` (`DynamicProgramming.lean`):
    for every $0 \le k \le \tau$, $V_{\tau + 1 - k} = B^k(V_{\tau+1})$, and in particular
    $V_1 = B^\tau(V_{\tau+1})$.

### 4. Sign Typo in Terminal Backorder Negative Part (Section 5.2.1, line 475)

- **Source statement (`arXiv:2505.01808v1`, Section 5.2.1, line 475)**:
  The terminal value is written as $V_5(s_5) = -\alpha^\top (s_{1,5}, s_{2,5}^+, s_{2,5}^-)$ with
  $\alpha = (15, 12, 24)$, $s_\bullet^+ = \max(s_\bullet, 0)$, and $s_\bullet^- = \min(s_\bullet, 0)$
  (omitting the leading minus sign that appeared in Section 4.1, line 311).
- **Note**:
  With $s_{2,5}^- = \min(s_{2,5}, 0) \le 0$, the terminal value contributes $-24 \min(s_{2,5}, 0) \ge 0$,
  which rewards negative exit backorders instead of penalizing them. Using the intended convention
  $s_{2,5}^- = -\min(s_{2,5}, 0) \ge 0$ from line 311 reproduces the exact reported values in
  Section 5.2 (`557.22` rounded to `557.2`, and `439.2`).
- **Lean counterexample and verification**:
  - `DrayageProcurement.erratum_terminal_negPart_sign` (`IllustrativeExample.lean`):
    at $s_5 = (0, -10)$, the literal expression evaluates to $+240$, whereas the penalized terminal
    value $-h(s_5)$ with $s^- = -\min(s, 0)$ evaluates to $-240$.

### 5. Optimal Initial State for Table 1 Capacity Arrangement (Section 5.2.1, line 508 vs. line 497)

- **Source statement (`arXiv:2505.01808v1`, Section 5.2.1, line 508)**:
  Line 497 correctly states that for the Table 1 capacity arrangement $x^0$, *"At time points 1–3,
  the maximum value occurs with an entry state of 0 and exit states of 6 at time point 1 and 8 at
  time points 2 and 3."* However, line 508 states for the same Table 1 scenario:
  *"The system's optimal value for this scenario is attained at the initial state
  $s_1^* = \arg\max \{V_1^*(s_1, x) : s_1 \in \mathcal{S}\} = (0, 8)$."*
- **Note**:
  Under the Table 1 capacity arrangement $x^0 = ((4,3,2,4), (4,4,4,4))$ with $w_{1,2}^1 = 14.7$,
  the maximum operational value over all feasible initial states is $-537.5$ attained at $(0, 6)$
  (matching line 497), whereas every feasible operational plan starting at $(0, 8)$ incurs
  operational cost at least $584.2$ (value at most $-584.2$). The state $(0, 8)$ is the optimal
  initial state under the optimized Table 2 capacity arrangement $x^*$ (Section 5.2.2), where it
  attains total cost $439.2$, not under Table 1's $x^0$.
- **Lean counterexample and verification**:
  - `DrayageProcurement.illustrative_x0_op_witness_opCost`,
    `DrayageProcurement.illustrative_x0_op_opCost_ge`, and
    `DrayageProcurement.erratum_illustrative_init_state_ne_zero_eight` (`IllustrativeExample.lean`):
    under Table 1's $x^0$ with $w_{1,2}^1 = 14.7$, $(0, 6)$ achieves the global minimum operational
    cost $537.5$, while any feasible plan from $(0, 8)$ has operational cost at least $584.2 > 537.5$.

## Source & Attribution

- **Title**: Integrated optimization of operations and capacity planning under uncertainty for
  drayage procurement in container logistics
- **Author(s)**: Georgios Vassos, Richard Lusby, Pierre Pinson
- **Copyright**: Copyright © 2025 Georgios Vassos, Richard Lusby, Pierre Pinson (retained by the
  authors under the source paper license)
- **Source**: https://arxiv.org/abs/2505.01808 (`arXiv:2505.01808v1`, dated 2025-05-03)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: As provided in Section 5 of CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/legalcode), the licensed material is offered as-is
  and as-available without warranties of any kind.
- **Modifications / Adaptation Notice**: This Lean 4 formalization (including the umbrella file
  `Papers/arxiv_2505_01808.lean`, all submodules under `Papers/arxiv_2505_01808/`, this
  `README.md`) is an AI-generated formalization adapted from the source preprint
  `arXiv:2505.01808v1`, translating its mathematical definitions, dynamic programming framework,
  convexity/concavity results, cardinality/complexity formulas, and 4-period illustrative example
  into machine-checked Lean 4 proofs. No endorsement by or affiliation with the original authors
  or copyright holders is implied.

## Overview & Scope

This formalization models and verifies the mathematical content of `arXiv:2505.01808v1` in Lean 4
inside `namespace Papers.arxiv_2505_01808.DrayageProcurement` (abbreviated `DrayageProcurement.*`
in the table below) with standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero
`sorry`s:

- **Formalized**:
  - Multi-lane container drayage state dynamics, recursive exogenous history equivalence, total
    inventory conservation, Dirac transition kernels (discrete and measure-theoretic), portfolio
    contracts, linear reservation costs, and piecewise-linear holding/backorder costs (Sections
    3.1, 4.1, 4.2).
  - Finite-horizon finite-state Markov decision processes, stochastic and deterministic Markov
    policies, path-measure integration, Bellman optimality and backward induction, sup-norm
    contraction, exogenous transition collapse, and time-homogeneous Bellman iteration (Sections
    3.2, 4.1.1, 4.1.2, 4.1.3).
  - Exact state-space and scenario-space cardinality formulas and upper bounds, concrete numerical
    complexity checks, backward-induction/LP operation counts, and the quadratic capacity
    parameterization reducing dimension from $|\mathcal{K}|\tau$ to $3|\mathcal{K}|$ (Sections
    4.1.2, 5.2, 5.3).
  - Single-period carrier-lane allocation LP, compactness and attainment of optimal execution cost,
    capacity antitonicity, joint convexity in $(x, s, A)$, and the closed-form single-lane
    two-carrier merit-order solution (Section 4.1).
  - Measure-theoretic Bellman operator under perfect information, normalized sample-weight
    approximate Bellman operator, contraction and error bounds, exact recovery on full support
    enumeration, and scenario regret nonnegativity (Sections 4.1.3, 5.2.3).
  - Multistage continuous operational program, compactness and attainment of $V_1^*(s_1, x)$,
    direct proofs of concavity of $V_1^*(s_1, x) - v(x)$, expected-scenario strategic capacity
    objectives, initial-state-maximized objectives $V_1^*(x) - v(x)$, and quadratically
    parameterized objectives, together with convexity of the optimal capacity set, strict-convexity
    uniqueness repair, and standing-assumption-compliant non-uniqueness counterexamples (Sections
    4.2, 5.3).
  - Complete analytic verification of the 4-period illustrative example (Section 5.2, Tables 1–2),
    including exact global continuous optimality certificates for Table 1 ($557.22$, rounded to
    $557.2$, for $w^1 = 2.94$; $537.5$ for $w^1 = 14.7$) and Table 2 ($439.2$, cost-per-TEU
    $10.98$, relative cost reduction $21.18\% \approx 21.2\%$), proving conclusively that $439.2$
    is the global minimum over all nonnegative real capacity schedules and initial states.
- **Outside formal proof scope**:
  - Narrative synthetic random instance-generation prose (Section 5.1) and descriptive
    schematic/surface/evolution figures (Figures 1–4; image assets are not distributed in the
    preprint source).
  - Empirical computational experiments based on random sampling and numerical optimization in R
    (the 1,000,000-draw Monte Carlo quantile statistics in Table 3 and the 1,000-scenario L-BFGS-B
    density/regret plots in Figures 5–7).

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Results |
|:--- |:--- |:--- |
| Sections 3.1, 4.1, 4.2 | `Papers/arxiv_2505_01808/DynamicsAndContracts.lean` | `State`, `ExogHistory`, `historyEquivFun`, `nextState`, `totalInventory_nextState`, `nextState_convex_comb`, `PortfolioContract`, `convexOn_linearReservationCost`, `convexOn_standardHoldingCost`, `piecewiseExitHolding_not_monotone` |
| Sections 3.2, 4.1.1, 4.1.2, 4.1.3 | `Papers/arxiv_2505_01808/DynamicProgramming.lean` | `FiniteHorizonMDP`, `StochasticPolicy`, `DeterministicPolicy`, `sum_pathMeasureWeight_mul_trajectoryPayoff_eq_policyValue`, `bellmanStep`, `abs_bellmanStep_sub_le`, `policyValue_le_optimalValue`, `policyValue_optimalPolicy`, `optimalValueRem_eq_iterate_bellmanStep`, `sum_mul_exogenousTransition_eq`, `twoPeriodMDP_backdp2_shift_ne` |
| Sections 4.1.2, 5.2, 5.3 | `Papers/arxiv_2505_01808/CardinalityAndComplexity.lean` | `DiscreteStateSpace`, `card_discreteStateSpace`, `card_discreteStateSpace_uniform`, `ScenarioSpace`, `card_scenarioSpace`, `card_scenarioSpace_le`, numerical checks (`4 * 10^6`, `8 * 10^9`, `231`, `10^(12t)`, `18`, `104976`, `214358881`), `quadraticCapacityMap`, `quadraticCapacityMap_injective_of_three_le` |
| Section 4.1 (`\label{eq:imcostfst}`–`\label{eq:imcostlst}`) | `Papers/arxiv_2505_01808/ImmediateCost.lean` | `IsFeasibleAllocation`, `isCompact_feasibleAllocSupportSet`, `minExecutionCost_attained`, `minExecutionCost_antitone_cap`, `minExecutionCost_convex_comb`, `immediateCost_convex_comb`, `minExecutionCost_singleLane_twoCarriers` |
| Sections 4.1.3, 5.2.3 | `Papers/arxiv_2505_01808/ApproximateDP.lean` | `exactBellmanIntegral`, `exactBellmanIntegral_eq_bellmanStep_of_pmf`, `normalizedSampleWeight`, `approxBellmanOp`, `abs_approxBellmanOp_sub_le`, `approxBellmanOp_eq_exact_of_equiv`, `abs_exactBellman_sub_approxBellmanOp_le`, `scenarioRegret_nonneg` |
| Section 4.2 | `Papers/arxiv_2505_01808/MultistageProgram.lean` | `DrayageScenario`, `multistageStates`, `totalInventory_multistageStates`, `IsFeasibleMultistagePlan`, `isCompact_feasibleMultistageSupportSet`, `multistageOptimalValue`, `multistageOptimalValue_attained`, `multistageOptimalValue_mono_cap` |
| Sections 4.2, 5.3 | `Papers/arxiv_2505_01808/CapacityOptimization.lean` | `concaveOn_multistageOptimalValue`, `concaveOn_strategicCapacityObjective`, `concaveOn_expectedStrategicCapacityObjective`, `concaveOn_maxInitStateObjective`, `concaveOn_quadraticCapacityObjective`, `convex_argmax_strategicCapacityObjective`, `unique_optimalCapacity_of_strictConvexOn`, `erratum_strategic_capacity_not_unique`, `erratum_strategic_capacity_not_unique_pos_spot`, `concaveOn_sampleTwoPeriod_strategicCapacityObjective` |
| Section 5.2 | `Papers/arxiv_2505_01808/IllustrativeExample.lean` | `illustrative_x0_cap_witness_totalCost`, `illustrative_x0_cap_totalCost_ge`, `illustrative_x0_op_witness_opCost`, `illustrative_x0_op_opCost_ge`, `erratum_illustrative_init_state_ne_zero_eight`, `illustrative_xStar_witness_totalCost`, `illustrative_xStar_cost_per_teu`, `illustrative_cost_reduction_bounds`, `illustrative_xStar_globally_optimal`, `illustrative_xStar_not_unique`, `erratum_terminal_negPart_sign`, `illustrativeScenario`, `illustrative_strategicCapacityObjective_le`, `illustrative_maxInitStateObjective_le`, `illustrative_maxInitStateObjective_eq_opt` |
