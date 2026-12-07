# Conflict-Free Flight Scheduling Using Strategic Demand Capacity Balancing for Urban Air Mobility Operations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical models, kinematic derivations, constrained optimization
problem, sequential Pairwise Conflict Avoidance (PCA) scheduling algorithm, and flight-order
permutation optimization from `arXiv:2511.11854v1`.

## Formalization Notes

# Statement & Pseudocode Notes (`arXiv:2511.11854v1`)

This file records three statement and pseudocode discrepancies encountered while formalizing
Vahid Hemmati, Yonas Ayalew, Ahmad Mohammadi, Reza Ahmari, Parham Kebria, Abdollah Homaifar, and
Mehrdad Saif, *"Conflict-Free Flight Scheduling Using Strategic Demand Capacity Balancing for Urban
Air Mobility Operations"*, `arXiv:2511.11854v1` (`root.tex`). For each item, the Lean modules
provide both a concrete counterexample on intended-domain planar flight trajectories satisfying all
Section III.C simulation assumptions (`[0, 20] × [0, 20]` boundary vertiports, speeds in
`[0.66, 1.89]` m/s, mission travel durations in `[15, 30]` s, buffer radius $h = 1.5$ m, and
intersecting nominal trajectories) and the corresponding amended statement.

---

## Source & Attribution

- **Title**: *Conflict-Free Flight Scheduling Using Strategic Demand Capacity Balancing for Urban Air Mobility Operations*
- **Author(s)**: Vahid Hemmati, Yonas Ayalew, Ahmad Mohammadi, Reza Ahmari, Parham Kebria, Abdollah Homaifar, Mehrdad Saif
- **Copyright**: Copyright © 2025 Vahid Hemmati, Yonas Ayalew, Ahmad Mohammadi, Reza Ahmari, Parham Kebria, Abdollah Homaifar, Mehrdad Saif (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.11854 (`arXiv:2511.11854v1`); arXiv cs.MA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical content**: Covers all mathematical definitions, equations, kinematic derivations, optimization formulations, and algorithmic properties of Section III (Methodology: Subsection III.A Pairwise Conflict Avoidance kinematics, calculus, forward-time characterization, quadratic separation structure, quadratic-formula roots, collinear-velocity degeneracy, exact center collision, antipodal tangential buffer passage, and departure-order reversal; Subsection III.B multi-agent conflict-free scheduling objective, zero-departure anchoring of global minimizers, and Algorithm 1 sequential interval elimination; Subsection III.C total and average delay performance metrics) together with the mathematical elements of Section IV ($N!$ flight-ordering combinatorics, sum-of-squared-residuals metric, adjacent-swap invariance explaining ties across distinct departure orders, and concrete intended-domain multi-agent benchmarks on $[0, 20]^2$).
- **Numerical simulation outputs**: The randomized Monte Carlo delay histograms, distribution-fitting residual tables, and Greater Atlanta case-study plots in Section IV (Figures 4–6 and Tables I–IV) are numerical simulation experiments rather than formal mathematical claims.

## Section-to-Module Mapping

| Source section (`arXiv:2511.11854v1`) | Lean module | Key formalized content |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2511_11854.lean` | Re-exports all modules of `Papers.arxiv_2511_11854`. |
| Section III.A (Figs. 1–2, Eqs. (1)–(7)); Section III.C (tangential & reversal properties) | `Papers/arxiv_2511_11854/PairwiseConflictAvoidance.lean` | Constant-velocity flight carrier `Flight` on real inner-product spaces and `EuclideanSpace ℝ (Fin 2)` (`Airspace2D`); relative position and squared-norm expansion (`norm_relPosition_sq`); derivative and global minimum at `closestApproachTime` (`deriv_norm_relPosition_sq_eq_zero_iff`, `csInf_range_norm_relPosition_sq`); complete forward-time characterization (`isForwardConflictFree_iff_minSeparationSq_or_relStartPos`); repaired minimum squared separation `minSeparationSq`, quadratic expansion and discriminant/quadratic-formula equivalence (`pcaQuad_discriminant_eq`, `pcaRootLower_eq_quadratic_formula`, `pcaRootUpper_eq_quadratic_formula`), and collinear-velocity degeneracy (`minSeparationSq_of_cross2D_eq_zero`); open conflict interval `pcaConflictInterval`, exact center collision (`relPosition_pcaCenterDelay_closestApproachTime_eq_zero`), antipodal tangential buffer passage (`tangential_passage_at_pcaRoots`, `relPosition_closestApproachTime_pcaRootUpper_eq_neg_pcaRootLower`), and order-reversal symmetry (`isPairwiseConflictFree_swap_iff_neg`). |
| Section III.B (Eq. (8), Algorithm 1); Section III.C (Eq. (9)); Section IV.A (Table I SSR) | `Papers/arxiv_2511_11854/MultiAgentScheduling.lean` | Global-clock multi-agent separation `IsMultiAgentConflictFree` and equivalence with pairwise PCA delays; `totalDelay`, `averageDelay`, and `sumSquaredResiduals`; compactness of `feasibleSchedules`, existence of global delay minimizers (`exists_isLeast_totalDelay_feasibleSchedules`), and zero-departure anchoring (`exists_eq_zero_of_isLeast_totalDelay_feasibleSchedules`); sequential PCA elimination `pcaMultiAgentSchedule` via `agentFeasibleHorizon`, boundary and tangential characterization (`csInf_agentFeasibleHorizon_eq_zero_or_exists_upper`, `pcaMultiAgentSchedule_eq_zero_or_tangential`), explicit `sufficientHorizon` bound, global feasibility (`pcaMultiAgentSchedule_mem_feasibleSchedules`), stepwise `IsLeast` optimality (`isLeast_pcaMultiAgentSchedule_step`), and literal un-reset Algorithm 1 recursion (`printedAlg1Schedule`). |
| Section III.B (Fig. 3); Section IV.A–B ($N!$ flight orders, tie-breaking, multi-agent benchmark) | `Papers/arxiv_2511_11854/SequenceOptimization.lean` | Cardinality `card_flightOrders` ($N!$, specialized to $4! = 24$ and $7! = 5040$); permutation invariance `sufficientHorizon_comp_perm`; permuted schedules `pcaScheduleForOrder` and optimal order existence `exists_optimal_flightOrder`; exact global optimality of $2!$ permutation search over all nonnegative conflict-free two-agent schedules (`isLeast_twoAgent_pcaScheduleForOrder`); adjacent-swap schedule invariance `pcaScheduleForOrder_swap_eq_of_notMem`; and four-agent $[0, 20]^2$ benchmark `benchmark4Flights`. |

## Source Statement Notes

Three minor sign and pseudocode discrepancies in `arXiv:2511.11854v1` (the `+` vs `-` sign in printed Equations (6)–(7), the $+t_i^d$ vs elapsed-time $\tau - t_i^d$ sign in printed Equation (8), and per-agent vs persistent horizon initialization in printed Algorithm 1) are documented with compiling intended-domain counterexamples and amended statements in `## Formalization Notes`.

## 1. Sign in Minimum-Separation Equations (6) and (7)

- **Compiled source location (`arXiv:2511.11854v1`)**: `root.tex`, Section III.A, Equation (6)
  (`\label{eqn:eq006}`, line 220) and Equation (7) (`\label{eqn:eq007}`, lines 232–233).
- **Note**: Equation (4) (`\label{eqn:eq004}`, lines 189–192) expands the squared relative
  distance as
  $$\|\vec{R}(t)\|^2 = \|\vec{U}\|^2 t^2 + 2(\vec{U}\cdot\vec{P})t + \|\vec{P}\|^2,$$
  and Equation (5) (`\label{eqn:eq005}`, lines 206–214) sets $\frac{\partial \|\vec{R}(t)\|^2}{\partial t}\big|_{t = t_{\min}} = 0$
  and $\min_t \|\vec{R}(t)\|^2 = \|\vec{R}(t_{\min})\|^2 = h^2$. Solving $2\|\vec{U}\|^2 t_{\min} + 2(\vec{U}\cdot\vec{P}) = 0$
  for $\vec{U} \neq \vec{0}$ yields $t_{\min} = -(\vec{U}\cdot\vec{P})/\|\vec{U}\|^2$. Substituting
  $t_{\min}$ into Equation (4) gives
  $$\|\vec{R}(t_{\min})\|^2 = \frac{(\vec{U}\cdot\vec{P})^2}{\|\vec{U}\|^2} - \frac{2(\vec{U}\cdot\vec{P})^2}{\|\vec{U}\|^2} + \|\vec{P}\|^2 = \|\vec{P}\|^2 - \frac{(\vec{U}\cdot\vec{P})^2}{\|\vec{U}\|^2},$$
  whereas printed Equations (6) and (7) write a `+` sign:
  $$\frac{(\vec{U}\cdot\vec{P})^2}{\|\vec{U}\|^2} + \|\vec{P}\|^2 = h^2.$$
  Because $\frac{(\vec{U}\cdot\vec{P})^2}{\|\vec{U}\|^2} \ge 0$, the printed left-hand side is bounded below by $\|\vec{P}\|^2$ rather than measuring the orthogonal separation $\|\vec{P}\|^2 - (\vec{U}\cdot\vec{P})^2/\|\vec{U}\|^2$.
- **Counterexample in Lean**: `Papers.arxiv_2511_11854.errataFlightA` (`vec2 0 10` to `vec2 20 10`
  at velocity `vec2 (4 / 5) 0`, speed $0.8 \in [0.66, 1.89]$ m/s, duration $25 \in [15, 30]$ s) and
  `Papers.arxiv_2511_11854.errataFlightB` (`vec2 10 0` to `vec2 10 20` at velocity
  `vec2 0 (5 / 4)`, speed $1.25 \in [0.66, 1.89]$ m/s, duration $16 \in [15, 30]$ s) with
  `errataBufferH = 3 / 2` in `PairwiseConflictAvoidance.lean`:
  - `errataFlightA_boundary_and_duration`, `errataFlightB_boundary_and_duration`,
    `norm_errataFlightA_velocity`, `norm_errataFlightB_velocity`, and
    `errataFlights_nominal_intersection` verify all standing simulation assumptions; at delay
    $t_d = 9/2$, the two flights collide at $(10, 10)$ at $t = 8$
    (`relPosition_errataFlights_collision`, `not_isPairwiseConflictFree_errataFlights_collision`).
  - `printedEq006LHS_gt_sq_errataFlights` and `printedEq007_no_solution_errataFlights` prove that
    the printed `+` expression satisfies `printedEq006LHS ≥ 100 > (3 / 2) ^ 2` for every
    $t_d \in \mathbb{R}$, so printed Equation (7) has no real roots despite the collision at
    $t_d = 9/2$.
- **Amended statement in Lean**: `minSeparationSq`, `norm_relPosition_closestApproachTime_sq`,
  `minSeparationSq_expanded`, `isPairwiseConflictFree_iff_minSeparationSq`, and
  `minSeparationSq_eq_sq_iff_pcaRoots` in `PairwiseConflictAvoidance.lean` (with positive roots on
  the benchmark pair verified in `pcaRootLower_errataFlights_pos` and
  `pcaRootUpper_errataFlights_pos`).

---

## 2. Elapsed-Time Sign in Multi-Agent Separation Objective (Equation (8))

- **Compiled source location (`arXiv:2511.11854v1`)**: `root.tex`, Section III.B, prose line 258
  and Equation (8) (`\label{eqn:eq008}`, line 262).
- **Note**: In Section III.A (lines 146, 161, 172), when flight $A$ departs at time $0$ and
  flight $B$ departs after delay $t_d$, their separation at elapsed time $t$ after $B$'s departure
  (global clock time $\tau = t + t_d$) is $\|\vec{P}_A(t + t_d) - \vec{P}_B(t)\| = \|\vec{P}_A(\tau - 0) - \vec{P}_B(\tau - t_d)\| \ge h$:
  delaying flight $i$'s departure by $t_i^d$ evaluates its trajectory at elapsed flight time
  $\tau - t_i^d$. In Section III.B (lines 258 and 262), however, the multi-agent separation
  constraint is written with $+t_i^d$ and $+t_j^d$:
  $$\|\vec{P}_{F_i}(t + t_i^d) - \vec{P}_{F_j}(t + t_j^d)\| \ge h.$$
  For $N = 2$ with $t_A^d = 0$ and $t_B^d = t_d$, this evaluates to $\|\vec{P}_A(t) - \vec{P}_B(t + t_d)\| \ge h$,
  which corresponds to relative delay $t_A^d - t_B^d = -t_d$ rather than $t_B^d - t_A^d = +t_d$.
- **Counterexample in Lean**: On `![errataFlightA, errataFlightB]` with `errataBufferH = 3 / 2` in
  `MultiAgentScheduling.lean`:
  - Under departure schedule `![0, 9 / 2]`, both flights occupy `vec2 10 10` simultaneously at
    global clock time $\tau = 25 / 2$ (`errataSchedule_colliding_at_clock`,
    `not_isMultiAgentConflictFree_errataSchedule_colliding`), yet `PrintedEq008Condition` holds for
    all $t \in \mathbb{R}$ (`printedEq008Condition_errataSchedule_colliding`).
  - Conversely, the conflict-free schedule `![9 / 2, 0]` satisfies `IsMultiAgentConflictFree`
    (`isMultiAgentConflictFree_errataSchedule_safe`) while failing `PrintedEq008Condition`
    (`not_printedEq008Condition_errataSchedule_safe`).
- **Amended statement in Lean**: `IsMultiAgentConflictFree` (defined via elapsed flight times
  $\tau - T_i$), `isMultiAgentConflictFree_iff_pairwise`, `isMultiAgentConflictFree_two_zero_iff`,
  `feasibleSchedules`, and `exists_isLeast_totalDelay_feasibleSchedules` in
  `MultiAgentScheduling.lean`.

---

## 3. Per-Agent Horizon Initialization in Algorithm 1

- **Compiled source location (`arXiv:2511.11854v1`)**: `root.tex`, Section III.B, Algorithm 1
  (`\label{algorithm:1}`, lines 289–296), compared with lines 275–276 and Table IV
  (`\label{table04}`, lines 508–509).
- **Note**: The prose specification of Algorithm 1 (lines 275–276) states that at each
  agent's turn, the procedure considers the available total time span and eliminates only those time
  spans that conflict with agents already scheduled (consistent with Table IV, where Flight 02 and
  Flight 01 both receive departure time $5.2$ min after Flight 03 departs at $0.0$ min). In the
  pseudocode block of Algorithm 1, however, line 3 initializes $H \leftarrow [0, t_{\mathrm{final}}]$
  once outside the outer `for agent_j in F` loop; mutating a single persistent set $H$ across outer
  iterations retains conflict intervals deleted for earlier agents even when they do not conflict
  with later agents, and can empty $H$ despite feasible conflict-free departure times existing in
  $[0, t_{\mathrm{final}}]$.
- **Counterexample in Lean**: `Papers.arxiv_2511_11854.errata3Flights` in
  `MultiAgentScheduling.lean` defines three planar flights on $[0, 20]^2$ with mission durations
  $25\,\mathrm{s}$, $16\,\mathrm{s}$, and $16\,\mathrm{s}$ satisfying all simulation and interior
  trajectory-intersection hypotheses (`errata3Flights_intended_domain`) at $h = 3/2$ and valid
  mission-completion horizon $t_{\mathrm{final}} = 30$:
  - Resetting the candidate horizon per agent (`agentFeasibleHorizon`, `pcaMultiAgentSchedule`)
    assigns the third flight departure time $0$ (`pcaMultiAgentSchedule_errata3Flights_two`),
    completes all three scheduled missions within $[0, 30]$
    (`errata3Flights_scheduled_arrivals_le_thirty`), and produces a valid conflict-free schedule in
    `feasibleSchedules errata3Flights errataBufferH 30`
    (`pcaMultiAgentSchedule_errata3Flights_mem_feasibleSchedules`).
  - Without resetting $H$ across outer iterations (`persistentHorizon`, literal recursion
    `printedAlg1Schedule`), the first two scheduled times coincide with `pcaMultiAgentSchedule`
    (`printedAlg1Schedule_eq_pcaMultiAgentSchedule_zero`,
    `printedAlg1Schedule_eq_pcaMultiAgentSchedule_one`), and deleting the $(0, 1)$ and $(0, 2)$
    conflict intervals empties $H$ on $[0, 30]$ at the third agent
    (`persistentHorizon_errata3Flights_two_eq_empty`,
    `persistentHorizon_printedAlg1Schedule_errata3Flights_two_eq_empty`). For every overestimated
    horizon $t_{\mathrm{final}} \ge 30$, `persistentHorizon` excludes all times $\le 34$ despite
    $0$ being conflict-free (`persistentHorizon_errata3Flights_two_gt_thirtyFour`), and for every
    $t_{\mathrm{final}} \ge 36$ the literal un-reset schedule assigns $T_2 > 34$
    (`printedAlg1Schedule_errata3Flights_two_gt_thirtyFour`) and incurs more than $34\,\mathrm{s}$
    of unnecessary extra total delay
    (`totalDelay_pcaMultiAgentSchedule_add_thirtyFour_lt_printedAlg1Schedule`).
- **Amended statement in Lean**: `agentFeasibleHorizon`, `pcaMultiAgentSchedule`,
  `sufficientHorizon`, `pcaMultiAgentSchedule_mem_feasibleSchedules`,
  `isLeast_pcaMultiAgentSchedule_step`, and `pcaMultiAgentSchedule_eq_zero_or_tangential` in
  `MultiAgentScheduling.lean`.
