# V\*: An Efficient Motion Planning Algorithm for Autonomous Vehicles (`arXiv:2508.06404v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical definitions, hexagonal waypoint
lattice geometry, search optimality and finite-horizon termination theorems, and continuous-time
Ackermann and kinematic bicycle steering dynamics from the preprint `arXiv:2508.06404v1`. All
declarations live inside `namespace Papers.arxiv_2508_06404` and reuse `EuclideanSpace ℝ (Fin 2)`,
`PaperLib.Optimization.HeuristicSearch.AStar` (`Quiver.astarRun`), and
`PaperLib.Geometry.Polygon.SignedArea` (`Polygon.signedArea`).

## Formalization Notes

The notes below record statement and proof discrepancies identified when formalizing `arXiv:2508.06404v1`
(`main.tex`) in Lean 4, together with the exact repairs and
counterexample theorems committed in `namespace Papers.arxiv_2508_06404`.

1. **Moving-obstacle safety-zone focal extension `s⁺` (`main.tex:328`, `333–335`, Fig. `safety` / `media/safetyZone.jpg`)**:
   - *Discrepancy*: Three different formulas appear across the methodology text, caption, and
     embedded figure for the forward focal extension $s^+$ of a moving obstacle's elliptical safety
     zone: the prose (`main.tex:328`) writes $s^+ = \frac{v_o}{2|b|}$, the caption (`main.tex:333–335`)
     describes $v_o$ divided by $b$, and the embedded diagram (`media/safetyZone.jpg`) displays the
     kinematic stopping distance $s^+ = \frac{v_o^2}{2|b|}$.
   - *Formalization*: Both expressions are defined explicitly in `Papers/arxiv_2508_06404/Defs.lean`
     as `safetyFocalExtensionLinear` ($v_o / (2|b|)$) and `safetyFocalExtensionKinematic`
     ($v_o^2 / (2|b|)$), proved distinct whenever $v_o \notin \{0, 1\}$ and $b \neq 0$
     (`safetyFocalExtensionLinear_ne_kinematic`), and both are shown to reduce to the static circular
     safety zone at $v_o = 0$ (`inEllipticalSafetyZone_stationary_linear_iff`,
     `inEllipticalSafetyZone_stationary_kinematic_iff`).

2. **Reversed steering-cone inequality in Algorithm `alg:generate_neighbours` (`main.tex:476`)**:
   - *Discrepancy*: Line 9 of Algorithm 2 (`main.tex:476`) writes the forward steering-cone filter as
     $(dx \cdot \cos\theta + dy \cdot \sin\theta) / \|\mathbf{p}\| \le \cos\delta_{\max}$, which
     admits vectors pointing *away* from the heading cone and rejects straight-ahead motion whenever
     $\delta_{\max} \in (0, \pi)$, since the unit dot product for straight-ahead motion is $1 > \cos\delta_{\max}$.
   - *Formalization*: In `Papers/arxiv_2508_06404/VStarSearch.lean`, the literal predicate
     `IsAdmissibleNeighbourTransitionLiteral` is formalized alongside a concrete refutation on the
     paper's benchmark parameters ($\delta_{\max} = \pi / 6$, step $\mathbf{p} = (1, 0)$, heading $0$)
     in `not_isAdmissibleNeighbourTransitionLiteral_straight_ahead`. The corrected forward-cone filter
     $\cos\delta_{\max} \le (dx \cdot \cos\theta + dy \cdot \sin\theta) / \|\mathbf{p}\|$ is
     formalized in `IsAdmissibleNeighbourTransition` and `IsGeneratedNeighbour`, verified on
     straight-ahead and turning steps (`isAdmissibleNeighbourTransition_straight_ahead`,
     `isGeneratedNeighbour_straight_ahead`, `isGeneratedNeighbour_turning`).

3. **Proposition `pr_distabce` (`main.tex:549–618`, Eqs. (3)–(13))**:
   - *Discrepancies*:
     - The proposition prose (`main.tex:549`) says *"moving a fixed distance $\varepsilon$ in a fixed direction"*
       without mentioning the angular increment $\theta$ appearing in the condition $\theta = \pi / 3$.
     - Equation (5) (`main.tex:570`) writes $(x_i, y_i) = \alpha_i \mathbf{u}_1 + \beta_i \mathbf{u}_2$,
       omitting the starting-point translation $(x_0, y_0)$.
     - Lines 554–572 assert for every $\theta \notin \pi\mathbb{Z}$ that the iterative sequence (3) lies
       in the two-generator integer lattice $\alpha_i \mathbf{u}_1 + \beta_i \mathbf{u}_2$. This holds
       at $\theta = \pi / 3$ (`exists_iterativeWaypoint_pi_div_three_eq_lattice`) because the step
       vectors are 6-periodic, but fails for general $\theta \notin \pi\mathbb{Z}$; for example, at
       $\theta = \pi / 4$ and $\varepsilon > 0$, step $i = 2$ has $y$-displacement
       $\varepsilon(1 + \sqrt{2}/2)$, forcing $\beta = 1 + \sqrt{2} \in \mathbb{Z}$, which contradicts
       irrationality of $\sqrt{2}$.
     - Line 585 writes $m_1, m_2 \in \mathbb{Z} / \{0\}$ (intended $\mathbb{Z}^2 \setminus \{(0, 0)\}$),
       which literally excludes $m_1 = 0$ and $m_2 = 0$ used in Cases 1 and 2 (`main.tex:595–605`), and
       the proof checks only $m_1, m_2 \in \{-1, 0, 1\}$ rather than all $(m_1, m_2) \in \mathbb{Z}^2 \setminus \{(0, 0)\}$.
   - *Formalization*: In `Papers/arxiv_2508_06404/HexagonalLattice.lean`, the $\theta = \pi / 4$
     counterexample is proved in `not_exists_iterativeWaypoint_pi_div_four_eq_lattice` (and at the
     origin in `not_exists_iterativeWaypoint_pi_div_four_eq_lattice_zero`), while the full proof of
     Proposition `pr_distabce` is repaired using the translated lattice `waypointLatticePoint` and the
     global quadratic-form bound $1 \le m_1^2 + m_1 m_2 + m_2^2$ for all
     $(m_1, m_2) \in \mathbb{Z}^2 \setminus \{(0, 0)\}$ (`one_le_int_hex_quadratic`,
     `le_dist_waypointLatticePoint_pi_div_three`,
     `csInf_dist_distinct_waypointLatticePoint_pi_div_three`).

4. **Proposition `pr_minNumber` (`main.tex:622–654`, Eqs. (14)–(15))**:
   - *Discrepancies*:
     - Equations (14)–(15) (`main.tex:643–646`) write
       $A_{\mathrm{hex}} = \frac{2\pi}{\theta}\|\mathbf{u}_1\|\|\mathbf{u}_2\|\sin\theta = \varepsilon^2 \sin(2\pi/3)\,6 = 3\sqrt{3}\varepsilon^2$,
       omitting the factor $1/2$ in each of the $2\pi / \theta$ triangular sectors around the center
       (so the exact area of the regular hexagon of side length $\varepsilon$ is $\frac{3\sqrt{3}}{2}\varepsilon^2$,
       and the intermediate angle written is $2\pi/3$ rather than $\pi/3$, though $\sin(2\pi/3) = \sin(\pi/3)$).
     - The literal proposition statement (*"The minimum number of nodes is generated to explore a given space when $\theta = \pi / 3$"*)
       is compared in Case 2 (`main.tex:637–653`) via strict decrease of $A_{\mathrm{hex}}(\theta)$ for
       $\theta > \pi/3$: for the square lattice ($\theta = \pi/2$), there are fewer branches per step
       ($4 < 6$) and a larger fundamental parallelogram area ($\varepsilon^2\sin(\pi/3) < \varepsilon^2\sin(\pi/2)$),
       so the uniqueness characterization of $\theta = \pi / 3$ holds specifically under the dual
       criterion of at most $6$ directional nodes while maintaining maximal unit-cell / convex-hull
       coverage area.
   - *Formalization*: Both `hexUnitCellArea` and the factor-$1/2$ corrected `hexConvexHullArea` are
     formalized in `Papers/arxiv_2508_06404/HexagonalLattice.lean`, linked to the exact canonical
     signed area `(hexUnitPolygon p₀ ε).signedArea` from `PaperLib.Geometry.Polygon.SignedArea`
     (`signedArea_hexUnitPolygon_eq_half_hexUnitCellArea`, `hexConvexHullArea_pi_div_three_eq_signedArea`),
     with uniqueness proved for both (`pi_div_three_optimal_angular_increment`,
     `pi_div_three_optimal_angular_increment_convexHull`) and the square-grid comparison proved in
     `hex_vs_square_branching_and_covolume`.

5. **Discrete time-step cardinality in Proposition `pr_terminate` (`main.tex:693–695`)**:
   - *Discrepancy*: The finite-state-space and stationary-action proofs write $|T| = T_{\max} / \tau$
     and list discrete times $t, t+\tau, t+2\tau, \ldots, T_{\max}$, omitting the integer floor and $+1$
     endpoint term when $T_{\max} \ge 0$ is discretized at step indices $0, 1, \ldots, \lfloor T_{\max}/\tau \rfloor$.
   - *Formalization*: `Papers/arxiv_2508_06404/VStarSearch.lean` defines `discreteTimeStepIndices`
     of exact cardinality $\lfloor T_{\max} / \tau \rfloor + 1$ and proves the horizon-explicit
     termination bounds `vstarStationaryStates_card_le`, `vstarStationaryStates_card_le_of_ge`, and
     `vstar_terminates_within_horizon_card`.

6. **Minor notation typo in *Kinematic Constraints* (`main.tex:793`)**:
   - *Discrepancy*: `main.tex:793` writes $v_r(0) = r\omega$ for the rear-wheel speed $v(t)$ at $t = 0$
     (elsewhere denoted $v(0) = r\omega$, e.g. `main.tex:820`).
   - *Formalization*: Formalized uniformly via `transientRearSpeed_zero` ($v(0) = r\omega$) in
     `Papers/arxiv_2508_06404/KinematicBicycle.lean`.

## Source & Attribution

- **Title**: *V\*: An Efficient Motion Planning Algorithm for Autonomous Vehicles*
- **Author(s)**: Abdullah Zareh Andaryan, Michael G. H. Bell, Mohsen Ramezani, Glenn Geers
- **Copyright**: Copyright © 2025 Abdullah Zareh Andaryan, Michael G. H. Bell, Mohsen Ramezani, Glenn Geers (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.06404 (`arXiv:2508.06404v1`, submitted 2025-08-08, updated 2025-08-11); arXiv cs.RO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2508_06404.lean` and `Papers/arxiv_2508_06404/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint `arXiv:2508.06404v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All theoretical propositions, geometric lattice properties, algorithmic invariants, and
continuous-time kinematic derivations of `arXiv:2508.06404v1` are formalized and proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with minor source discrepancies
and repairs documented in `## Formalization Notes`:

* **Theoretical Analysis (Propositions 1–4)**:
  * **Proposition 1 (`pr_optimal`)**: Consistency and admissibility of the Euclidean time-to-go
    heuristic $\widehat{h}(n) = d(n, n_{\mathrm{goal}}) / v_{\max}$ on velocity-bounded transitions
    in `EuclideanSpace ℝ (Fin 2)`, exact-goal and $\varepsilon$-threshold extraction optimality on
    canonical `Quiver.astarRun`, and full termination optimality.
  * **Proposition 2 (`pr_distabce`)**: Period-6 representation of iterative directional steps at
    angular increment $\theta = \pi / 3$ in the integer lattice spanned by
    $\mathbf{u}_1 = (\varepsilon, 0)$ and $\mathbf{u}_2 = (\varepsilon \cos\theta, \varepsilon \sin\theta)$,
    a counterexample at $\theta = \pi / 4$ showing failure of the general-$\theta$ lattice inclusion
    stated in the proof, the explicit pairwise distance formula
    $\eta(m_1, m_2) = \varepsilon\sqrt{m_1^2 + 2m_1 m_2 \cos\theta + m_2^2}$, nearest-neighbor
    cases, and minimum Euclidean distance $\varepsilon$ between all distinct points in both the full
    $\mathbb{Z}^2$ lattice and the iterative sequence at $\theta = \pi / 3$.
  * **Proposition 3 (`pr_minNumber`)**: Analysis of the directional branch count $2\pi / \theta$ for
    $0 < \theta < \pi / 3$, the hexagonal unit-cell formula
    $A_{\mathrm{hex}}(\theta) = \frac{2\pi}{\theta} \|\mathbf{u}_1\| \|\mathbf{u}_2\| \sin\theta$
    alongside its factor-$1/2$ corrected convex-hull counterpart `hexConvexHullArea` and the exact
    `Polygon.signedArea` ($3\sqrt{3}\varepsilon^2 / 2$) of the regular hexagon `hexUnitPolygon`,
    unique optimality of $\theta = \pi / 3$ under the joint criterion of at most $6$ directional
    branches and maximal coverage area, and comparison against the square grid ($\theta = \pi / 2$).
  * **Proposition 4 (`pr_terminate`)**: Distinctness of stationary waiting states
    $(x, y, \theta, 0, t_k)$ at distinct arrival times, finite state-space and stationary-waiting
    cardinality bounds under planning horizon $T_{\max} < \infty$ and step bound
    $\tau \ge \epsilon > 0$ (using $\lfloor T_{\max} / \tau \rfloor + 1$ time steps), monotonic
    $f$-value bounds relative to optimal goal cost, strict decrease of unexpanded states under
    `Quiver.astarStep`, finite termination of `Quiver.astarRun`, and a four-node intended-domain
    waiting-and-motion verification witness.
* **Methodology and Kinematic Constraints**:
  * Static circular and moving elliptical obstacle safety zones (recording both
    $s^+ = \frac{v_o}{2|b|}$ from the prose and $s^+ = \frac{v_o^2}{2|b|}$ from Figure 4, capsule
    and boundary containment lemmas, and the stationary reduction at $v_o = 0$).
  * Localized hexagonal neighbor generation $[-I_{\max}, I_{\max}]^2 \setminus \{(0, 0)\}$ with
    $I_{\max} = \lceil v_{\max} / m \rceil + 1$, circular-arc radius/speed feasibility
    (`IsGeneratedNeighbour`) proving velocity-boundedness (`IsGeneratedNeighbour.isVelocityBoundedStep`),
    and the repaired steering-cone admissibility condition (`IsAdmissibleNeighbourTransition`).
  * Continuous-time kinematic bicycle differential equations (`IsBicycleTrajectory`), Ackermann
    steady-state turning geometry ($r^2 = L^2 + r_{\mathrm{rear}}^2$,
    $v_\infty = \omega\sqrt{r^2 - L^2}$, $\cos\delta_\infty = \frac{\sqrt{r^2 - L^2}}{r}$),
    transient exponential steering $\delta(t) = \delta_\infty(1 - e^{-\beta t})$ and rear-wheel speed
    $v(t) = r\omega\cos(\delta(t))$ with $t = 0$ and $t \to \infty$ limits, fundamental theorem of
    calculus verification of $\theta(t) = \frac{r\omega}{L}\int_0^t \sin(\delta(s))\,ds$ and
    $\dot{\theta}(t) \to \omega$, decay scaling law $\beta = k\frac{\omega r}{L}$ ($k = 0.4$),
    front- and rear-wheel Euclidean reconstruction with constant front-wheel speed
    $\dot{F}_x(t)^2 + \dot{F}_y(t)^2 = (r\omega)^2$, and benchmark vehicle verification.
  * Empirical simulation plots and runtime comparisons in *Simulation Results* (Table 1 and Figures
    1–3) are numerical evaluation runs; the simulation vehicle parameters ($L = 2\text{ m}$,
    $v_{\max} = 4\text{ m/s}$, $\delta_{\max} = \pi / 6$, $k = 0.4$) are instantiated and verified
    in `Papers.arxiv_2508_06404.benchmark_vehicle_transient_turn_verification` and
    `Papers.arxiv_2508_06404.isGeneratedNeighbour_straight_ahead`, while a nontrivial $60^\circ$
    turning neighbor step with $L = 2\text{ m}$, $v_{\max} = 4\text{ m/s}$, and
    $\delta_{\max} = \pi / 3$ is verified in `Papers.arxiv_2508_06404.isGeneratedNeighbour_turning`.

## Section-to-Module Mapping

All primary declarations are exported in `namespace Papers.arxiv_2508_06404`:

| Source Section / Item (`main.tex`) | Lean Module | Primary Declarations (`Papers.arxiv_2508_06404.*`) |
|:--- |:--- |:--- |
| State lattice & waiting nodes (lines 165, 173, 363–396, 693–696) | `Papers/arxiv_2508_06404/Defs.lean` | `planarVec`, `VStarNode`, `VStarNode.IsStationary`, `VStarNode.waitStep`, `VStarNode.waitStep_ne_of_ne`, `IsVelocityBoundedStep` |
| Obstacle safety zones (lines 328–337, Fig. 4 `safety`) | `Papers/arxiv_2508_06404/Defs.lean` | `safetyFocalExtensionLinear`, `safetyFocalExtensionKinematic`, `safetyFocalExtensionLinear_ne_kinematic`, `inCircularSafetyZone`, `inEllipticalSafetyZone`, `inEllipticalSafetyZone_of_dist_le_segment`, `inEllipticalSafetyZone_endpoints`, `inEllipticalSafetyZone_self_zero_iff` |
| Algorithms 1 & 2 (`alg:vstar`, `alg:generate_neighbours`, lines 341–492) | `Papers/arxiv_2508_06404/VStarSearch.lean` | `hexIndexBound`, `hexLatticeIndexPairs`, `hexLatticeDisplacement`, `IsAdmissibleNeighbourTransitionLiteral`, `IsAdmissibleNeighbourTransition`, `not_isAdmissibleNeighbourTransitionLiteral_straight_ahead`, `isAdmissibleNeighbourTransition_straight_ahead`, `IsArcGeometryRadiusSpeed`, `IsGeneratedNeighbour`, `IsGeneratedNeighbour.isVelocityBoundedStep`, `IsVStarTerminalState` |
| Proposition 1 (`pr_optimal`, lines 508–534) | `Papers/arxiv_2508_06404/VStarSearch.lean` | `vstarEuclideanHeuristic`, `vstarEuclideanHeuristic_consistent`, `vstarEuclideanHeuristic_le_path_weight`, `vstarEuclideanHeuristic_admissible`, `vstarEuclideanHeuristic_admissible_eps`, `vstar_optimal_at_extract_goal`, `vstar_optimal_at_extract_eps_goal`, `vstar_optimal_at_termination` |
| Proposition 2 (`pr_distabce`, Eqs. 3–13, lines 547–619) | `Papers/arxiv_2508_06404/HexagonalLattice.lean` | `waypointBasisU1`, `waypointBasisU2`, `waypointLatticePoint`, `iterativeWaypoint`, `exists_iterativeWaypoint_pi_div_three_eq_lattice`, `not_exists_iterativeWaypoint_pi_div_four_eq_lattice`, `latticeDisplacementNorm`, `dist_waypointLatticePoint`, `one_le_int_hex_quadratic`, `le_dist_waypointLatticePoint_pi_div_three`, `csInf_dist_distinct_waypointLatticePoint_pi_div_three` |
| Proposition 3 (`pr_minNumber`, Eqs. 14–15, Fig. 6 `node`, lines 622–676) | `Papers/arxiv_2508_06404/HexagonalLattice.lean` | `directionalNodeCount`, `six_lt_directionalNodeCount_of_lt_pi_div_three`, `hexUnitCellArea`, `hexUnitCellArea_pi_div_three`, `hexUnitCellArea_lt_pi_div_three`, `pi_div_three_optimal_angular_increment`, `hexUnitPolygon`, `signedArea_hexUnitPolygon`, `signedArea_hexUnitPolygon_eq_half_hexUnitCellArea`, `hexConvexHullArea`, `hexConvexHullArea_pi_div_three_eq_signedArea`, `hex_vs_square_branching_and_covolume` |
| Proposition 4 (`pr_terminate`, lines 678–706) | `Papers/arxiv_2508_06404/VStarSearch.lean` | `vstarLattice_card_le`, `discreteTimeStepIndices`, `vstarStationaryStates_card_le`, `vstarStationaryStates_card_le_of_ge`, `vstar_start_key_le_shortestPathDist`, `vstar_min_key_le_shortestPathDist_of_notMem_closedSet`, `vstar_never_expands_key_gt_shortestPathDist`, `vstar_card_unexpanded_astarStep_lt`, `vstar_terminates_within_lattice_card`, `vstar_terminates_within_horizon_card`, `vstar_exists_stop_step_le_lattice_card`, `vstar_exists_first_stop_step_le_lattice_card`, `vstar_waiting_and_motion_verification` |
| Kinematic Constraints — Bicycle ODEs & Ackermann steady state (Eqs. 16–23, lines 709–801) | `Papers/arxiv_2508_06404/KinematicBicycle.lean` | `IsBicycleTrajectory`, `IsBicycleTrajectory.deriv_x_sq_add_deriv_y_sq`, `rearTurningRadius`, `sq_add_rearTurningRadius_sq`, `steadyStateRearSpeed`, `steadyStateCosSteering`, `steadyStateSteeringAngle` |
| Kinematic Constraints — Transient steering, orientation integral & axle geometry (Eqs. 24–32, lines 802–894) | `Papers/arxiv_2508_06404/KinematicBicycle.lean` | `transientSteeringAngle`, `transientRearSpeed`, `tendsto_transientSteeringAngle_atTop`, `tendsto_transientRearSpeed_steadyState`, `transientHeading`, `hasDerivAt_transientHeading_eq_tan`, `tendsto_deriv_transientHeading_atTop`, `isBicycleTrajectory_transient`, `steeringDecayConstant`, `rearWheelPosition`, `dist_rearWheelPosition`, `frontWheelPosition`, `transientFrontX`, `transientFrontY`, `transientFront_speed_sq`, `benchmark_vehicle_transient_turn_verification` |
