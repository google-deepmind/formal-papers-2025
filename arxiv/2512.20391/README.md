# Contingency Model-based Control (CMC) for Communicationless Cooperative Collision Avoidance in Robot Swarms

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical definitions, propositions, algorithm specification, safety
and recursive feasibility guarantees, and quadratic tracking setup from Georg Schildbach,
*Contingency Model-based Control (CMC) for Communicationless Cooperative Collision Avoidance in
Robot Swarms* (`arXiv:2512.20391v3`), inside `namespace Papers.arxiv_2512_20391` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below document (1) the statement-level prediction-step index-range discrepancy in
`MultiAgentMPC_vf.tex` of Georg Schildbach, *Contingency Model-based Control (CMC) for
Communicationless Cooperative Collision Avoidance in Robot Swarms* (`arXiv:2512.20391v3`),
together with machine-checked counterexamples in $\mathbb{R}^3$ and the amended formulation proved
in `Papers/arxiv_2512_20391/`, (2) the explicit Weierstrass minimizer-attainment regularity
hypotheses and existential confirmed-minimizer cascade specification used in `Algorithm.lean` and
`Analysis.lean`, and (3) the sufficient sensor-range threshold proved for Remark 10.

---

### 1. Prediction-Step Index Range of the FTOCP Collision-Avoidance Constraint `Eq. (26h)`

#### Source location (`arXiv:2512.20391v3`)

- Section V-C, Eq. `(26h)` (`MultiAgentMPC_vf.tex`, lines 584–585):
  $$
  \begin{bmatrix} \mathbf{g}_{i|k}^{(j,m)\mathrm{T}} & 0 & 0 & 0 \end{bmatrix}
  \mathbf{\tilde{s}}_{i|k}^{(m)} \le h_{i|k}^{(j,m)}
  \qquad \forall\, i = 1, \dots, \hat{N}_{k+1}^{(m)} + 1,\quad \forall\, j = 1, \dots, M,\; j \neq m.
  $$
- Compare with:
  - Eq. `(29c)` (lines 623–626), which augments the
    stopped contingency state across the remaining prediction horizon via
    $\mathbf{\tilde{s}}_{\hat{N}_{k+1}^{(m)}+1|k}^{(m)\star} = \dots = \mathbf{\tilde{s}}_{N|k}^{(m)\star}$;
  - Step `(2)` of the CMC Algorithm (Section V-D, line 639), which computes
    collision-avoidance half-spaces for all prediction steps $i = 1, 2, \dots, \max\{N, \tilde{N}\}$;
  - Lemma 11(b) (line 674 and proof line 684), which concludes
    that the augmented contingency states Eq. `(29)` are collision-free
    between all agents in all prediction steps $i = 1, 2, \dots, N$ because in each step
    $i = 1, \dots, N$ the two agents satisfy parallel bisecting half-space constraints; and
  - Theorem 12 (lines 694–696 and proof lines 735–742), which shifts
    the step-$0$ contingency sequence Eq. `(29)` to step $k = 1$ and uses
    pairwise separation across $1 \le i \le N$ to establish recursive feasibility.

#### Mathematical explanation

When agent $m$ decelerates to rest at a short candidate horizon $\hat{N}_{k+1}^{(m)}$ with
$\hat{N}_{k+1}^{(m)} + 1 < N$, its contingency state remains stationary at
$\mathbf{\tilde{s}}_{\hat{N}_{k+1}^{(m)}+1|k}^{(m)}$ for all subsequent prediction steps
$i = \hat{N}_{k+1}^{(m)} + 2, \dots, N$ (Eq. `(24b)`, Eq. `(29c)`). Meanwhile, another agent $j \neq m$ moving at higher speed
can continue decelerating up to $\hat{N}_{k+1}^{(j)} + 1 > \hat{N}_{k+1}^{(m)} + 1$, so the
bisecting half-spaces $\mathcal{H}_{i|k}^{(j,m)}$ continue to shift for
$i > \hat{N}_{k+1}^{(m)} + 1$.

If Eq. `(26h)` is enforced only up to $i = \hat{N}_{k+1}^{(m)} + 1$
(`Papers.arxiv_2512_20391.IsFeasibleTruncatedFTOCP`), agent $m$'s stopped position is not required
to lie in $\mathcal{H}_{i|k}^{(j,m)}$ at steps $\hat{N}_{k+1}^{(m)} + 2 \le i \le N$, even though
agent $j$ enforces the complementary half-space $\mathcal{H}_{i|k}^{(m,j)}$ at those steps. As a
result, agent $j$ can lawfully cross up to $\rho$ short of the midpoint while agent $m$'s stopped
position lies strictly past that midpoint, producing a distance strictly below $2\rho$ at step
$i \le N$ (violating Lemma 11(b)) and leaving agent $j$ with no feasible horizon-confirmed FTOCP
solution at closed-loop step $k = 1$ (violating Theorem 12).

#### Machine-checked counterexamples (`Papers/arxiv_2512_20391/Counterexamples.lean`)

Using the Table I parameters $\rho = 1$, $\Delta t = 1/5$, $\bar{v} = \bar{a} = 3$, $N = 12$, and
$\tilde{N} = 5 = \lceil \bar{v} / (\bar{a}\Delta t) \rceil$ on a two-agent swarm (`M = Fin 2`) in
three-dimensional Euclidean space (`d = 3`) with closed convex velocity-bounded constraint set
`erratum1StateConstraintSet` and initial state `erratum1InitState` along the $e_0$-axis:

- Agent `0` starts at rest at the origin ($\mathbf{p}_0^{(0)} = 0$, $\mathbf{v}_0^{(0)} = 0$,
  $\tilde{N}_0^{(0)} = 0$).
- Agent `1` starts at $\mathbf{p}_0^{(1)} = (7/2)\,e_0$ with velocity
  $\mathbf{v}_0^{(1)} = -3\,e_0$ ($\|\mathbf{v}_0^{(1)}\|_2 = 3 \le \bar{v}$,
  $\tilde{N}_0^{(1)} = 5 = \tilde{N}$).
- `Papers.arxiv_2512_20391.isSwarmCollisionFree_contingencyPos_erratum1InitState`: at $k = 0$,
  the canonical contingency positions of the two agents remain separated by at least
  $2 = 2\rho$ for every step $i \in \mathbb{N}$ (from $7/2$ at $i = 0$ down to $2$ for $i \ge 5$).
- `Papers.arxiv_2512_20391.erratum1_truncatedFTOCP_ctg_collision_at_step5`: under the truncated
  constraint `IsFeasibleTruncatedFTOCP` (`1 ≤ i ≤ N_hat + 1`) and strictly convex quadratic input
  objectives `erratum1Step0Cost` uniquely minimized at `erratum1Step0Input`, both agents execute
  optimal horizon-confirmed three-branch CMC steps at $k = 0$ ($\hat{N}_1^{(0)} = 1$ via Branch
  `(3a)` for agent `0`, while for agent `1` Branch `(3a)` is skipped since
  $\tilde{N}_0^{(1)} = \tilde{N}$, Branch `(3b)` at $\hat{N} = 5$ is infeasible via
  `not_exists_isFeasibleTruncatedFTOCP_erratum1InitState_one_five`, and Branch `(3c)` confirms
  $\hat{N}_1^{(1)} = 4$), yet their augmented contingency positions at step $i = 5 \le N$ lie at
  Euclidean distance $47/25 < 2 = 2\rho$.
- `Papers.arxiv_2512_20391.erratum1_truncatedFTOCP_step1_infeasible`: after applying those
  optimal first inputs to obtain `erratum1Step1State` at $k = 1$, agent `1` has no feasible
  horizon-confirmed solution under `IsFeasibleTruncatedFTOCP` for any candidate horizon
  $\hat{N} \in \mathbb{N}$ (and hence no feasible Branch `(3a)`, `(3b)`, or `(3c)` step).

#### Amended formulation (`Papers/arxiv_2512_20391/FTOCP.lean` & `Analysis.lean`)

Even under the literal truncated constraint `IsFeasibleTruncatedFTOCP` ($1 \le i \le \hat{N}_{k+1}^{(m)} + 1$),
pairwise separation over the common prefix $1 \le i \le \min(\hat{N}_{k+1}^{(m)}, \hat{N}_{k+1}^{(j)}) + 1$
(`isCollisionFreePair_ftocpCtgState_of_truncated`) and Lemma 11(a) one-step collision avoidance
(`isSwarmCollisionFree_nominalPredState_one_of_truncated`) still hold. Enforcing Eq. `(26h)` on the
stationary-extended contingency trajectory `ftocpCtgState` across all prediction steps $1 \le i \le N$
(`Papers.arxiv_2512_20391.IsFeasibleFTOCP`, matching Step `(2)` of the CMC algorithm and
Eq. `(29c)`) preserves convexity and compactness of the FTOCP feasible set
(`convex_setOf_isFeasibleFTOCP`, `isCompact_setOf_isFeasibleFTOCP`) and makes both Lemma 11
(`collision_avoidance`) and Theorem 12 (`recursive_feasibility`,
`recursive_feasibility_ftocpObjective`, `exists_confirmedFTOCPTrajectory`) hold under standard
Lean axioms.

---

### 2. Minimizer-Attainment Regularity and Three-Branch Cascade Specification (`Algorithm.lean` & `Analysis.lean`)

- **Weierstrass minimizer attainment (`IsClosed` and `Continuous`)**: In Section V-D
  (`MultiAgentMPC_vf.tex`, lines 640–661) and Theorem 12 (`MultiAgentMPC_vf.tex`, lines 694–696),
  closed-loop CMC execution selects an *optimal* FTOCP solution $\mathbf{a}_{0|k}^{(m)\star}, \dots$
  on Branch `(3a)`, `(3b)`, or `(3c)`. Because a bounded nonempty feasible set may fail to attain a
  global minimum when `S m` is not closed or when `cost k m s_m` is discontinuous,
  `exists_isMinOn_isFeasibleFTOCP`, `exists_isCMCAlgorithmStep`, `recursive_feasibility_step`,
  `recursive_feasibility`, `recursive_feasibility_ftocpObjective`, `plug_and_play_leave`, and
  `plug_and_play_join` take explicit `IsClosed (S m)` and `Continuous (cost k m s_m)` regularity
  hypotheses (satisfied in Section VII by `table1StateConstraintSet` and
  `cmcQuadraticTrackingCost`). Pure FTOCP recursive feasibility without closedness of `S m` or any
  cost function is proved separately in `exists_confirmedFTOCPTrajectory`.
- **Existential confirmed-minimizer branch fallthrough (`IsCMCAlgorithmStep`)**: Under a
  non-strictly convex objective, a branch `(3a)` or `(3b)` could in principle admit multiple global
  minimizers, some confirmed by Eq. `(27)` and others unconfirmed. `IsCMCAlgorithmStep`
  (`Algorithm.lean`) models fallthrough from `(3a)` to `(3b)` (and from `(3b)` to `(3c)`) by the
  absence of any confirmed minimizer on the earlier branch (`¬ ∃ a, IsOptimalCMCBranch3a ... a`,
  etc.), giving a solver-independent relational specification. Whenever branch minimizers are
  unique—in particular, whenever `S m` is convex and `cost` is strictly convex (`StrictConvexOn ℝ
  Set.univ cost`)—`isCMCAlgorithmStep_eq_of_strictConvexOn` and
  `isCMCAlgorithmStep_iff_procedural_of_strictConvexOn` prove that the closed-loop decision is
  unique and coincides identically with the procedural branch selection rule.

---

### 3. Sufficient Sensor-Range Threshold in Remark 10 (`Algorithm.lean`)

Remark 10 (`MultiAgentMPC_vf.tex`, lines 665–667) informally states that collision-avoidance
constraints between agents $m$ and $j$ may be omitted when their distance exceeds "(circa) twice
the minimum braking distance of an agent from its maximum speed".
`mem_ctgAvoidanceHalfSpace_of_sensor_range_threshold` (`Algorithm.lean`) proves the rigorous
sufficient threshold
`2 * ρ + 2 * (dt * vBar + dt ^ 2 / 2 * aBar) + 6 * maxBrakingBound vBar aBar dt`, which accounts
for the one-step displacement bound `dt * vBar + dt ^ 2 / 2 * aBar` prior to braking and
triangle-inequality geometry in the bisecting half-space construction.

## Source & Attribution

- **Title**: *Contingency Model-based Control (CMC) for Communicationless Cooperative Collision Avoidance in Robot Swarms*
- **Author(s)**: Georg Schildbach (Autonomous Systems Laboratory, University of Lübeck, Lübeck, Germany)
- **Copyright**: Copyright © 2025 Georg Schildbach (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.20391 (`arXiv:2512.20391v3`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

- **Spatial dimension & swarm generality**: Whereas the exposition in `arXiv:2512.20391v3` writes
  state blocks in $\mathbb{R}^3$ (and $\mathbb{R}^2$ in Section VII), all definitions and theorems
  in `Defs.lean` through `Analysis.lean` are stated for arbitrary spatial dimension $d \in \mathbb{N}$
  on `EuclideanSpace ℝ (Fin d)` and arbitrary agent index type `M : Type*`, specializing directly to
  $d = 3$ and $d = 2$ on `Fin 5` in `Examples.lean`.
- **Collision-avoidance horizon range**: In Section V-C, Eq. `(26h)` writes the half-space
  collision-avoidance inequality over $i = 1, \dots, \hat{N}_{k+1}^{(m)} + 1$, whereas the
  stationary post-stopping contingency augmentation (Eq. `(29c)`), Step (2) of the CMC algorithm
  (Section V-D), and the proofs of Lemma 11 and Theorem 12 require those constraints across all
  prediction steps $i = 1, \dots, N$. Both constraint predicates (`IsFeasibleTruncatedFTOCP` and
  `IsFeasibleFTOCP`) are formalized; `Counterexamples.lean` proves on a two-agent configuration in
  $\mathbb{R}^3$ that truncating at $\hat{N}_{k+1}^{(m)} + 1$ permits post-stopping contingency
  overlap and step-$1$ infeasibility, while `Analysis.lean` proves Lemma 11(a) even for
  `IsFeasibleTruncatedFTOCP` and proves full Lemma 11 and Theorem 12 for `IsFeasibleFTOCP` (see
  `## Formalization Notes`).
- **Numerical simulation plots (Section VII)**: `Examples.lean` formalizes the isotropic quadratic
  tracking objective (Eqs. `(37a)–(37b)`), the Table I
  parameter set, and an explicit five-agent moving swarm on
  $[0, 20]^d$ ($d = 3$ and $d = 2$) proved to satisfy every hypothesis of the closed-loop
  recursive-feasibility and collision-avoidance theorems. The randomized Monte Carlo trajectory
  plots in Subsections VII-A (RTP, Figures 5–6) and VII-B (BTN, Figures 7–8) are empirical
  simulation illustrations rather than analytical theorems and are outside formalization scope.

## Section-to-Module Mapping

| Source section in `MultiAgentMPC_vf.tex` (`arXiv:2512.20391v3`) | Lean module | Main formalized declarations |
|:--- |:--- |:--- |
| Section III: double-integrator dynamics (Eq. `(1)`, Assumption 1), spherical agent geometry (Assumption 2), acceleration/velocity/state bounds (Eqs. `(4)–(6)`, Assumptions 3–4) | `Papers/arxiv_2512_20391/Defs.lean` | `cmcStateVec`, `cmcPos`, `cmcVel`, `doubleIntegratorA`, `doubleIntegratorB`, `doubleIntegratorA_pow`, `doubleIntegrator_step`, `doubleIntegratorRollout`, `doubleIntegratorRollout_eq_pow_add_sum`, `IsCollisionFreePair`, `disjoint_ball_iff_isCollisionFreePair`, `IsSwarmCollisionFree`, `pairwise_disjoint_ball_iff_isSwarmCollisionFree` |
| Section IV: contingency horizon (Eqs. `(7)–(8)`, Remark 5), constant-deceleration contingency plan (Eqs. `(9a)–(10)`, Remark 6), tightened perpendicular bisecting half-spaces (Eqs. `(13b)`, `(15)`, Remark 7) | `Papers/arxiv_2512_20391/Contingency.lean` | `contingencyHorizon`, `maxContingencyHorizon`, `contingencyHorizon_le_maxContingencyHorizon`, `contingencySignedAccel`, `contingencyAccel`, `norm_contingencyAccel_le`, `contingencyStepTraj`, `contingencyTraj`, `contingencyPos`, `contingencyVel`, `cmcVel_contingencyStepTraj_of_le`, `cmcPos_contingencyStepTraj_of_le`, `contingencyStepTraj_succ_eq`, `bisectorNormal`, `bisectorBound`, `bisectorHalfSpace`, `mem_perpBisector_iff_inner_bisectorNormal_eq`, `isCollisionFreePair_of_mem_bisectorHalfSpace`, `self_mem_bisectorHalfSpace_iff`, `convex_bisectorHalfSpace`, `ctgAvoidanceHalfSpace` |
| Sections V-A to V-C: nominal predictions (Eq. `(18)`), Proposition 8 (Eq. `(21)`), FTOCP contingency predictions (Eqs. `(24)`, `(26)`, `(27)`, `(29)`), Proposition 9 (FTOCP convexity & minimizer attainment) | `Papers/arxiv_2512_20391/FTOCP.lean` | `nominalPredState`, `ftocpFirstInput`, `contingencyHorizon_step_mem`, `change_of_contingencyHorizon`, `ftocpCtgInput`, `ftocpCtgState`, `ftocpCtgState_succ_eq_contingencyTraj_of_isConfirmedHorizon`, `cmcStateConstraintSet`, `IsFeasibleFTOCPUpTo`, `IsFeasibleTruncatedFTOCP`, `IsFeasibleFTOCP`, `IsConfirmedHorizon`, `norm_ftocpCtgInput_le_of_isConfirmedHorizon`, `convex_setOf_isFeasibleFTOCP`, `ftocpObjective`, `ftocpAugmentedObjective`, `convexOn_ftocpObjective`, `convexOn_ftocpAugmentedObjective`, `continuous_ftocpObjective`, `continuous_ftocpAugmentedObjective`, `isCompact_setOf_isFeasibleFTOCP`, `exists_isMinOn_isFeasibleFTOCP`, `exists_isMinOn_ftocpAugmentedObjective` |
| Section V-D: three-branch CMC cascade `(3a)`/`(3b)`/`(3c)`, automatic horizon confirmation, communicationless invariance (Assumption 4), Remark 10 (limited sensor range) | `Papers/arxiv_2512_20391/Algorithm.lean` | `IsFeasibleCMCBranch3a`, `IsFeasibleCMCBranch3b`, `IsFeasibleCMCBranch3c`, `convex_setOf_isFeasibleCMCBranch3a`, `isCompact_setOf_isFeasibleCMCBranch3a`, `isConfirmedHorizon_of_branch3c`, `isConfirmedHorizon_of_branch3b_zero`, `IsConfirmedFTOCPStep`, `IsOptimalCMCBranch3a`, `IsOptimalCMCBranch3b`, `IsOptimalCMCBranch3c`, `IsCMCAlgorithmStep`, `IsCMCAlgorithmStep.isConfirmedFTOCPStep`, `exists_isCMCAlgorithmStep`, `isCMCAlgorithmStep_congr_state_constraint`, `isCMCAlgorithmStep_eq_of_strictConvexOn`, `isCMCAlgorithmStep_iff_procedural_of_strictConvexOn`, `maxBrakingBound`, `dist_contingencyPos_self_le_maxBrakingBound`, `mem_ctgAvoidanceHalfSpace_of_sensor_range_threshold` |
| Section VI: Lemma 11, shifted contingency candidate (Eqs. `(33)–(34)`), Theorem 12, Remark 13 (Plug & play) | `Papers/arxiv_2512_20391/Analysis.lean` | `isCollisionFreePair_ftocpCtgState`, `isCollisionFreePair_ftocpCtgState_of_truncated`, `isSwarmCollisionFree_ftocpCtgState`, `isSwarmCollisionFree_nominalPredState_one`, `isSwarmCollisionFree_nominalPredState_one_of_truncated`, `pairwise_disjoint_ball_nominalPredState_one`, `collision_avoidance`, `shiftedContingencyInput`, `isSwarmCollisionFree_contingencyPos_next_step`, `isFeasibleCMCBranch3c_shiftedContingencyInput`, `isFeasibleCMCBranch3b_shiftedContingencyInput`, `exists_isConfirmedFTOCPStep_next_step`, `exists_confirmedFTOCPTrajectory`, `IsCMCClosedLoopStep`, `IsCMCClosedLoopTrajectory`, `recursive_feasibility_step`, `recursive_feasibility`, `recursive_feasibility_ftocpObjective`, `plug_and_play_leave`, `plug_and_play_join` |
| Section V-C Eq. `(26h)` boundary analysis (`## Formalization Notes`) | `Papers/arxiv_2512_20391/Counterexamples.lean` | `erratum1StateConstraintSet`, `erratum1InitState`, `isSwarmCollisionFree_contingencyPos_erratum1InitState`, `erratum1Step0Input`, `erratum1Step1State`, `erratum1_truncatedFTOCP_ctg_collision_at_step5`, `erratum1_truncatedFTOCP_step1_infeasible` |
| Section VII: quadratic tracking objective (Eqs. `(37a)–(37b)`), Table I parameters, five-agent moving swarm witness on $[0, 20]^d$ | `Papers/arxiv_2512_20391/Examples.lean` | `cmcDiagWeightMatrix`, `cmcQuadraticTrackingCost`, `cmcQuadraticTrackingCost_eq_matrix_quadForm`, `convexOn_cmcQuadraticTrackingCost`, `continuous_ftocpObjective_cmcQuadraticTrackingCost`, `maxContingencyHorizon_table1`, `table1ArenaPosSet`, `table1StateConstraintSet`, `table1SwarmInitState`, `table1SwarmTarget`, `table1_fiveAgent_swarm_joint_witness`, `table1_fiveAgent_swarm_joint_witness_three`, `table1_fiveAgent_swarm_joint_witness_two` |
