# Stochastic Dynamic Job Scheduling with Interruptible Setup and Processing Times (`arXiv:2509.06578`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dongnuan Tian and Rob Shone, *"Stochastic dynamic job scheduling with interruptible setup and processing times: An approach based on queueing control"* (`arXiv:2509.06578`, math.OC, 2025-09-08), placed entirely in `namespace Papers.arxiv_2509_06578` and imported via [`Papers.arxiv_2509_06578`](Papers/arxiv_2509_06578/).

All formalizable mathematical definitions, constructions, lemmas, theorems, corollaries, repairs, and counterexamples from the compiled source (`Tian_Shone_2025.tex`) are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms or megatheorems, and zero conjecture axioms. As documented in `## Formalization Notes`, Theorem 3.3 and Corollary 3.4 do not hold unconditionally on arbitrary cyclic connected graphs with $M \ge 2$ (`cyclicCounterexample_refutes_pathwise_thm`, `cyclicCounterexample_refutes_pathwise_corollary`); we prove both the unconditional $|N|$-step arrival-free hitting and finite switching-time bounds on all connected graphs and the sharp $M$-dependent Theorem 3.3 and Corollary 3.4 on tree networks and networks with $M \le 1$.

## Formalization Notes

The notes below record two statement discrepancies in the compiled source of Dongnuan Tian and Rob Shone, *"Stochastic dynamic job scheduling with interruptible setup and processing times: An approach based on queueing control"* (`arXiv:2509.06578`, `Tian_Shone_2025.tex`), together with their formal counterexamples (proved under standard Lean axioms) and adjusted formulations.

### 1. Theorem 3.3 (`\label{pathwise_thm}`, `Tian_Shone_2025.tex:356`; Appendix C, `L1184–1243`)

#### Compiled source claim

Theorem 3.3 states unconditionally on any connected network that if the server starts at an intermediate stage $v \in N$ under the $K$-stop heuristic policy, then there exists a demand point $j^* \in D$ such that the server moves directly along a shortest path to $j^*$ until either it arrives at $j^*$ or a new job arrives in the system.

#### Mathematical mechanism and cyclic counterexample

In Appendix C (`Tian_Shone_2025.tex:1218–1241`), whenever the heuristic switches its preferred sequence from $s^*$ (first target $s^*_1$) to a different sequence $\tilde{s}$ (first target $\tilde{s}_1$) after stepping from $v$ to $i_1$, the argument shows $\delta(i_1, \tilde{s}_1) < \delta(v, \tilde{s}_1)$. This strict decrease of distance holds with respect to the **newly selected** target $\tilde{s}_1$, rather than a fixed target throughout the traversal. On a graph containing cycles with $M \ge 2$, target changes between intermediate nodes can therefore steer the server along a path that is longer than the shortest-path distance to the eventual destination $j^*$.

In [`PathwiseCounterexample.lean`](Papers/arxiv_2509_06578/PathwiseCounterexample.lean), we construct a 7-vertex subcritical connected cyclic network `Papers.arxiv_2509_06578.cyclicCounterexampleNet` (`D = {0, 1}`, `N = {2, 3, 4, 5, 6}` with 5-cycle `2--3--4--5--6--2` and pendant demand edges `4--0`, `5--1`, uniformization step $\Delta = 1$, arrival rates $\lambda_0 = \lambda_1 = 1/1002$, service rates $\mu_0 = 200/1002$, $\mu_1 = 500/1002$, holding costs $c_0 = 10, c_1 = 8$, switching rate $\tau = 1000/1002$, traffic intensity $\rho = 7/1000 < 1$, maximum intermediate-to-demand distance $M = 3$, and $K = 1$) initialized at `cyclicInitialState` ($v = 2 \in N$, $x_0 = 100$, $x_1 = 1$):

- Under arrival-free $1$-stop evolution from vertex `2`, the heuristic selects demand point `0` at vertices `2` and `3` (`dist 2 0 = 3`, `dist 3 0 = 2`) and steps along `2 → 3 → 4`, then switches preference at vertex `4` (`dist 4 0 = 1`, `dist 4 1 = 2`) because `(1)` attains a higher single-stop reward rate than `(0)` at `4`, redirecting the server along `4 → 5 → 1` (`cyclicCounterexample_arrivalFreeTraj_locs`). The resulting path `2 → 3 → 4 → 5 → 1` takes `4 > 3 = M` switches (`cyclicCounterexample_arrivalFreeHittingSteps`), and neither demand point has strictly decreasing distance along all four steps (for `j^* = 1`, `dist 2 1 = 3 = dist 3 1`, while for `j^* = 0`, step `4 → 5` moves away from `0` since `dist 4 0 = 1` and `dist 5 0 = 2`).
- `Papers.arxiv_2509_06578.cyclicCounterexample_standing_witness` verifies that all network hypotheses ($\rho = 7/1000 < 1$, connectedness, $M = 3$, starting in $N$) hold simultaneously.
- `Papers.arxiv_2509_06578.cyclicCounterexample_refutes_pathwise_thm` formally proves under standard Lean axioms that both the arrival-free shortest-path conclusion and the almost-sure shortest-path trajectory property of Theorem 3.3 fail on `cyclicCounterexampleNet` (with cylinder event probability $(1000/1002)^4 > 0$).

#### Adjusted formulations formalized

1. **Unconditional acyclic hitting on all connected graphs** (`Papers.arxiv_2509_06578.SchedulingNetwork.arrivalFree_acyclic_hitting`): for every connected network and $K \ge 1$ with $\lambda_i < \mu_i$, an arrival-free trajectory from $v \in N$ reaches a demand point in $m$ steps with $1 \le m \le |N|$ without revisiting any intermediate stage, because `kStopPolicy K` strictly increases $\psi$ at every intermediate transition (or attains $\max \sigma_1$ lexicographically).
2. **Sharp tree and $M \le 1$ pathwise consistency** (`Papers.arxiv_2509_06578.SchedulingNetwork.pathwise_thm_arrivalFree`, `Papers.arxiv_2509_06578.SchedulingNetwork.pathwise_thm`): adding the sharp condition `P.graph.IsTree ∨ P.maxIntermDist ≤ 1` ensures that every acyclic simple path of intermediate stages to $j^*$ is automatically a shortest path, so the full pathwise consistency theorem holds.

### 2. Corollary 3.4 (`\label{pathwise_corollary}`, `Tian_Shone_2025.tex:360–362`; Appendix D, `L1245–1263`)

#### Compiled source claim

Corollary 3.4 states unconditionally that under the hypotheses of Theorem 3.3, the expected time until reaching a demand point satisfies
$$\mathbb{E}[T_{\mathrm{switch}}] \le \frac{M}{\tau}\left(\frac{\Lambda + \tau}{\tau}\right)^{2(M - 1)} < \infty$$
with equality if and only if $M = 1$, where $M = \max_{i \in N, j \in D} \delta(i, j)$.

#### Counterexample and adjusted formulations

Because the arrival-free $1$-stop path `2 → 3 → 4 → 5 → 1` on `cyclicCounterexampleNet` takes 4 switching steps ($> 3 = M$) with probability $(1000/1002)^4$, `Papers.arxiv_2509_06578.cyclicCounterexample_refutes_pathwise_corollary` proves under standard Lean axioms that
$$\frac{M}{\tau}\left(\frac{\Lambda + \tau}{\tau}\right)^{2(M-1)} = 3 \cdot \left(\frac{1002}{1000}\right)^4 < 4 \cdot \left(\frac{1000}{1002}\right)^4 \le \mathbb{E}[T_{\mathrm{switch}}].$$
Unconditional and sharp amended bounds are both proved in [`PathwiseConsistency.lean`](Papers/arxiv_2509_06578/PathwiseConsistency.lean):
1. **Unconditional finite switching-time bound on all connected graphs** (`Papers.arxiv_2509_06578.SchedulingNetwork.expectedSwitchTime_le_numIntermediateStages`): replacing $M$ by $|N|$ yields $\mathbb{E}[T_{\mathrm{switch}}] \le \frac{|N|}{\tau}\left(\frac{\Lambda + \tau}{\tau}\right)^{2(|N| - 1)} < \infty$ on every connected scheduling network without cycle restrictions.
2. **Sharp $M$-bound on tree networks and $M \le 1$ networks** (`Papers.arxiv_2509_06578.SchedulingNetwork.pathwise_corollary`): under `P.graph.IsTree ∨ P.maxIntermDist ≤ 1`, the $M$-dependent upper bound holds together with exact equality characterization $\mathbb{E}[T_{\mathrm{switch}}] = \frac{M}{\tau}\left(\frac{\Lambda + \tau}{\tau}\right)^{2(M - 1)} \iff M = 1$.

## Source & Attribution

- **Title**: *Stochastic dynamic job scheduling with interruptible setup and processing times: An approach based on queueing control*
- **Author(s)**: Dongnuan Tian, Rob Shone
- **Copyright**: Copyright © 2025 Dongnuan Tian, Rob Shone (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.06578 (`arXiv:2509.06578v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Network.lean`](Papers/arxiv_2509_06578/Network.lean) | Connected graph `SchedulingNetwork`, countable state space `State`, tie-broken `shortestPathNext`, $M$ (`maxIntermDist`), uniformization step $\Delta$, holding cost $f(\mathbf{x})$ |
| [`Defs.lean`](Papers/arxiv_2509_06578/Defs.lean) | Off-diagonal transition rates `offDiagRate`, finite support `stepSupport`, uniformized step probabilities `stepProb` |
| [`Policies.lean`](Papers/arxiv_2509_06578/Policies.lean) | `stepPMF`, `stepExpect`, `StationaryPolicy`, `AdmissiblePolicy`, `policyTrajMeasure`, `avgCost`, `IsStablePolicy`, `IsOptimalStationaryPolicy`, discounted cost/reward, `PhaseTypeNetwork` |
| [`FluidIndices.lean`](Papers/arxiv_2509_06578/FluidIndices.lean) | Candidate sequences $\mathcal{S}$, fluid service times $T_j$, rewards $R_j$, indices $\psi, \phi_j, \xi$, and thresholds $\beta_j, \gamma$ |
| [`HeuristicDefs.lean`](Papers/arxiv_2509_06578/HeuristicDefs.lean) | `kStopPolicy`, impartial and stratified $(K \text{ from } L)$-stop policies (`kFromLImpartialPolicy`, `kFromLStratifiedPolicy`), `dvoAdmissiblePolicy` |
| [`PollingStability.lean`](Papers/arxiv_2509_06578/PollingStability.lean) | Figure 2 non-stationarity counterexample (`fig2Network`, `fig2_no_stationary_alternating_polling`), augmented state space $\tilde{S}$, cyclic polling policy $\theta^{[P]}$ |
| [`PollingDrift.lean`](Papers/arxiv_2509_06578/PollingDrift.lean) | Quadratic Foster–Lyapunov potential on $\tilde{S}$, generator drift under $\rho < 1$, reachability rank to $\mathbf{z} = (1, 1, \mathbf{0})$ |
| [`ApproximatingMDP.lean`](Papers/arxiv_2509_06578/ApproximatingMDP.lean) | Superharmonic upper bound, finite-buffer MDPs $\Psi_m$, `stab_prop1`–`stab_prop4`, discounted optimality for $V_{m,\alpha}$ |
| [`SennottLimit.lean`](Papers/arxiv_2509_06578/SennottLimit.lean) | Finite hitting cost $J_{\theta^{[P]}}$, Sennott's conditions `(AC1)`–`(AC4)`, vanishing-discount limit, Theorem 2.2 (`stability_theorem`) |
| [`SwitchingBound.lean`](Papers/arxiv_2509_06578/SwitchingBound.lean) | Stationary trajectory expectations, discrete hitting time `demandHittingSteps`, reset-rank upper bound, strictness ($R \ge 2$), exact value ($R = 1$) |
| [`RewardHeuristics.lean`](Papers/arxiv_2509_06578/RewardHeuristics.lean) | Discounted cost–reward equivalence, Lemma 3.2 (`sec3_lem`), finite-difference test, DVO `K = 1` match, `K ≥ d` stabilization, $(K \text{ from } L)$-stop counts and $L = d$ equivalence |
| [`PathwiseConsistency.lean`](Papers/arxiv_2509_06578/PathwiseConsistency.lean) | One-step consistency, unconditional $|N|$-step acyclic hitting and finite switching bound, sharp Theorem 3.3 (`pathwise_thm`) and Corollary 3.4 (`pathwise_corollary`) |
| [`PathwiseCounterexample.lean`](Papers/arxiv_2509_06578/PathwiseCounterexample.lean) | 7-vertex subcritical cyclic counterexample `cyclicCounterexampleNet` (`M = 3`, `K = 1`) refuting unguarded Theorem 3.3 and Corollary 3.4 |
| [`HomogeneousDrift.lean`](Papers/arxiv_2509_06578/HomogeneousDrift.lean) | `IsHomogeneous`, exhaustive service Property (i) (`homogeneous_kStop_serves_nonempty`), closed-form homogeneous indices, workload drift, scale gap |
| [`HomogeneousBellman.lean`](Papers/arxiv_2509_06578/HomogeneousBellman.lean) | Policy operator `policyOp`, multi-step Foster–Lyapunov criterion `stable_and_infinite_visits_of_multiStep_drift` |
| [`HomogeneousSwitchPot.lean`](Papers/arxiv_2509_06578/HomogeneousSwitchPot.lean) | Big-queue switch potential `swPot`, perturbation tolerance, strict multi-step Lyapunov decrease |
| [`HomogeneousStability.lean`](Papers/arxiv_2509_06578/HomogeneousStability.lean) | Almost-sure infinite visits (`homogeneous_kStop_ae_infinite_visits`) and general-graph stability (`homogeneous_kStop_isStable`) |
| [`HomogeneousBellmanOp.lean`](Papers/arxiv_2509_06578/HomogeneousBellmanOp.lean) | Finite-horizon Bellman value function `optVal`, lower bound over `AdmissiblePolicy`, base structural invariants |
| [`HomogeneousBellmanStep.lean`](Papers/arxiv_2509_06578/HomogeneousBellmanStep.lean) | Inductive preservation `completeInvariants_all` and one-step Bellman-optimal action characterizations |
| [`HomogeneousOptimality.lean`](Papers/arxiv_2509_06578/HomogeneousOptimality.lean) | Property (ii) SLQ equivalence (`homogeneous_kStop_eq_max_queue`), complete-graph optimality, Theorem 3.5 (`homogeneous_thm`), joint intended-domain witnesses |

## Mathematical Coverage

| Source Item | Lean Declaration(s) | Status |
|:--- |:--- |:--- |
| Section 2 MDP model (`Delta_eqn`, `trans_prob_eqn`, `cost_formulation`, `avg_cost`) | `SchedulingNetwork`, `State`, `stepProb`, `stepPMF`, `AdmissiblePolicy`, `avgCost`, `IsStablePolicy`, `IsOptimalPolicy` | Formalized |
| Section 2 Remark 1 & Section 3 Remark 2 (phase-type service & edge rates) | `PhaseTypeNetwork`, `phaseJobCount`, `PhaseTypeNetwork.holdingCostFn`, `PhaseTypeNetwork.rewardRate`, `SchedulingNetwork.toPhaseType`, `toPhaseType_holdingCostFn`, `toPhaseType_rewardRate` | Formalized |
| Section 2 Figure 2 (non-stationarity of alternating polling on $S$) | `fig2Network`, `fig2_no_stationary_alternating_polling`, `fig2_no_stationary_alternating_cycle` | Formalized |
| Theorem 2.2 (`stability_theorem`) & Appendix A (`modified_state_space`, `opt_eqs_n`, `stab_prop1`–`stab_prop4`) | `SchedulingNetwork.stability_theorem`, `stab_prop1`, `stab_prop2`, `stab_prop3`, `stab_prop4`, `sennott_ac1`, `sennott_ac2`, `sennott_ac3` (with `(AC4)` proved inline inside `stability_theorem` via `stab_prop3`) | Formalized |
| Section 3 Eqs. (5)–(8) (discounted cost–reward equivalence & $\alpha \to 1^-$ limit) | `discountedCost_add_discountedReward`, `discountedCost_le_iff_discountedReward_ge`, `tendsto_one_sub_mul_discountedRewardFn` | Formalized |
| Section 3.1 & Appendix B (`DVO_heuristic`, `AppDVO`) | `dvoAdmissiblePolicy`, `prefixAvgReward_singleton_eq_dvoReturnIndex`, `seqAvgReward_singleton_zero_eq_dvoOneWayIndex`, `betaThreshold_singleton_zero` | Formalized |
| Section 3.2 $K$-stop heuristic (`Ts_eqn`–`gamma_eqn`) & `K ≥ d` stabilization | `fluidServiceTime`, `fluidReward`, `seqAvgReward`, `prefixAvgReward`, `seqWorkProp`, `betaThreshold`, `gammaThreshold`, `kStopPolicy`, `kStopPolicy_eq_of_numDemandPoints_le` | Formalized |
| Lemma 3.2 (`sec3_lem`) & finite-difference test (`psi_deriv`) | `SchedulingNetwork.sec3_lem`, `seqWorkProp_monotoneOn_or_antitoneOn`, `deriv_seqAvgReward_nonpos_iff_zero`, `deriv_seqAvgReward_zero_nonpos_iff`, `deriv_seqAvgReward_singleton` | Formalized |
| Theorem 3.3 (`pathwise_thm`) & Appendix C (`AppB`) | `arrivalFree_acyclic_hitting`, `pathwise_thm_arrivalFree`, `pathwise_thm`, `cyclicCounterexample_refutes_pathwise_thm` | Repaired under `IsTree ∨ M ≤ 1`; unconditional $\|N\|$-bound proved; cyclic counterexample logged in `## Formalization Notes` |
| Corollary 3.4 (`pathwise_corollary`) & Appendix D (`AppC`, $M = 1$ equality iff) | `expectedSwitchTime_le_numIntermediateStages`, `pathwise_corollary`, `cyclicCounterexample_refutes_pathwise_corollary` | Repaired under `IsTree ∨ M ≤ 1`; unconditional $\|N\|$-bound proved; cyclic counterexample logged in `## Formalization Notes` |
| Theorem 3.5 (`homogeneous_thm`) & Appendix E (`App_homsystem`, Properties (i)–(ii)) | `IsHomogeneous`, `homogeneous_kStop_serves_nonempty`, `homogeneous_kStop_ae_infinite_visits`, `homogeneous_kStop_isStable`, `homogeneous_kStop_eq_max_queue`, `completeInvariants_all`, `homogeneous_kStop_stepExpect_eq_optVal`, `homogeneous_kStop_isOptimal`, `homogeneous_thm` | Formalized (covers all $d \ge 1$, including $d = 1$ empty stay) |
| Section 3.3 $(K \text{ from } L)$-stop heuristic | `kFromLImpartialPolicy`, `kFromLStratifiedPolicy`, `card_nodupSeqsOfFinset`, `card_nodupSeqsOfFinset_eq_div_factorial`, `card_candidateSeqs_filter_of_mem_intermediateStages`, `kFromLImpartialPolicy_numDemandPoints`, `kFromLStratifiedPolicy_numDemandPoints` | Formalized |
| Joint non-vacuity witnesses | `tree4_joint_witness`, `homComplete_joint_witness`, `cyclicCounterexample_standing_witness` | Formalized |

Sections 1 (`fig1` motivating illustration), 3.3 (`sec33_fig` 8-node example), 4 (`sec:numerical`, Figures 4–5, numerical experiments), and 5 (`sec:conclusions`), as well as Appendices F–H (`AppD`–`AppF`, parameter sampling and simulation/DP feasibility protocols), contain background motivation, numerical experiments, and concluding remarks without additional mathematical theorems.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2509_06578'
lake exe axioms --module 'Papers.arxiv_2509_06578'
```
