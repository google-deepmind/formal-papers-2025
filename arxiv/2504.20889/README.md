# Formalization of *A Decision Diagram Approach for the Parallel Machine Scheduling Problem with Chance Constraints* (`arXiv:2504.20889v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of the mathematical formulations, decomposition valid inequalities, decision diagram (`DD-LJ`, `DD-JS`, `BDD-CAP`, `MDD-CAP`) constructions, cut-generation algorithms (`No-Good`, `IIS`, and Lozano–Smith Benders cuts), node-count analyses, metric-space setup triangle inequality, and worked examples from:

> Nicolás Casassus, Margarita Castro, and Gustavo Angulo, *"A Decision Diagram Approach for the Parallel Machine Scheduling Problem with Chance Constraints"*, `arXiv:2504.20889v1` (submitted 2025-04-29).

All formalized paper results and supporting `PaperLib` optimization modules verify strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no extra axioms, and no conjectural hypotheses.

## Formalization Notes

The notes below record mathematical statement discrepancies between the literal LaTeX displays in the source archive (`arXiv:2504.20889v1`) and the amended formulations required for equivalence under the paper's standing assumptions. Every discrepancy below is accompanied by a compiling Lean 4 counterexample on genuine CC-PMSP carriers satisfying all standing assumptions, together with a proved repair.

All line numbers and labels refer to `sections-body.tex` and `sections-appendix.tex`.

---

### 1. Integer-Programming Subproblem (`\label{SubProblemIP}`, `sections-body.tex:171–182`)

1. **Dummy-node degree sums omitting self-arc `0 → 0`**:
   In `sections-body.tex:174–175`, the subproblem IP writes
   $$\sum_{k \in \mathcal{J}} y_{0k}^{m\omega} = 1, \qquad \sum_{j \in \mathcal{J}} y_{j0}^{m\omega} = 1$$
   (sums over $\mathcal{J}$ instead of $\mathcal{J} \cup \{0\}$ as in `\label{DummyConstr:1}`–`\label{DummyConstr:2}` at lines 102–103). When a machine $m$ receives zero jobs ($\hat{x}_{jm} = 0$ for all $j$), no flow can exit or enter dummy node `0` through $\mathcal{J}$, making the literal subproblem IP infeasible even for $z = 0$, whereas the base subproblem `IsMachineSCFScheduleFeasible` is satisfied by $y_{00} = 1$.
   - **Counterexample**: `emptyMachine_fails_literalSubproblemIP` (`Papers/arxiv_2504_20889/DecompositionIP.lean`).
   - **Formalization**: Summations over `Option J` ($\mathcal{J} \cup \{0\}$) in `MachineSchedulingProblem.IsRepairedSubproblemIPFeasible` (`Papers/arxiv_2504_20889/DecompositionIP.lean`).

2. **Upper flow bound `(T - t_j^ω) y_{jk}^{mω}` vs. `T y_{jk}^{mω}`**:
   In `sections-body.tex:177`, the big-$M$ time-limit constraint writes
   $$u_{jk}^{m\omega} - y_{jk}^{m\omega}(T - t_j^{\omega}) \le M(1 - z).$$
   Along the last job-to-dummy arc $(j, 0)$, flow conservation (`\label{UDefinition}`, line 118) sets $u_{j0}^{m\omega} = u_{\mathrm{in}} + t_j^\omega + d_{j0}^\omega$, which can equal $T$ when $T$ is tight; replacing $T y_{jk}^{m\omega}$ from `\label{LimitTimeConstr:2}` (line 119) by $(T - t_j^\omega) y_{jk}^{m\omega}$ falsely rejects valid schedules with $z = 1$ even on a single job ($t_0 = 2$, $d = 0$, $T = 3$).
   - **Counterexample**: `literalSubproblemIP_rejects_feasible_singleJob` (`Papers/arxiv_2504_20889/DecompositionIP.lean`).
   - **Formalization**: `u a b ≤ P.avail * y a b + P.bigM * (1 - z)` in `MachineSchedulingProblem.IsRepairedSubproblemIPFeasible`, proved equivalent to `IsMachineSCFScheduleFeasible` at $z = 1$ in `isRepairedSubproblemIPFeasible_one_iff` (`Papers/arxiv_2504_20889/DecompositionIP.lean`).

---

### 2. Deterministic Equivalent Model (`\label{Deterministic}`, `sections-appendix.tex:18–59`)

1. **Uncoupled scenario indicators $z^\omega$**:
   In `sections-appendix.tex:23` and lines 34–59 (`\label{MTZConstr:1}`–`\label{SCFConstr:3}`), the scenario feasibility indicators $z^\omega$ appear only in $\sum_\omega p^\omega z^\omega \ge 1 - \varepsilon$ and do not enter the per-scenario MTZ or SCF constraints, forcing every scenario $\omega \in \Omega$ to be scheduled within $T$ instead of at least $1 - \varepsilon$ probability mass.
   - **Counterexample**: `literalDetEqMTZ_rejects_feasible_uncoupled_z` (`Papers/arxiv_2504_20889/DecompositionIP.lean`).

2. **Missing nonnegativity on dummy-incident SCF flows (`\label{SCFConstr:3}`, `sections-appendix.tex:53–57`)**:
   Constraint `\label{SCFConstr:3}` states $u_{jk}^{m\omega} \ge 0$ only for $j, k \in \mathcal{J}$ (omitting `0`, unlike `\label{NonNegativity:2}` at `sections-body.tex:120`), allowing $u_{0j}^{m\omega} < 0$ to absorb excess duration and satisfy the literal SCF constraints on an infeasible instance ($t_0 = 5 > T = 1$).
   - **Counterexample**: `literalDetEqSCF_accepts_infeasible_negative_source_flow` (`Papers/arxiv_2504_20889/DecompositionIP.lean`).
   - **Formalization**: Big-$M$ activation by $(1 - z^\omega)$ and nonnegativity over all `Option J × Option J` pairs in `IsRepairedDetEqSCFFeasible` and `IsRepairedDetEqMTZFeasible`, proved equivalent to `IsWeightedCCPFeasible` in `isWeightedCCPFeasible_iff_exists_repairedDetEqSCF` and `isWeightedCCPFeasible_iff_exists_repairedDetEqMTZ` (`Papers/arxiv_2504_20889/DecompositionIP.lean`).

---

### 3. Master Valid Inequalities & Augmentations

1. **Scenario relaxation minimum over `J` vs. `Option J` (`\label{eq:scenario-relaxation}`, `sections-body.tex:217`)**:
   In `sections-body.tex:217`, the scenario relaxation sums $t_j^\omega + \min_{k \in \mathcal{J}} d_{jk}^\omega$. If self-setup $d_{jj}^\omega > 0$ and the job appears last on the machine (paying return setup $d_{j0}^\omega < \min_{k \in \mathcal{J}} d_{jk}^\omega$), the literal inequality can fail for a feasible schedule unless either $d_{jj}^\omega = 0$ (`isScenarioRelaxationFeasible_of_seq`, `isScenarioRelaxationFeasible_of_scf`) or the minimum ranges over $\mathcal{J} \cup \{0\}$ (`IsOptScenarioRelaxationFeasible`, valid without any $d_{jj}^\omega = 0$ assumption).
   - **Counterexample**: `seqFeasible_not_literalScenarioRelaxation_of_pos_selfSetup` (`Papers/arxiv_2504_20889/MasterValidIneqs.lean`).

2. **Master Scenarios fixing $\mathcal{Q}(x, \omega, m) = 1$ across $\Omega^{MS}$ (`\label{MasterScenarios:2}`, `sections-appendix.tex:92`)**:
   While `\label{MasterScenarios:1}` permits up to $\lfloor \varepsilon |\Omega| \rfloor$ violated scenarios inside $\Omega^{MS}$ (of size $\lfloor \varepsilon |\Omega| \rfloor + 1$), `\label{MasterScenarios:2}` enforces $\mathcal{Q}(x, \omega, m) = 1$ unconditionally for *every* $\omega \in \Omega^{MS}$, eliminating feasible and optimal CC-PMSP solutions whenever a scenario in $\Omega^{MS}$ belongs to the allowed violation budget.
   - **Counterexample**: `literalMasterScenarios_rejects_weightedCCPFeasible` (`Papers/arxiv_2504_20889/MasterValidIneqs.lean`).
   - **Formalization**: Gate feasibility for $\omega \in \Omega^{MS}$ by $z^\omega = 1$ (`IsRepairedMasterScenariosFeasible`), proved sound in `exists_isRepairedMasterScenariosFeasible_of_isWeightedCCPFeasible` (`Papers/arxiv_2504_20889/MasterValidIneqs.lean`).

---

### 4. Decision-Diagram Arc Costs (`DD-LJ`, `DD-JS`, `BDD-CAP`, `MDD-CAP`)

1. **`DD-LJ` and `DD-JS` single-job priority overlap (`\label{DD-LJ:FuncionCosto}`, `sections-body.tex:284–290`; `\label{FuncionCostoMDDCT}`, `sections-body.tex:316–322`)**:
   Both piecewise displays place the root-exit branch ($\mathrm{out}(a) = \hat{r}$) ahead of the terminal-entry branch ($\mathrm{in}(a) = \hat{t}$). When $|\mathcal{J}^m| = 1$, the single arc $a = (\hat{r}, \hat{t})$ satisfies both conditions simultaneously, so the literal branch order assigns cost $t_j^\omega$ and omits the return setup $d_{j0}^\omega$.
   - **Counterexamples**: `literalDDLJStageCost_k_one_ne_seqTime` / `literalDDLJ_k_one_counterexample` (`DD-LJ`), and `literalDDJSArcCost_k_one_counterexample` (`DD-JS`) (`Papers/arxiv_2504_20889/SubproblemDD.lean`).
   - **Formalization**: Add `(if src = root then 0 else d_{last,j}) + t_j + (if target = terminal then d_{j,0} else 0)` independently (`ddLJStageCost`, `ddJSArcCost`), proved exact in `ddLJ_ddNodeDist_terminal_le_iff_isMachineSeqFeasible` and `ddJSArcCost_terminal_le_iff` (`Papers/arxiv_2504_20889/SubproblemDD.lean`).

2. **`BDD-CAP` and `MDD-CAP` arc cost formulas (`\label{BDD:FuncionCosto}`, `sections-appendix.tex:176–184`; `\label{MDD:FuncionCosto}`, `sections-appendix.tex:220–227`)**:
   In both capacitated-DD cost displays:
   - On non-assignment stop arcs $a \in \mathcal{A}_0$, the literal text evaluates setup from the dummy arc value $\mathrm{val}(a)$ ($0$ in `BDD-CAP` / $\hat{t}$ in `MDD-CAP`) rather than from the last assigned job $\mathsf{s}_{\mathrm{last}}(\mathrm{out}(a))$ to dummy node $0$.
   - On assignment arcs $a \in \mathcal{A}_1$, the root/terminal guards swap $\mathrm{out}(a) = \hat{r}$ and $\mathrm{in}(a) = \hat{t}$ (and overlap when $|\mathcal{J}| = 1$).
   - Additionally, in `BDD-CAP`, an assignment arc $a \in \mathcal{A}_1$ before layer $|\mathcal{J}|^2$ can still be the *last* job assigned in position $p = |\mathcal{J}|$ (followed only by uncapacitated skips in the final position block), requiring $d_{j,0}^\omega$ whenever position $p = |\mathcal{J}|$ rather than only at layer $|\mathcal{J}|^2$; and when skipping earlier jobs leaves $\mathsf{s}_{\mathrm{last}}(\mathrm{out}(a)) = -1$, no initial setup is paid.
   - **Counterexamples**: `literalBddCapArcCost_counterexample` (`Papers/arxiv_2504_20889/BDDCap.lean`) and `literalMddCapArcCost_counterexample` (`Papers/arxiv_2504_20889/MDDCap.lean`).
   - **Formalization**: `bddCapArcCost` (`BDDCap.lean`) and `mddCapArcCost` (`MDDCap.lean`), each proved to match `seqTime` via exact path-to-sequence bijections (`bddCapPathSeqEquiv`, `mddCapPathSeqEquiv`).

---

### 5. Subsequence Monotonicity, IIS Prefix Criteria, and Node-Count Bounds

1. **Return-setup dominance needed for No-Good/IIS cut validity and subsequence monotonicity (`sections-body.tex:191, 356–478`)**:
   Even when execution times and setups are nonnegative and job-to-job setups obey the triangle inequality, dropping a job from a sequence need not decrease total completion time (and an infeasible subset $S$ need not make every superset infeasible) unless return-to-dummy setups satisfy $d_{a,0}^\omega \le d_{a,b}^\omega + t_b^\omega + d_{b,0}^\omega$ (note that `metricSetupTime` in Section 7.1 satisfies this automatically). Without return-setup dominance, a schedule-infeasible singleton `{0}` can admit a feasible superset `{0, 1}`, so the master cut `x_{0,m} \le 1 - z^\omega` need not hold.
   - **Counterexample**: `noGoodCut_not_valid_without_return_dominance` (`Papers/arxiv_2504_20889/ScheduleCuts.lean`).
   - **Formalization**: Validity of No-Good and IIS master cuts holds under nonnegativity, job-to-job triangle subadditivity, and return-setup dominance (`noGoodCut_valid_and_blocks` in `ScheduleCuts.lean`; `exists_iisCut_valid_and_blocks` in `IISCuts.lean`).

2. **Strict positive return setups in `alg:iisddlj` and `alg:iisddjs` (`sections-body.tex:362–474`)**:
   Intermediate layers $\mathcal{L}_l$ ($l < |\mathcal{J}^m| + 1$) evaluate prefix scheduling costs (`seqPrefixTime`, omitting return setup $d_{j,0}^\omega$), whereas true machine feasibility depends on `seqTime` (including $d_{j,0}^\omega$). Consequently, when $d_{j,0}^\omega > 0$, both `alg:iisddlj` and `alg:iisddjs` can overlook an infeasible smaller subset whose prefix time is $\le T$ (while its full time including $d_{j,0}^\omega$ exceeds $T$) and output a non-minimal superset instead (though the emitted cut remains valid for the master problem under return-setup dominance). When $d_{j,0}^\omega = 0$ for all $j$, the outputs match `IsScheduleIIS` exactly.
   - **Counterexample**: `counterexample_iisDDJS_not_iis_of_pos_return` and `counterexample_pos_return_problem_instance` (`Papers/arxiv_2504_20889/IISCuts.lean`).
   - **Formalization**: Exact equivalence `mem_iisDDJS_iff_isScheduleIIS_of_setup_none_eq_zero` when `∀ j, setup j none = 0`, and general characterization as inclusion-minimal prefix/terminal-infeasible subsets `mem_iisDDJS_iff` (`Papers/arxiv_2504_20889/IISCuts.lean`).

3. **`DD-LJ` and `MDD-CAP` node count vs. `k!` (`sections-appendix.tex:346`)**:
   In `sections-appendix.tex:346`, the maximum node counts of `DD-LJ` (with $B$ jobs) and `MDD-CAP` (with $|\mathcal{J}|$ jobs) are bounded above by $B!$ and $|\mathcal{J}|!$, respectively. Exact enumeration over all layers yields $|N| = k(2^{k-1} - 1) + 2$, which satisfies $|N| \le k!$ for all $k \ge 5$ (including all experimental sizes $B \in \{10, 12, 14\}$ and $|\mathcal{J}| \in \{6, 8\}$ in `subsec:Parameters` and `Asub:NetworkFlowResults`), whereas for small job counts $1 \le k \le 4$ it strictly exceeds $k!$ ($2 > 1$, $4 > 2$, $11 > 6$, $30 > 24$; e.g., the paper's own 3-job example `Example:DD-LJ` has 11 nodes $> 3! = 6$).
   - **Counterexamples**: `factorial_lt_card_topDownNode_ddLJ_of_le_four` (`Papers/arxiv_2504_20889/SubproblemDD.lean`) and `factorial_lt_card_mddCapNode_of_le_four` (`Papers/arxiv_2504_20889/MDDCap.lean`).
   - **Verified range**: `card_topDownNode_ddLJ_le_factorial` (`5 ≤ |S₀|`) and `card_mddCapNode_le_factorial` (`5 ≤ |J|`). Also, for `BDD-CAP`, the node count upper bound $2^{n^2}$ (`card_bddCapNode_le`) holds for all $n \ge 1$ and is sharp at $n = 0$ (`card_bddCapNode_zero : Fintype.card (BDDCapNode 0) = 2 > 2^0`).

---

### 6. Dual Network Flow Weak Duality on `BDD-CAP` (`\label{FlujoEnRedesDual}`, `sections-appendix.tex:278–283`)

1. **Missing dual constraints on uncapacitated skip arcs in `BDD-CAP`**:
   In `sections-appendix.tex:279–280`, the dual problem `\label{FlujoEnRedesDual}` states reduced-cost inequalities $\pi_n - \pi_{n'} + \sum_{q \in \mathcal{U}_a} \alpha_{aq} \le c(a, \omega)$ for $a \in \mathcal{A}_1$ and $\pi_n - \pi_{n'} + \sum_{q \in \mathcal{U}_a} \beta_{aq} \le c(a, \omega)$ for $a \in \mathcal{A}_0$, omitting the constraint $\pi_n - \pi_{n'} \le c(a, \omega)$ for uncapacitated arcs $a \notin \mathcal{A}_1 \cup \mathcal{A}_0$. For `MDD-CAP`, every arc is capacitated ($\mathcal{A} = \mathcal{A}_1 \cup \mathcal{A}_0$), so this omission has no effect (`isLiteralDualDDNetworkFlow_mddCapDD_iff`). For `BDD-CAP`, skip arcs are uncapacitated, so omitting their reduced-cost constraints allows arbitrarily large dual objectives violating weak duality and cutting off feasible schedules.
   - **Counterexample**: `literalDualDDNetworkFlow_bddCapDD_counterexample` (`Papers/arxiv_2504_20889/NetworkFlowCuts.lean`).
   - **Formalization**: Include $\pi_{\mathrm{out}(a)} - \pi_{\mathrm{in}(a)} \le c(a)$ for uncapacitated arcs (`IsSchedulingDualFlow` in `Papers/arxiv_2504_20889/CapacitatedDD.lean`, bridged via `isDualDDNetworkFlow_toLozanoSmithDD` to `Optimization.DecisionDiagram.IsDualDDNetworkFlow` in `PaperLib/Optimization/DecisionDiagram/CapacitatedFlow.lean`), restoring weak duality and valid dominance of all three Benders cut strategies (`bddCap_masterBendersCut_dominance_and_validity`, `NetworkFlowCuts.lean`).

## Source & Attribution

- **Title**: *A Decision Diagram Approach for the Parallel Machine Scheduling Problem with Chance Constraints*
- **Author(s)**: Nicolás Casassus, Margarita Castro, Gustavo Angulo
- **Copyright**: Copyright © 2025 Nicolás Casassus, Margarita Castro, Gustavo Angulo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.20889 (`arXiv:2504.20889v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Empirical Material

- **Formalized mathematical content**: Every mathematical formulation, valid inequality, decision-diagram model, DP compilation, cut-generation algorithm, complexity bound, metric-space setup property, and worked example compiled in `Paper.tex`, `sections-body.tex` (Sections 2–6 and Section 7.1 triangle-inequality setup construction), and `sections-appendix.tex` (Appendices A–F.2 and the node-count bounds in Appendix F.3) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Empirical / computational benchmarks excluded**: Sections 7.1–7.6 (synthetic log-normal/half-normal instance sampling, empirical `T` and big-$M$ calibration, Python/Gurobi solver runtime tables `tab:SummaryResults`–`tab:MachineResults`, profile plot figures `img:SummaryResults`–`img:EqualProfilePlot`) and Appendices F.3–G (`tab:SummaryResultsLozano`–`tab:SummaryResultsLozano2` and per-dataset benchmark tables) report computational experiments rather than mathematical theorems and are not formalized.
- **Worked diagram images**: The four PNG diagram illustrations (`Img/DD-LJ-Tesis.png`, `Img/DD-JS-Tesis.png`, `Img/BDD-CAP.png`, `Img/MDD-CAP.png`) referenced in TeX are not present in the source bundle, while the complete diagram definitions, states, arcs, costs, and worked three-job examples in the compiled TeX text and equations are formalized in full.

## Module Map

Root umbrella module: `Papers/arxiv_2504_20889.lean` (`Papers.arxiv_2504_20889`).

### Paper Modules (`Papers/arxiv_2504_20889/`)

| Module | Source Coverage | Key Contents |
|:--- |:--- |:--- |
| `Formulation.lean` | §§2, 3; §4 (`MasterProblem`); App. A | Generic binary CCP (`IsGenericMeasureCCPFeasible`), `MachineSchedulingProblem`, `seqTime`, SCF (`IsSCFSubproblem`) & MTZ (`IsMTZSubproblem`) equivalences with duplicate-free job sequences (`isMachineSCFScheduleFeasible_iff_seq`, `isMachineMTZScheduleFeasible_iff_seq`). |
| `DecompositionIP.lean` | §4 (`SubProblemIP`); App. B (`DetEq`) | Literal vs. repaired `SubProblemIP` and `DetEq` (SCF/MTZ), exact equivalences (`isWeightedCCPFeasible_iff_exists_repairedDetEqSCF`, `isWeightedCCPFeasible_iff_exists_repairedDetEqMTZ`), and 4 compiling counterexamples. |
| `MasterValidIneqs.lean` | §4.1; App. C, D | Machine permutation invariance, symmetry-breaking constraints (`IsSymmetryBrokenAssign`, optimality theorems, `5 × 3` example), scenario relaxation (`minOptSetup` & `minJobSetup`), Master Scenarios, and Optimistic Scenario validity. |
| `SubproblemDD.lean` | §5; App. E | `ddLJStagedDP` / `ddJSStagedDP` and top-down compilations `ddLJ` / `ddJS`, repaired & literal arc costs (`ddLJArcCost`, `ddJSArcCost`), Held–Karp theorems, coarsening (`isDPCoarsening_ddLJ_ddJS`), exact node counts (`card_topDownNode_ddLJ`, `card_topDownNode_ddJS`), `k!` thresholds, and `Fin 3` examples. |
| `ScheduleCuts.lean` | §4 (`Cut`); §6 | Master schedule cuts (`IsValidScheduleCut`), subsequence monotonicity (`seqTime_le_of_sublist`), No-Good cut validity & blocking (`noGoodCut_valid_and_blocks`), return-dominance sharpness, and `DD-LJ`/`DD-JS` layerwise cost bridges. |
| `IISCuts.lean` | §§6.1–6.3 | `iisDDLJ` & `iisDDJS`, equivalence `iisDDLJ_eq_iisDDJS`, zero-return IIS exactness (`mem_iisDDJS_iff_isScheduleIIS_of_setup_none_eq_zero`), separation & cut validity, positive-return sharpness witness, and `Fin 3` worked IIS examples. |
| `CapacitatedDD.lean` | §5 (`NetworkFlow`); App. F.1–F.2 | Two-class assignment/non-assignment capacitated DDs (`SchedulingCapDD`), bridges to `Optimization.DecisionDiagram.CapacitatedDD`, and CC-PMSP Big-`M` threshold Benders cuts. |
| `BDDCap.lean` | App. F.1.1, F.3 | Position-major `BDDCapNode`/`BDDCapArc`, `bddCapDD`, `2^(n²)` node bound (`card_bddCapNode_le`, sharp at `n = 0`), repaired vs. literal costs, path-sequence equivalence `bddCapPathSeqEquiv`, and `Fin 3` example. |
| `MDDCap.lean` | App. F.1.2, F.3 | Value-major `MDDCapNode`/`MDDCapArc`, `mddCapDD`, exact node count `\|J\|*(2^(\|J\|-1)-1)+2` (`card_mddCapNode`) and `\|J\|!` comparison (`5 ≤ \|J\|` vs. `1 ≤ \|J\| ≤ 4`), repaired vs. literal costs, `mddCapPathSeqEquiv`, and `Fin 3` example. |
| `NetworkFlowCuts.lean` | §7.1; App. F.2 | Zero-integrality-gap primal network flows, literal vs. complete dual flows, terminal-zero potential normalization, forced-arc lower bounds (`optimalForcedArcPathLB`), 3-level chance-constrained Benders cut dominance & validity, metric-space setup triangle inequality, and non-vacuity witness. |

### Shared Optimization Library Modules (`PaperLib/Optimization/`)

- `PaperLib/Optimization/DecisionDiagram/Layered.lean`: Abstract arc-layered decision diagram carrier (`Optimization.DecisionDiagram.ArcLayeredDD`), layeredness and DP shortest-path exactness, bridges to `MDD` (`MDD.toArcLayeredDD`) and `LayeredDAG` (`ArcLayeredDD.toLayeredDAG`), and the concrete 2-layer diamond witness.
- `PaperLib/Optimization/DecisionDiagram/TopDown.lean`: Staged dynamic programming specification (`Optimization.DecisionDiagram.StagedDP`), top-down compilation (`topDownDD`), exactness, and state coarsening (`IsDPCoarsening`).
- `PaperLib/Optimization/DecisionDiagram/CapacitatedFlow.lean`: Lozano & Smith (2018) capacitated decision diagrams (`Optimization.DecisionDiagram.CapacitatedDD`), primal unit network flows, dual network flow weak duality, and the two-stage epigraph Benders optimality cut hierarchy (`basicEpigraphCutLHS`, `strategy1EpigraphCutLHS`, `strategy2EpigraphCutLHS`).

## Discrepancies & Repairs

See `## Formalization Notes` for all statement discrepancies observed in `arXiv:2504.20889v1`, each accompanied by a compiling counterexample under all standing CC-PMSP assumptions and a verified Lean repair.

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via:

- `lake build` and the three new `PaperLib.Optimization.DecisionDiagram.{Layered,TopDown,CapacitatedFlow}` modules
- `lake exe runLinter --no-build`
- `lake exe module-system`
- `lake exe axioms --module`
