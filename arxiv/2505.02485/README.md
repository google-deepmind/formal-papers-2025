# Integrating Column Generation and Large Neighborhood Search for Bus Driver Scheduling with Complex Break Constraints

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, regulatory shift model, Branch-and-Price
master problem, Resource-Constrained Shortest Path Problem (RCSPP) pricing network and label-setting
dominance theory, subproblem dimensionality reductions, and Adaptive Large Neighborhood Search
(ALNS) + Column Generation integration from:

> Lucas Kletzander, Tommaso Mannelli Mazzoli, Nysret Musliu, and Pascal Van Hentenryck,
> *"Integrating Column Generation and Large Neighborhood Search for Bus Driver Scheduling with
> Complex Break Constraints"*, `arXiv:2505.02485v1` (*Journal of Artificial Intelligence Research*
> 85 (2026) 44:1–44:37, DOI: https://doi.org/10.1613/jair.1.19027).

## Scope

All declarations live in `namespace Papers.arxiv_2505_02485` and are verified under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms, zero external
megatheorems, and zero unproved hypotheses.

- **Formalized mathematical content (Sections 3–7)**:
  - **Section 3 (Problem Definition)**: Bus legs, strict lexicographic start-time/tour total order
    (Lemma 1), partition-based schedules (`Finpartition`), inter-leg passive ride, tour changes,
    3-hour shift splits, window-trimmed unpaid/centered rest (`windowTrimmedRest_eq_min_sub_max`),
    driving-block and working-time rest regulations, shift cost, global objective (Equation 1),
    shift-cost lower bound, and a multi-shift benchmark feasibility witness.
  - **Section 4.1, 4.3, 4.4 (Master Problem, Branching, Lagrangian Bound)**: Set-partitioning IP
    and LP relaxation (Equations 2–4), primal-dual decomposition, column generation global LP/IP
    optimality, Branch-and-Price pruning by bound, consecutive-arc fractional branching cutoff and
    partition exclusivity, and the root-node Lagrangian lower bound (including a 3-leg sharpness
    witness for $\kappa = \lfloor O(\mathrm{RMP}) / \mathrm{minCost} \rfloor$).
  - **Section 4.2 (Pricing Subproblem & Dominance)**: Base RCSPP network, topological acyclicity,
    3-hour backward-reachability extended network (`ExtRCSPPNode`, `extRCSPPPathEquiv`), exactness
    of window-trimmed rest along extended walks (`extWindowRest_eq_exact`), node/arc costs
    (Equations 5–11), 12-component resource labels and extension equations (Equations 12–25),
    bidirectional equivalence between feasible shifts and accepted extended walks with exact shift
    reduced costs (`extRCSPP_shift_equivalence`), single-graph and partitioned dominance criteria,
    and repaired label-setting Pareto optimality (`labelSetting_pricing_optimal`).
  - **Section 4.5 (Handling the Subproblem Dimensionality)**: Three-regime subproblem partitioning
    (`RestBreakRegime`, sparse base-graph `noRest30_subgraph_equivalence`, `bc30`-free
    `uncentered_subgraph_sound_and_exact`, `centered_subgraph_equivalence`, staged multi-column
    stopping), backward DP reduced-cost upper bound (`minSuffixDelta`,
    `backward_cost_bound_discard_sound`, tightness `exists_walk_eq_minSuffixDelta`), exponential
    arc-cost throttling (`100 * 2^k`, 30-minute break calibration, stage monotonicity, finite
    completeness), Bentley's multidimensional divide-and-conquer reduction, two-stage forward +
    reverse Pareto elimination (`twoStageEliminate_pairwise_nonDom`,
    `exists_dominates_of_mem_twoStageEliminate`), cyclic $\ell \bmod k$ $k$-d trees with subtree
    bounding boxes $u_r$ (`kdTree_boundingBox_prune_sound`, `kdIsDominated_iff`), and end-to-end
    partitioned column generation global optimality (`partitioned_cg_global_optimality`,
    `partitioned_cg_integral_global_optimality`).
  - **Sections 5–7 (ALNS, CG–LNS Integration, Evaluation Definitions)**: Induced sub-instances,
    schedule destroy-and-repair recombination with additive objective difference, uniform /
    cost-weighted / tour-remover destroy operators (with a witness exceeding $k$), dynamic
    sub-problem size controller, roulette-wheel selection and adaptive operator weight updates
    (Equations 26–27), column storage and sub-problem column reuse (Equations 28–29), global
    background MIP `argmin` update and multi-cycle warm-start monotonicity, full-vs-best storage
    dominance (and strict separation witness), the seven LNS integration variants (Table 2),
    greedy `500`-threshold assignment, and the relative optimality gap `GAP(x)` (Equation 30).
- **Non-theorem experimental reporting**: Empirical CPU runtimes, Gurobi vs. CPLEX memory
  comparisons, and benchmark summary tables/plots in Section 7 are experimental measurements rather
  than mathematical theorems; all underlying mathematical definitions and metrics used in Section 7
  are formalized.
- **Formalization notes**: Four genuine-carrier counterexamples and their proved adjusted formulations (for
  Equation 15's $\mathit{dc}_y$ reset, $\mathit{b15}/\mathit{b20}$ dominance, $s_x < 180$ span
  dominance, and left-branch outgoing-only arc removal) are documented in `## Formalization Notes`.

## Module Map

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2505_02485.lean` | Umbrella module re-exporting all formalization modules |
| `Papers/arxiv_2505_02485/Problem.lean` | Section 3 problem model, Lemma 1 total order, regulations, Eq. (1) objective, benchmark witness |
| `Papers/arxiv_2505_02485/MasterBranchPrice.lean` | Section 4.1 Eqs. (2)–(4) master IP/LP, CG optimality, Section 4.3 branching, Section 4.4 Lagrangian bound |
| `Papers/arxiv_2505_02485/SubproblemGraph.lean` | Section 4.2 RCSPP network, 3-hour extended graph, branching arc filters, Eqs. (5)–(11) costs |
| `Papers/arxiv_2505_02485/Subproblem.lean` | Sections 4.2.2–4.2.3 Eqs. (12)–(25) label extension, `extRCSPP_shift_equivalence`, Eq. (15) counterexample |
| `Papers/arxiv_2505_02485/SubproblemDominance.lean` | Sections 4.2.4 & 4.5.1 label dominance, shift-level counterexamples, repaired Pareto optimality |
| `Papers/arxiv_2505_02485/SubproblemPartitioning.lean` | Sections 4.5.1–4.5.3 3-regime partitioning, backward DP cost bound, exponential arc throttling |
| `Papers/arxiv_2505_02485/SubproblemImprovements.lean` | Section 4.5.4 Bentley D&C, two-stage Pareto filter, $k$-d trees with $u_r$ bounds, CG synthesis |
| `Papers/arxiv_2505_02485/LNSIntegration.lean` | Sections 5–7 ALNS, sub-instances, Eqs. (26)–(30), column storage, background MIP, 7 LNS variants |

## Formalization Notes

**Paper**: Lucas Kletzander, Tommaso Mannelli Mazzoli, Nysret Musliu, Pascal Van Hentenryck,
*"Integrating Column Generation and Large Neighborhood Search for Bus Driver Scheduling with
Complex Break Constraints"*, `arXiv:2505.02485v1` (published in *Journal of Artificial Intelligence
Research* 85 (2026) 44:1–44:37, DOI: `10.1613/jair.1.19027`).

Below are four compiled formulas or graph-filtering specifications in `arXiv:2505.02485v1`
(`main_arxiv.tex`) for which genuine `BDSPInstance` counterexamples exist under the paper's
standing assumptions, together with the corresponding Lean 4 counterexample theorems and repaired
formulations proved in `namespace Papers.arxiv_2505_02485`.

1. **Driving-block counter reset in Equation (15) (`\label{eq:dcy}`, Section 4.2.2,
   `main_arxiv.tex` lines 561–564)**
   - *Compiled formula*: Equation (15) sets $\mathit{dc}_y = 0$ whenever $\mathit{rd}_y$ holds on
     an arc $(i, j)$ entering leg $j$, and $\mathit{dc}_x + \mathit{drive}_j$ otherwise.
   - *Counterexample*: When a qualifying driving break occurs immediately before leg $j$, leg $j$
     itself begins a new continuous driving block of duration $\mathit{drive}_j$. Setting
     $\mathit{dc}_y = 0$ omits the driving duration of leg $j$ from that block, allowing a
     subsequent leg chain whose combined continuous driving exceeds $D_{\max}^{\text{block}} = 240$
     minutes to pass all node-validity checks. Theorem
     `Papers.arxiv_2505_02485.eq15_literal_accepts_infeasible_shift` (`Subproblem.lean`)
     constructs a globally feasible 3-leg `BDSPInstance` (`IsFeasibleSolution I
     (singletonSolution I)` with legs $[0, 60]$, $[90, 240]$, and $[240, 390]$ of individual
     durations $60, 150, 150 \le 240$) where the 3-leg shift ($[0, 60]$ followed after a
     $30$-minute break by $[90, 240]$ and $[240, 390]$) is accepted by `extendLabelLiteral`
     ($\mathit{dc}$ resets to $0$ at $[90, 240]$ and reaches $150 \le 240$ at $[240, 390]$) yet
     violates `IsFeasibleShift` ($150 + 150 = 300 > 240$ continuous driving in the second block).
   - *Amended formulation*: `extendLabel` sets $\mathit{dc}_y = \mathit{drive}_j$ on reset,
     proved equivalent to `IsFeasibleShift` in `pathTargetLabel_eq_shift_and_accepts_iff` and
     `extRCSPP_shift_equivalence`.

2. **Split driving-break counters $\mathit{b15}, \mathit{b20}$ in Section 4.2.4 & Section 4.5.1
   dominance (`main_arxiv.tex` lines 694, 716)**
   - *Compiled condition*: Label $x$ dominates label $y$ only under the inequalities
     $\mathit{b20}_x \ge \mathit{b20}_y$ and $\mathit{b15}_x \ge \mathit{b15}_y$.
   - *Counterexample*: Because Equation (14) triggers a driving-block reset and
     clears $\mathit{b15} = \mathit{b20} = 0$ as soon as a second $15$-minute break arrives
     ($\mathit{b15} \ge 1$ followed by a $15$-minute gap), a label $x$ with strictly larger
     $\mathit{b15}_x = \mathit{b20}_x = 1 > 0 = \mathit{b15}_y = \mathit{b20}_y$ can reset
     prematurely on the next leg and then accumulate $250 > 240$ minutes of continuous driving
     across two subsequent legs, whereas $y$ accumulates its first break on the next leg and resets
     at the later gap (staying $\le 170 \le 240$ throughout). Theorem
     `Papers.arxiv_2505_02485.dominatesSingleGraph_b15_counterexample`
     (`SubproblemDominance.lean`) exhibits a globally feasible 5-leg `BDSPInstance` with valid
     RCSPP paths, node-valid prefix labels, and $s_x = s_y$ where $x$ dominates $y$ under both
     `DominatesSingleGraph` and `DominatesPartitioned`, the extension of $y$ is a globally feasible
     shift (`IsFeasibleShift`), and the extension of $x$ is infeasible.
   - *Amended formulation*: Require $\mathit{b15}_x = \mathit{b15}_y$ and
     $\mathit{b20}_x = \mathit{b20}_y$ (`DominatesSingleGraphRepaired` and
     `DominatesPartitionedRepaired`).

3. **Shift-span inequality $s_x \le s_y$ inside the initial 3-hour window in Section 4.2.4 &
   Section 4.5.1 dominance (`main_arxiv.tex` lines 694, 716)**
   - *Compiled condition*: Label $x$ dominates label $y$ under $s_x \le s_y$ without restricting
     $s_x < 180$.
   - *Counterexample*: Equations (21) and (23) trim rest breaks by subtracting
     $\max(120 - s_x, 0)$ (for unpaid rest $u$) and $\max(180 - s_x, 0)$ (for centered $30$-minute
     rest $\mathit{bc30}$), both of which are increasing in $s_x$ on $[0, 180]$. Consequently, a
     smaller span $s_x < s_y < 180$ suffers strictly more front-window trimming on an upcoming
     rest break. Theorem `Papers.arxiv_2505_02485.dominatesSingleGraph_span_counterexample`
     (`SubproblemDominance.lean`) constructs a globally feasible 5-leg `BDSPInstance` with valid
     RCSPP paths, node-valid prefix labels, $\mathit{b15}_x = \mathit{b15}_y = 0$, and
     $\mathit{b20}_x = \mathit{b20}_y = 0$ where prefix $x$ ($s_x = 140$) dominates prefix $y$
     ($s_y = 155$) under both `DominatesSingleGraph` and `DominatesPartitioned`, yet the common
     suffix gives $y$ a centered $30$-minute break (`hasCenteredRest30`, `unpaidCap = 90`, working
     time $600 \le 600$, `IsFeasibleShift`) while $x$'s break is trimmed to $15 < 30$ minutes
     inside the 3-hour window (`unpaidCap = 60`, working time $615 > 600$, infeasible).
   - *Amended formulation*: Require $s_x = s_y \lor 180 \le s_x$ (`DominatesSingleGraphRepaired`
     and `DominatesPartitionedRepaired`), proved invariant under arbitrary suffix propagation in
     `extendLabel_preserves_dominatesPartitionedRepaired`,
     `extendExtLabel_preserves_dominatesPartitionedRepaired`, and
     `propagateWalk_preserves_dominatesPartitionedRepaired`, and pricing-optimal in
     `labelSetting_pricing_optimal`.

4. **Left-branch RCSPP arc removal in Section 4.3 (`Branching`, `main_arxiv.tex` line 700)**
   - *Compiled specification*: For a branched leg pair $(i, j)$, the master left branch removes all
     columns containing $i$ or $j$ without $(i, j)$ consecutively, and states for the pricing
     graph: *"In the RCSPP graph all outgoing arcs from $i$ except for the one connecting to $j$
     are removed."*
   - *Counterexample*: Removing only outgoing arcs from $i$ other than $(i, j)$
     (`hasLeftBranchArcLiteral`) still admits paths that visit $j$ without ever visiting $i$ (for
     example $\text{source} \to j \to \text{target}$). Theorem
     `Papers.arxiv_2505_02485.leftBranchArcLiteral_accepts_non_leftBranchShift`
     (`SubproblemGraph.lean`) proves on the 3-leg `lagrangianNuanceInstance` that $[j]$ traverses
     only arcs satisfying `hasLeftBranchArcLiteral I i j` while violating `IsLeftBranchShift I i j`.
   - *Amended formulation*: `hasLeftBranchArc` removes both outgoing arcs from $i$ other than
     $(i, j)$ and incoming arcs to $j$ other than $(i, j)$, proved equivalent to
     `IsLeftBranchShift` across all shift paths in `shiftPathNodes_isChain_hasLeftBranchArc_iff`.

## Source & Attribution

- **Title**: *Integrating Column Generation and Large Neighborhood Search for Bus Driver Scheduling with Complex Break Constraints*
- **Author(s)**: Lucas Kletzander, Tommaso Mannelli Mazzoli, Nysret Musliu, Pascal Van Hentenryck
- **Copyright**: Copyright © 2025 Lucas Kletzander, Tommaso Mannelli Mazzoli, Nysret Musliu, Pascal Van Hentenryck (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.02485 (`arXiv:2505.02485v1`); DOI: https://doi.org/10.1613/jair.1.19027; Journal of Artificial Intelligence Research 85 (2026) 44:1-44:37
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
