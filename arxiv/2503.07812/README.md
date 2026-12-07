# Operational Route Planning under Uncertainty for Demand Adaptive Systems (`arXiv:2503.07812`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical formulations, structural routing properties, finite-horizon Markov Decision Process (MDP), two-stage stochastic program, sample-based scenario decomposition, Theorem 1, consensus-based heuristic, and myopic policy from Benedikt Lienkamp, Mike Hewitt, Axel Parmentier, and Maximilian Schiffer, *Operational route planning under uncertainty for Demand Adaptive Systems* (`arXiv:2503.07812`, Sections 3 and 4).

## Scope & Verification

- **Axioms**: Every theorem, counterexample, and non-vacuity witness is proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- **Scope**: Formalizes all mathematical models, structural claims, and theorems in Section 3 (*Problem description and mathematical formulations*) and Section 4 (*Methodology*):
  - Problem (1): Full-information MILP (`FullInfoFeasible`, `fullInfoOptVal`, `exists_fullInfo_optimal`, `exists_compulsoryTimes_iff`).
  - Section 3.1 structural routing claims: compulsory-stop visitation (`compStop_outFlow_eq_one`, `compStop_inFlow_eq_one`), strict positivity of route cost / negative terminal payoff `R_T(a) < 0` (`routeCost_pos`, `neg_routeCost_neg`), elementary directed tour extraction via `TauCeti.ArrowWalk` (`exists_seg_arrowWalk`, `exists_tour_arrowWalk`), and direct compulsory path feasibility (`routeFeasible_directPath`).
  - Section 3.2 dynamic MDP (Equations 2–3): terminal feasibility invariance (`policy_terminal_feasible`, `policy_terminal_feasible_of_empty`), Bellman optimality (`policyExpectedValue_le_bellmanValue`, `greedyBellmanPolicy_achieves`), and pathwise and expected full-information upper bounds (`policyPathProfit_le_fullInfoOptVal`, `bellmanValue_le_expected_fullInfo`, `fullInfo_upper_bound_from_empty`).
  - Section 4.1 two-stage stochastic program (Problems 4–5), sample-based approximation (Problem 6), Theorem 1 (`infeasible_subproblem_iff`, `infeasible_subproblem_iff_compiled`, `subproblemFeasible_zero_future_iff`, `subproblem_feasible_scenario_independent`), exact scenario decomposition Equation (7) (`sampleApproxOptVal_eq_decomp`, `sampleApproxOptVal_ne_bot`, `sampleApproxFixedOptVal_exactDecompDecision`), consensus-based heuristic Equations (9)–(10) (`consensusDecision`, `consensusDecision_uniformWeights_iff`), and myopic approach Equation (11) (`myopicDecision`, `exactDecompDecision_dirac_eq_myopic`).
- **Computational experiments**: Section 5 (*Computational analysis*, including its nine empirical Observations on Munich Stadtwerke München bus routes) and Section 6 (*Conclusion and future work*) report numerical experiments and managerial insights rather than mathematical theorems, and are outside the formalization scope.
- **Repaired discrepancies**: Two minor discrepancies in the compiled LaTeX source (the commented-out subtour elimination constraint in Problem (8) and the unnormalized threshold `|Ω|/2` in Equation (9)) are documented with formal counterexamples and repairs in [Formalization Notes](#formalization-notes) and `Papers/arxiv_2503_07812/Examples.lean`.

## Module Map

All declarations live in `namespace Papers.arxiv_2503_07812` and are re-exported by `Papers/arxiv_2503_07812.lean`:

- [`Papers/arxiv_2503_07812/Defs.lean`](Papers/arxiv_2503_07812/Defs.lean): `DASNetwork` (built on Mathlib's `Digraph`), `DASRequest`, MILP constraints (1b)–(1i), earliest-arrival time-window characterization, Problem (1), repaired and compiled Problem (8), and finite optimum attainment.
- [`Papers/arxiv_2503_07812/Routing.lean`](Papers/arxiv_2503_07812/Routing.lean): Compulsory-stop flow conservation cuts, route cost positivity, elementary `TauCeti.ArrowWalk` path/tour extraction, and direct compulsory path feasibility.
- [`Papers/arxiv_2503_07812/DynamicMDP.lean`](Papers/arxiv_2503_07812/DynamicMDP.lean): Finite-horizon MDP action spaces, terminal routing value (Equation 3), Bellman recursion (Equation 2), terminal feasibility invariance, Bellman optimality, and full-information upper bounds using `Optimization.IsProbWeights`.
- [`Papers/arxiv_2503_07812/Decomposition.lean`](Papers/arxiv_2503_07812/Decomposition.lean): Problems (4)–(8), Theorem 1 (both literal compiled and amended versions) and facet characterization, exact scenario decomposition (Equation 7), finite optimal value guarantee (`Q^Ω > -∞`), consensus-based heuristic (Equations 9–10), and myopic policy (Equation 11).
- [`Papers/arxiv_2503_07812/Examples.lean`](Papers/arxiv_2503_07812/Examples.lean): Non-degenerate two-segment DAS network non-vacuity witnesses (`exampleNet`, `exampleReqs`, `example_decomp_nonvacuous`) and counterexamples for both entries in `## Formalization Notes` (`subtour_omission_counterexample`, `consensus_threshold_counterexample`).

## Formalization Notes

Notes on discrepancies encountered in the compiled LaTeX source of Benedikt Lienkamp, Mike Hewitt, Axel Parmentier, and Maximilian Schiffer, *Operational route planning under uncertainty for Demand Adaptive Systems* (`arXiv:2503.07812`). All counterexamples and repairs below are formalized under standard Lean axioms in `namespace Papers.arxiv_2503_07812`.

### 1. Omitted Subtour Elimination Constraint in Problem (8)

- **Location**: `contents/methodology.tex:147` (Problem (8)), affecting Equation (7) (`contents/methodology.tex:112`) and the equivalence with Problem (1) (`contents/methodology.tex:169`).
- **Issue**: Problems (1) (`contents/problem-setting.tex:74`), (5) (`contents/methodology.tex:50`), and (6) (`contents/methodology.tex:84`) all include the segment subtour elimination constraint
  $$\sum_{i \in Q} \sum_{j \neq i,\, j \in Q} x_{ij} \le |Q| - 1 \quad \forall Q \subseteq N_h,\; |Q| \ge 2,\; h = 1, \dots, n.$$
  In Problem (8), this constraint is commented out in the LaTeX source (`contents/methodology.tex:147`). Without it, a disconnected cycle of optional stops within a segment satisfies flow conservation, time windows, and request service constraints in compiled Problem (8) while being infeasible in Problems (1) and (6). Consequently, Equation (7) and the equivalence claimed at `contents/methodology.tex:169` fail strictly for the compiled Problem (8) formulation.
- **Counterexample**: `Papers.arxiv_2503_07812.subtour_omission_counterexample` (`Papers/arxiv_2503_07812/Examples.lean`) constructs a two-segment DAS network (`exampleNet`, three compulsory stops, optional stops `F_0 = {3, 4}` with a `3 ↔ 4` cycle and `F_1 = {5}`, positive arc costs and travel times, tight time windows, and requests obeying optional segment precedence `0 < 1`) where Problem (6) has optimal profit at most `7`, whereas the compiled Problem (8) without subtour elimination achieves profit at least `105` (`7 < 105`).
- **Formalization**: Restoring the segment subtour elimination constraint (1g) in Problem (8) (`Papers.arxiv_2503_07812.SubproblemFeasible`) restores both the exact scenario decomposition Equation (7) (`Papers.arxiv_2503_07812.sampleApproxOptVal_eq_decomp`) and exact equivalence with Problem (1) (`Papers.arxiv_2503_07812.subproblem_equiv_fullInfo_fixed`). Theorem 1 holds both for the compiled formulation (`Papers.arxiv_2503_07812.infeasible_subproblem_iff_compiled`) and for the amended formulation (`Papers.arxiv_2503_07812.infeasible_subproblem_iff`).

### 2. Majority-Vote Threshold in Equation (9)

- **Location**: `contents/methodology.tex:185-190`.
- **Issue**: Section 4.1 (`contents/methodology.tex:65`) defines $p_\sigma$ as the probability of occurrence of scenario $\sigma \in \Omega$ (so $p_\sigma \ge 0$ and $\sum_{\sigma \in \Omega} p_\sigma = 1$). Equation (9) then defines the weighted majority acceptance rule as accepting $r_\theta$ if
  $$\sum_{\sigma \in \Omega} p_\sigma \mathbbm{1}_{\{y_{r_\theta^\sigma} = 1\}} \ge \frac{|\Omega|}{2}.$$
  Because $\sum_{\sigma \in \Omega} p_\sigma \mathbbm{1}_{\{y_{r_\theta^\sigma} = 1\}} \le \sum_{\sigma \in \Omega} p_\sigma = 1$, whenever $|\Omega| \ge 3$ (which holds throughout the computational study, $|\Omega| \in \{5, \dots, 40\}$) we have $|\Omega| / 2 \ge 3/2 > 1$, so the literal condition is never satisfied and every request is rejected even under unanimous acceptance across all scenarios.
- **Counterexample**: `Papers.arxiv_2503_07812.consensusDecisionLiteral_eq_false_of_card_ge_three` (`Papers/arxiv_2503_07812/Decomposition.lean`) proves that for any probability weights (`Optimization.IsProbWeights p`) and any `|Ω| ≥ 3`, the literal rule always returns `false`; `Papers.arxiv_2503_07812.consensus_threshold_counterexample` (`Papers/arxiv_2503_07812/Examples.lean`) exhibits `Ω = Fin 3` with uniform probability weights and unanimous votes `true`.
- **Formalization**: Replacing the threshold $|\Omega| / 2$ with $1 / 2$ (`Papers.arxiv_2503_07812.consensusDecision`) yields a proper weighted majority vote satisfying unanimity (`consensusDecision_of_all_true`, `consensusDecision_of_all_false`) and reducing to the unweighted majority condition $\sum_{\sigma \in \Omega} \mathbbm{1}_{\{y_{r_\theta^\sigma} = 1\}} \ge |\Omega| / 2$ when $p_\sigma = 1 / |\Omega|$ (`consensusDecision_uniformWeights_iff`).

## Source & Attribution

- **Title**: *Operational route planning under uncertainty for Demand Adaptive Systems*
- **Author(s)**: Benedikt Lienkamp, Mike Hewitt, Axel Parmentier, Maximilian Schiffer
- **Copyright**: Copyright © 2025 Benedikt Lienkamp, Mike Hewitt, Axel Parmentier, Maximilian Schiffer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.07812 (`arXiv:2503.07812v1`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
