# Distributed Stochastic Model Predictive Control with Temporal Aggregation for the Joint Dispatch of Cascaded Hydropower and Renewables

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical formulations, relaxation bounds, consensus ADMM dual-decomposition lower bound, scenario-wise upper bound, and certified performance guarantees from `arXiv:2510.11998` (staged source dated 2026-09-22).

## Source & Attribution

- **Title**: *Distributed Stochastic Model Predictive Control with Temporal Aggregation for the Joint Dispatch of Cascaded Hydropower and Renewables*
- **Author(s)**: Luca Santosuosso, Sonja Wogrin
- **Copyright**: Copyright © 2026 Luca Santosuosso, Sonja Wogrin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.11998 (`arXiv:2510.11998v3`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All mathematical definitions, relaxation results, weak-duality lower bounds, scenario-decomposition upper bounds, and optimality-gap certificates in Section 2 (`sec:methodology`) and Figure 1 of `arXiv:2510.11998` are formalized **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no external axioms.

Two scope notes apply:

1. **Cluster-endpoint repair in Proposition 1**: In `cas-sc-template.tex`, Proposition 1 defines aggregated hydraulic head and forebay water levels (`prop_agg_vars9`, `prop_agg_vars11`) using the cluster minimum `\min_{k \in \boldsymbol{K}_r}`, which conflicts with the aggregated reservoir evolution equation `(eq:TSA_cen_sto_water_level)` whenever an interior cluster contains multiple periods with nonzero net inflow. Our theorem `proposition_main_result` uses the sharp cluster-maximum endpoint (`clusterMaxIdx`) so telescoping holds unconditionally, and `rhoneStrict_min_counterexample` provides a compiling counterexample for `\min_{k \in \boldsymbol{K}_r}`. See [Formalization Notes](#formalization-notes).
2. **Empirical case-study simulations**: Section 3 (`sec:results`) evaluates Python/Gurobi 12.0.1 solver runtimes on historical 2017 Rhône River inflow and Renewables.ninja capacity-factor traces with Laplace perturbations (Table 2 and Figures 2–11). Those empirical solver runtime plots and data simulations are non-theorem experimental evaluations outside the Lean formalization, while the physical plant parameters from Table 1 (`tab:parameters`) are instantiated explicitly in `RhoneCaseStudy.lean` to establish joint non-vacuity of the main control guarantees.

## Module Map

### Paper Formalization (`Papers.arxiv_2510_11998`)

| Module | Source Correspondence | Summary |
| :--- | :--- | :--- |
| [FullScaleMPC.lean](Papers/arxiv_2510_11998/FullScaleMPC.lean) | Section 2.1–2.2 (`eq:cen_sto_water_level`–`eq:cen_sto_MPC`) | Two-stage stochastic MIQP dispatch parameters, full-scale constraints, McCormick envelope |
| [TemporalAggregationMPC.lean](Papers/arxiv_2510_11998/TemporalAggregationMPC.lean) | Section 2.3 (`eq:TSA_cen_sto_MPC`, `prop:main_result`) | Temporally aggregated MPC model and Proposition 1 feasibility & lower-bound theorem |
| [DistributedADMM.lean](Papers/arxiv_2510_11998/DistributedADMM.lean) | Section 2.4 (`ADMM_step1`–`ADMM_step6_2`) | Consensus ADMM Steps I–VI, dual balance invariance, Lagrangian weak-duality bound |
| [UpperBound.lean](Papers/arxiv_2510_11998/UpperBound.lean) | Section 2.5 (fixed first-stage projection) | Fixed-first-stage full-scale upper bound and scenario-wise decomposition |
| [ControlAlgorithm.lean](Papers/arxiv_2510_11998/ControlAlgorithm.lean) | Section 2.5, Algorithm 1 (`alg:control_algorithm`), `eq:opt_gap` | Two-layer control algorithm, optimality gap, and certified accuracy bounds |
| [RhoneCaseStudy.lean](Papers/arxiv_2510_11998/RhoneCaseStudy.lean) | Section 3.1 (`tab:parameters`) & Proposition 1 | 3-plant Rhône cascade non-vacuity witness and `\min_{k \in \boldsymbol{K}_r}` erratum counterexample |

### Reusable Foundation Modules (`PaperLib/`)

- `PaperLib.Optimization.StochasticProgramming.TemporalAggregation`: chronological finite-horizon cluster partitions, contiguous interval structure, telescoping differences, ramping average inequalities, and cluster-weighted Jensen bounds.
- `PaperLib.Optimization.DualDecomposition.ConsensusLagrangian`: balanced consensus dual multipliers, Lagrangian relaxation weak duality, and mean-centered dual-update balance invariance.

## Formalization Notes

### Statement Discrepancy in Proposition 1 (`prop:main_result`)

- **Compiled source location**: `cas-sc-template.tex` (`arXiv:2510.11998`, dated 2026-09-22), Section 2.3, Proposition 1, definitions `(\ref{prop_agg_vars9})` (lines 714–718) and `(\ref{prop_agg_vars11})` (lines 732–736), and proof equations at lines 865–892 and 919–966.
- **Discrepancy**: In `(\ref{prop_agg_vars9})` and `(\ref{prop_agg_vars11})`, the aggregated hydraulic head and reservoir forebay water level are defined at the first time index of each cluster:
  $$\bar{h}_{n,\omega,t+r|t} \coloneqq h_{n,\omega,t+\min_{k \in \boldsymbol{K}_r}(t+k)|t}, \qquad \bar{l}_{n,\omega,t+r|t} \coloneqq l_{n,\omega,\min_{k \in \boldsymbol{K}_r}(t+k)|t}$$
  (note also the duplicated `t+` shift in `t+\min_{k \in \boldsymbol{K}_r}(t+k)` on lines 716 and 870). However, summing the full-scale reservoir water-level dynamics `(\ref{eq:cen_sto_water_level})`,
  $$l_{n,\omega,t+k|t} - l_{n,\omega,t+k-1|t} = \frac{(q^{\mathrm{in}}_{n,\omega,t+k|t} - q^{\mathrm{out}}_{n,\omega,t+k|t}) \Delta}{S_n},$$
  over the consecutive periods $k \in \boldsymbol{K}_r$ telescopes to $l_{n,\omega,t+\max_{k \in \boldsymbol{K}_r} k|t} - l_{n,\omega,t+\max_{k \in \boldsymbol{K}_{r-1}} k|t}$, not to the difference at $\min_{k \in \boldsymbol{K}_r}$. Consequently, whenever an interior cluster or its predecessor has $|\boldsymbol{K}_r| \ge 2$ and nonzero net water inflow, the $\min_{k \in \boldsymbol{K}_r}$ definition violates the aggregated water-level constraint `(\ref{eq:TSA_cen_sto_water_level})`.
- **Counterexample**: Verified in `Papers.arxiv_2510_11998.rhoneStrict_min_counterexample` (`Papers/arxiv_2510_11998/RhoneCaseStudy.lean`) using the physical plant parameters from Table 1 with $N = 3$ plants, $|\boldsymbol{\Omega}| = 2$ scenarios, $K = 4$ time periods, and $R = 3$ chronological clusters $\boldsymbol{K}_0 = \{0\}$, $\boldsymbol{K}_1 = \{1, 2\}$, $\boldsymbol{K}_2 = \{3\}$ satisfying Assumptions `A1` and `A2`. On HPP 0, the feasible full-scale trajectory satisfies $l_{0,\omega,0} = 120.0$, $l_{0,\omega,1} = 120.1$, $l_{0,\omega,2} = 120.2$, $l_{0,\omega,3} = 120.0$; evaluating `aggregateDecisionMin` ($\min_{k \in \boldsymbol{K}_r}$) gives $\bar{l}_{0,0,0} = 120.0$ and $\bar{l}_{0,0,1} = 120.1$, whereas the right-hand side of `(\ref{eq:TSA_cen_sto_water_level})` at $r = 1$ equals $120.2$.
- **Sharp repair**: Defining the aggregated head and forebay water level at the terminal time index of each cluster,
  $$\bar{h}_{n,\omega,t+r|t} \coloneqq h_{n,\omega,t+\max_{k \in \boldsymbol{K}_r} k|t}, \qquad \bar{l}_{n,\omega,t+r|t} \coloneqq l_{n,\omega,t+\max_{k \in \boldsymbol{K}_r} k|t},$$
  preserves exact telescoping in `(\ref{eq:TSA_cen_sto_water_level})`, leaves the boundary equalities `(\ref{eq:TSA_cen_sto_water_level_init})`–`(\ref{eq:TSA_cen_sto_water_level_final})` unchanged under Assumption `A2` ($|\boldsymbol{K}_0| = |\boldsymbol{K}_{R-1}| = 1$), and keeps `(\ref{eq:TSA_cen_sto_wl_lim})`, `(\ref{eq:TSA_cen_sto_head})`, and the McCormick envelope inequalities `(\ref{eq:TSA_cen_sto_McCormick2})` and `(\ref{eq:TSA_cen_sto_McCormick4})` valid (`aggregateDecision` and `proposition_main_result` in `Papers/arxiv_2510_11998/TemporalAggregationMPC.lean`).

### Formalization Notes

- **Algorithm 1 first-stage subscript (line 1400)**: In `cas-sc-template.tex`, line 1400 of Algorithm 1 writes $\boldsymbol{u}^{\mathrm{h}^{(j)}}_{n,t|t}$ and $\boldsymbol{u}^{\mathrm{vRES}^{(j)}}_{t|t}$ when solving the upper-bound subproblem, whereas line 1390 computed the $(j+1)$-st iterates and the surrounding prose (lines 1425–1428) specifies fixing the first-stage decisions to the ADMM averages from `(\ref{ADMM_step2_1})`–`(\ref{ADMM_step2_2})`. In `ControlAlgorithm.lean`, `ControlOuterStep` fixes the first-stage variables to the current ADMM iterate `(step.admmSeq step.innerI).uH` and `(step.admmSeq step.innerI).uVRES`.
