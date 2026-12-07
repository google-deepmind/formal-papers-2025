# Prioritizing Recurrent Services (`arXiv:2509.11383v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lin (Franklin) Feng, Yue Hu, and Xu Kuang, *Prioritizing Recurrent Services* (`arXiv:2509.11383v1`, submitted `2025-09-14`).

## Source & Attribution

- **Title**: *Prioritizing Recurrent Services*
- **Author(s)**: Lin (Franklin) Feng, Yue Hu, Xu Kuang
- **Copyright**: Copyright © 2025 Lin (Franklin) Feng, Yue Hu, Xu Kuang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.11383 (`arXiv:2509.11383v1`, submitted `2025-09-14`); arXiv `math.OC` (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper studies optimal dynamic scheduling in a two-class reentrant fluid queueing network where primary jobs of class $i \in \{1, 2\}$ (indexed in Lean by `0, 1 : Fin 2`) require service at rate $\mu > 0$, leave the system with probability $1 - r_i$, or return with probability $r_i \in (0, 1)$ to a dedicated return queue served autonomously at rate $\gamma_i > 0$. Defining the effective return rate $\kappa_i = r_i \gamma_i$, the main theorem establishes a sharp two-regime dichotomy:

1. **Fixed-priority optimality ($\kappa_1 \le \kappa_2$)**: Prioritizing class $1$ (`0 : Fin 2`, the class with lower first-pass retention $r_1 < r_2$) is globally optimal across all initial states and time horizons $T \ge 0$.
2. **State-dependent necessity ($\kappa_1 > \kappa_2$)**: No fixed-priority policy is optimal; every optimal policy must be strictly state-dependent, because prioritizing class $2$ outperforms prioritizing class $1$ for sufficiently small symmetric initial loads $\varepsilon \to 0^+$, whereas prioritizing class $1$ outperforms prioritizing class $2$ for sufficiently large symmetric initial loads $\varepsilon \to \infty$.

## Module Map

| Module | Paper Section | Mathematical Content |
| :--- | :--- | :--- |
| `Papers/arxiv_2509_11383/Model.lean` | Sections 1 & 3, Appendices A.1 & A.3 | Controlled fluid ODE (`\eqref{eq:dynamics}`), state-dependent admissible allocations (`\eqref{eq:CU_q}`), fixed-priority vs. state-dependent policies, optimality definitions, Pontryagin Hilbert-space bridge (`EuclideanSpace ℝ (Fin 4)`), Fubini cumulative-cost kernel representation, and Lemma `\ref{lem:K_i_props}`. |
| `Papers/arxiv_2509_11383/FixedPriority.lean` | Section 4 & Appendix A.1 | Explicit global trajectory construction for `fixedPriorityPolicy`, admissibility, and Theorem `\ref{thm:opt_policy}` Part (1) ($\kappa_1 \le \kappa_2$). |
| `Papers/arxiv_2509_11383/StageFormulas.lean` | Appendix A.2 (`\eqref{eq:ti_eps}`–`\eqref{eq:qjr_bar_tj}`) | Exact Stage-A and Stage-B drainage durations, trajectories, and holding costs from symmetric initial load $q_0^{(\varepsilon)} = ((\varepsilon, \varepsilon), (0, 0))$ (covering both $\gamma_j \ne \lambda_i$ and resonant $\gamma_j = \lambda_i$), plus exponential Taylor remainder bounds. |
| `Papers/arxiv_2509_11383/SmallLoadDuration.lean` | Appendix A.2.1 & Appendix A.3 (Lemma `\ref{lem:Delta_j_Ox}`) | Small-load ($\varepsilon \to 0^+$) asymptotic expansions for Stage-A duration $t_i$, residual rate $a_i$, and Stage-B duration $\Delta_j = O(x)$. |
| `Papers/arxiv_2509_11383/AsymptoticCosts.lean` | Appendix A.2.1 (`\eqref{eq:C_iA}`–`\eqref{eq:C_iB}`) | Third-order small-load ($\varepsilon \to 0^+$) holding-cost expansions $C_i^{(A)}, C_i^{(B)}$, proving $C_2^{(A)} + C_2^{(B)} < C_1^{(A)} + C_1^{(B)}$ for all sufficiently small $\varepsilon > 0$ when $\kappa_1 > \kappa_2$. |
| `Papers/arxiv_2509_11383/LargeLoadCosts.lean` | Appendix A.2.2 (`\eqref{eq:Delta_j_inf}`) | Large-load ($\varepsilon \to \infty$) asymptotic bounds proving $C_1^{(A)} + C_1^{(B)} < C_2^{(A)} + C_2^{(B)}$ for all sufficiently large $\varepsilon$ when $r_1 < r_2$. |
| `Papers/arxiv_2509_11383/TrajectoryIdentities.lean` | Appendix A.1–A.2 | Conservation, weighted workload, exponential return-queue comparison, primary-queue increment, and post-clearing holding-cost invariance identities. |
| `Papers/arxiv_2509_11383/PolicyDominance.lean` | Appendix A.2 | Pathwise trajectory dominance and holding-cost uniqueness for fixed-priority policies. |
| `Papers/arxiv_2509_11383/OptimalityDichotomy.lean` | Section 4 (Theorem `\ref{thm:opt_policy}` Part (2)) | Non-optimality of fixed-priority policies and strict state-dependence when $\kappa_1 > \kappa_2$, full two-regime dichotomy, and concrete Regime 1 / Regime 2 parameter witnesses. |

## Formalized Results

| Paper Reference | Description | Lean Declaration (`namespace Papers.arxiv_2509_11383`) |
| :--- | :--- | :--- |
| Section 1 / 3 | Effective return rate $\kappa_i = r_i \gamma_i$ | `effectiveReturnRate` |
| Section 3 (`\eqref{eq:CU_q}`) | State-dependent admissible control set $C_U(q)$ | `IsFeasibleAllocation`, `IsNonnegQueueState`, `admissibleControlSet` |
| Section 3 (`\eqref{eq:dynamics}`) | Reentrant fluid ODE drift and holding cost | `reentrantDrift`, `holdingCost`, `IsReentrantTrajOn`, `IsPolicyTrajOn`, `IsAdmissiblePolicy` |
| Section 3–4 | Fixed-priority, state-dependent, and optimal policies | `PrioritizesClassAt`, `IsFixedPriorityPolicy`, `IsStateDependentPolicy`, `IsOptimalTrajectory`, `IsOptimalPolicy` |
| Appendix A.1 | Fubini kernel reformulation of cumulative holding cost | `reentrantKernel`, `reentrantCumKernel`, `IsReentrantTrajOn.holdingCost_eq`, `IsReentrantTrajOn.primary_sub_eq_integral` |
| Lemma `\ref{lem:K_i_props}` | Nonpositivity of $K_i$ and ordering $K_1(\tau) \le K_2(\tau)$ for $\kappa_1 \le \kappa_2$ | `reentrantCumKernel_nonpos`, `reentrantCumKernel_zero_le_one`, `reentrantCumKernel_sub_monoOn` |
| Theorem `\ref{thm:opt_policy}` (1) | Optimality of prioritizing class 1 (`0 : Fin 2`) when $\kappa_1 \le \kappa_2$ | `holdingCost_le_of_fixedPriorityZero`, `fixedPriorityPolicy_zero_isOptimalPolicy` |
| Appendix A.2 (`\eqref{eq:ti_eps}`–`\eqref{eq:qjr_bar_tj}`) | Exact Stage-A/B equations and costs from symmetric load | `exists_stageAB_formulas`, `resonantReturnIntegral` |
| Lemma `\ref{lem:Delta_j_Ox}` | Linear small-load bound $\Delta_j = O(x)$ | `stageB_duration_linear_bound`, `stageB_duration_power_bounds` |
| Appendix A.2.1 | Small-load ($\varepsilon \to 0^+$) cost advantage of prioritizing class 2 (`1 : Fin 2`) | `stageA_time_taylor3`, `stageA_alloc_taylor2`, `stageB_duration_taylor2`, `stageA_cost_taylor3`, `stageB_cost_taylor3`, `small_load_stageAB_cost_lt` |
| Appendix A.2.2 (`\eqref{eq:Delta_j_inf}`) | Large-load ($\varepsilon \to \infty$) cost advantage of prioritizing class 1 (`0 : Fin 2`) | `large_load_stageAB_cost_lt` |
| Appendix A.1–A.2 | Trajectory identities, fixed-priority dominance, and cost uniqueness | `reentrant_weighted_sum_identity`, `reentrant_conservation_sum`, `reentrant_return_sub_exp_identity`, `reentrant_primary_sub_ab`, `holdingCost_eq_of_zero_after`, `holdingCost_le_of_prioritizesClassAt`, `holdingCost_eq_of_fixedPriorityPolicy` |
| Theorem `\ref{thm:opt_policy}` (2) | Non-optimality of fixed-priority policies & state-dependence when $\kappa_1 > \kappa_2$ | `no_fixedPriorityPolicy_isOptimalPolicy`, `optimalPolicy_isStateDependentPolicy`, `optimalPolicy_dichotomy`, `regime1_strict_witness`, `regime1_boundary_witness`, `regime2_figure2_witness` |

## Formalization Notes

None.
