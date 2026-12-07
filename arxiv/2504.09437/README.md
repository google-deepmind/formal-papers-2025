# Formalization of `arXiv:2504.09437`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *PLS-Assisted Offloading for Edge Computing-Enabled Post-Quantum Security in Resource-Constrained Devices*
- **Author(s)**: Hamid Amiriara, Mahtab Mirmohseni, Rahim Tafazolli
- **Copyright**: Copyright © 2025 Hamid Amiriara, Mahtab Mirmohseni, Rahim Tafazolli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.09437 (`arXiv:2504.09437v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes in Lean 4 (under standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`) the mathematical models, problem reformulations, convexification and KKT derivations, computational complexity results, algorithm convergence analysis, and baseline dominance properties in Sections II–IV of `arXiv:2504.09437` (`main.tex`).

- **In scope (formalized unconditionally under standard Lean axioms):**
  - System latency and physical-layer security (PLS) secrecy-rate models under deterministic eavesdropper CSI uncertainty (`eq:local_latency`–`eq:EVE_rate`, `main.tex:131-194`).
  - Exact epigraph equivalence `(P)` $\leftrightarrow$ `(P.1)`, worst-case EVE wiretap rate bounds over arbitrary CSI uncertainty subsets and the full uncertainty box, conservative secrecy-rate lower bound `SR_k^LB`, latency upper bound `T_k^{Tot,UB}`, and robustness of `(P.2)` (`main.tex:196-241`).
  - Sub-problem 1 `(SP1)` and its convex SCA inner approximation `(SP1.r)`: DC decompositions (`eq:RCD_decomp`, `eq:UR_EVE_decomp`), concavity of `I, J_k, S_k, W_k`, exact Fréchet first-order Taylor upper bounds (`eq:J_taylor`, `eq:S_taylor`), convexity of the feasible set and objective of `(SP1.r)`, feasibility preservation, and monotone SCA descent (`main.tex:249-296`).
  - Sub-problem 2 `(SP2)`: strict convexity on the positive orthant, KKT stationarity and complementary slackness, and uniqueness of the closed-form optimal allocation `eq:SP2_opt` over the active offloading set, together with counterexamples documenting the `\mathcal{K}` vs. `\mathcal{K}_{\mathrm{Off}}` index-set discrepancy (`main.tex:300-313`).
  - Sub-problem 3 `(SP3)`: objective linearization, formal Turing-machine `NP`-hardness of the discrete decision problem `SP3Decision` via a polynomial-time reduction from `Cslib.Complexity.Knapsack_npHard`, feasibility and uniform-capacity optimality of the greedy heuristic, and a heterogeneous suboptimality counterexample (`main.tex:315-323`).
  - Overall AO-SCA algorithm (Algorithm 1): monotone convergence to a finite nonnegative limit, finite termination for any tolerance `\delta_{\mathrm{AO}} > 0` (with a monotone-safeguarded Step 3), and asymptotic overall complexity `\mathcal{O}(R_{\mathrm{AO}} (R_{\mathrm{SCA}} K^{3.5} + K \log K))` (`main.tex:325-356`).
  - Analytical dominance relations for Baselines BL I (CTP), BL II (UCC, including strict improvement for heterogeneous workloads), BL III (FLC, including invariance to `f^{\mathrm{Tot}}`), the No-EVE upper-bound reference (UB), parametric monotonicity in `d_k` and `f^{\mathrm{Tot}}`, and unconditional non-degenerate joint-hypothesis witnesses (`main.tex:364-406`).
- **Outside theorem scope:** Empirical ARM Cortex-M4 PQC cycle-count benchmarks (Table 1, `main.tex:85-113`) and Monte Carlo 3GPP channel simulation plots (Figs. 2–4, `main.tex:361-406`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2504_09437.lean` | Umbrella re-export module (`Papers.arxiv_2504_09437`) |
| `Papers/arxiv_2504_09437/Defs.lean` | `SystemParams`, latency/rate definitions `(1)`–`(10)`, feasible sets & optimal values of `(P)`, `(P.1)`, `(P.2)` |
| `Papers/arxiv_2504_09437/Formulation.lean` | `(P)`–`(P.1)` equivalence, worst-case EVE bounds, `(P.2)` robustness |
| `Papers/arxiv_2504_09437/Subproblem1.lean` | DC decompositions `(12)`, `(14)`, Fréchet Taylor bounds `(13)`, `(15)`, convexity and descent of `(SP1.r)` |
| `Papers/arxiv_2504_09437/Subproblem2.lean` | Strict convexity, KKT stationarity, closed-form unique minimizer `(18)`, index-set counterexamples |
| `Papers/arxiv_2504_09437/Subproblem3.lean` | Linearization, formal `NP`-hardness via `Cslib.Complexity.Knapsack_npHard`, greedy analysis & counterexample |
| `Papers/arxiv_2504_09437/AlgorithmAndBaselines.lean` | AO-SCA convergence & termination, `IsBigO` complexity, BL I–III & No-EVE dominance, monotonicity, joint witnesses |

## Source-to-Lean Correspondence

| Compiled Source Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2504_09437.*`) |
| :--- | :--- |
| Section II-A, Eqs. `(1)`–`(7)` (`main.tex:131-194`) | `SystemParams`, `localLatency`, `transmissionLatency`, `offloadingLatency`, `totalLatencyOver`, `rcdRate`, `eveRate`, `secrecyRateOver` |
| Section II-B, `(P)` $\leftrightarrow$ `(P.1)` (`main.tex:199-215`) | `IsPFeasibleOver`, `IsP1FeasibleOver`, `optValPOver_eq_optValP1Over`, `optValP_eq_optValP1`, `isGlobalMinP1Over_iff` |
| Section II-B, Eqs. `(8)`–`(10)` & `(P.2)` robustness (`main.tex:217-241`) | `eveRateAt_le_eveRateUB`, `worstCaseEveRateOver_le_eveRateUB`, `worstCaseEveRate_eq_eveRateUB`, `secrecyRateLB_le_secrecyRateOver`, `totalLatencyOver_le_totalLatencyUB`, `p2Feasible_imp_p1FeasibleOver`, `p2Feasible_actualLatency_le`, `optValPOver_le_optValP2`, `optValP_eq_optValP2` |
| Section III-A, `(SP1)` & DC decompositions `(12)`, `(14)` (`main.tex:249-276`) | `IsSP1Feasible`, `sp1Cons_iff_totalLatencyUB_le`, `isP2Feasible_iff_isSP1Feasible`, `rcdRate_eq_I_sub_J`, `concaveOn_rcdConcaveI`, `concaveOn_rcdConcaveJ`, `eveRateUB_eq_S_sub_W`, `concaveOn_eveConcaveS`, `concaveOn_eveConcaveW` |
| Section III-A, Taylor majorizers `(13)`, `(15)` (`main.tex:265-283`) | `jTaylor`, `hasFDerivAt_rcdConcaveJ`, `jTaylor_eq_firstOrderTaylor`, `rcdConcaveJ_le_jTaylor`, `sTaylor`, `hasFDerivAt_eveConcaveS`, `sTaylor_eq_firstOrderTaylor`, `eveConcaveS_le_sTaylor` |
| Section III-A, `(SP1.r)` convexity & SCA descent `(16)` (`main.tex:284-296`) | `scaSurrogateRate`, `concaveOn_scaSurrogateRate`, `convexOn_requiredSecrecyRate`, `convex_sp1rFeasibleSet`, `convexOn_sp1rObj`, `sp1rFeasible_imp_sp1Feasible`, `self_sp1rFeasible_of_sp1Feasible`, `sca_step_nonincreasing` |
| Section III-B, `(SP2)` strict convexity, KKT & Eq. `(18)` (`main.tex:300-313`) | `strictConvexOn_sp2ActiveObj`, `sp2Lagrangian_hasDerivAt_zero`, `sp2OptAlloc_eq_sqrt_div_lam`, `sp2OptAlloc_isGlobalMin`, `sp2OptAlloc_unique`, `sp2OptAlloc_offloadingSet_minimizes_systemLatencyUB`, `sp2OptAlloc_univ_isUniqueMin`, `sp2_literal_formula_suboptimal`, `sp2_literal_objective_no_minimizer` |
| Section III-C, `(SP3)` linearization, `NP`-hardness & greedy (`main.tex:315-323`) | `sp3Obj_eq_local_add_gain`, `SP3Decision`, `mem_sp3Decision_iff_isSP3Feasible`, `polyTimeReducible_knapsack_sp3Decision`, `sp3Decision_npHard`, `sp3Greedy_feasible`, `sp3Greedy_obj_le_local`, `sp3Greedy_optimal_of_uniform`, `sp3Greedy_suboptimal` |
| Section III-D, Algorithm 1 convergence & complexity (`main.tex:327-356`) | `AOSCAIterate`, `IsValidAOSCAStep`, `safeguardedSP3Update_feasible_and_monotone`, `aoSca_step_nonincreasing`, `aoSca_obj_antitone`, `aoSca_converges`, `aoSca_terminates`, `aoSca_complexity_bound`, `aoSca_complexity_isBigO` |
| Section IV, Baselines BL I–III, UB (No EVE) & monotonicity (`main.tex:364-406`) | `optValP2_le_ctp`, `optValP2_le_ucc`, `sp2Opt_lt_ucc_of_heterogeneous`, `optValP2_le_flc`, `flcLatency_invariant_totalCap`, `optValP2_noEve_le_optValP2`, `optValP_noEve_le_optValP`, `totalLatencyUB_mono_dataSize`, `optValP2_anti_totalCap` |
| Joint non-vacuity witnesses | `nonDegenerate_joint_witness`, `nonDegenerate_sp3Decision_witness`, `nonDegenerate_aoSca_witness` |

## Modeling Conventions

- `SystemParams` retains distinct positive noise variances `\sigma_{\mathrm{RCD}}^2` (`main.tex:186`) and `\sigma_{\mathrm{EVE}}^2` (`main.tex:190`), specializing to the common `\sigma^2` of `main.tex:229, 264, 276, 362` when equal.
- Following `main.tex:165` (`g_k = \tilde{g}_k + \Delta g_k`, `|\Delta g_k| \le \epsilon`), the worst- and best-case EVE channel gain bounds `g_k^-` and `g_k^+` (`main.tex:232`) are defined around the estimated gain `\tilde{g}_k` (`\tilde{g}_k \pm \epsilon`) under `\epsilon \le \tilde{g}_k` so realized channel gains remain nonnegative.
- In `(SP1)` and `(SP1.r)`, the non-offloading latency bounds `T_k^{\mathrm{Loc}} \le t_k^{\mathrm{Th}}` (inherited from `eq:P1_auxiliary`, `main.tex:237`) and the strict domain condition `T_k^{\mathrm{Off}} < t_k^{\mathrm{Th}}` for offloading users are stated explicitly so the objective `\sum_{k \in \mathcal{K}} t_k^{\mathrm{Th}}` stays bounded below and equivalent to `(P.2)`.

## Formalization Notes

1. **Sub-problem 2 index set (`eq:SP2_obj` and `eq:SP2_opt`, `main.tex:305, 311` in `arXiv:2504.09437`).**
   In Section II (`main.tex:155, 197, 201`), PQES computing allocations `\mathbf{f} = \{f_k, k \in \mathcal{K}_{\mathrm{Off}}\}` and offloading latencies `T_k^{\mathrm{Off}} = d_k c_k / f_k` are indexed over the offloading device set `\mathcal{K}_{\mathrm{Off}} = \{k \mid \alpha_k = 1\}`, and constraint `eq:P_comp_cap` is `\sum_{k \in \mathcal{K}} \alpha_k f_k \le f^{\mathrm{Tot}}`. In Section III-B, `eq:SP2_obj` (`main.tex:305`) and `eq:SP2_opt` (`main.tex:311`) write the index set as `\mathcal{K}` rather than `\mathcal{K}_{\mathrm{Off}}`.
   - When every device offloads (`\mathcal{K}_{\mathrm{Off}} = \mathcal{K}`), `eq:SP2_opt` is exact and uniquely optimal (`Papers.arxiv_2504_09437.sp2OptAlloc_univ_isUniqueMin`).
   - When both offloading and non-offloading devices are present (`\emptyset \subsetneq \mathcal{K}_{\mathrm{Off}} \subsetneq \mathcal{K}`), summing the denominator in `eq:SP2_opt` over all `\mathcal{K}` reserves capacity for non-offloading devices and is strictly suboptimal for `\sum_{k \in \mathcal{K}_{\mathrm{Off}}} T_k^{\mathrm{Off}}` (proved on a two-device instance in `Papers.arxiv_2504_09437.sp2_literal_formula_suboptimal`), while literally minimizing `\sum_{k \in \mathcal{K}} T_k^{\mathrm{Off}}` under `\sum_{k \in \mathcal{K}} \alpha_k f_k \le f^{\mathrm{Tot}}` admits no positive minimizer because `f_k` is unconstrained when `\alpha_k = 0` (`Papers.arxiv_2504_09437.sp2_literal_objective_no_minimizer`).
   - Replacing `\mathcal{K}` by the active offloading set `S = \mathcal{K}_{\mathrm{Off}}` restores exact KKT optimality, uniqueness, and monotone descent inside Algorithm 1 (`Papers.arxiv_2504_09437.sp2OptAlloc_isGlobalMin`, `sp2OptAlloc_unique`, `sp2OptAlloc_offloadingSet_minimizes_systemLatencyUB`).

2. **Sub-problem 3 greedy heuristic versus optimal block updates (`main.tex:323, 336, 350` in `arXiv:2504.09437`).**
   Section III-D (`main.tex:350`) states that Algorithm 1 solves each subproblem optimally at every iteration so that the overall objective is non-increasing, whereas Section III-C (`main.tex:323`) and Algorithm 1 Step 3 (`main.tex:336`) solve the `NP`-hard binary subproblem `(SP3)` via a greedy heuristic sorting tasks by `\Delta T_k`.
   - Under uniform computing allocations `f_k = c > 0`, the greedy heuristic is globally optimal for `(SP3)` (`Papers.arxiv_2504_09437.sp3Greedy_optimal_of_uniform`).
   - For heterogeneous `f_k`, greedy sorting by `\Delta T_k` can be strictly suboptimal and, if applied without a monotonicity check from a better current mode `\boldsymbol{\alpha}^{(r)}`, can strictly increase the objective (proved on a three-device instance in `Papers.arxiv_2504_09437.sp3Greedy_suboptimal`).
   - Requiring Step 3 either to solve `(SP3)` optimally or to apply the monotone-safeguarded greedy acceptance rule (`Papers.arxiv_2504_09437.safeguardedSP3Update`, `safeguardedSP3Update_feasible_and_monotone`) preserves feasibility and yields monotone convergence to a finite nonnegative limit and finite termination for every `\delta_{\mathrm{AO}} > 0` (`Papers.arxiv_2504_09437.aoSca_obj_antitone`, `aoSca_converges`, `aoSca_terminates`).
