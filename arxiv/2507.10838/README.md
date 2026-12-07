# Waterfilling at the Edge: Optimal Percentile Resource Allocation via Risk-Averse Reduction

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, theorems, corollaries, and proofs in:

> Gokberk Yaylali, Ahmad Ali Khan, and Dionysios S. Kalogerias,
> *"Waterfilling at the Edge: Optimal Percentile Resource Allocation via Risk-Averse Reduction"*,
> `arXiv:2507.10838v1` (2025).

## Source & Attribution

- **Title**: *Waterfilling at the Edge: Optimal Percentile Resource Allocation via Risk-Averse Reduction*
- **Author(s)**: Gokberk Yaylali, Ahmad Ali Khan, Dionysios S. Kalogerias
- **Copyright**: Copyright © 2025 Gokberk Yaylali, Ahmad Ali Khan, Dionysios S. Kalogerias (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.10838 (`arXiv:2507.10838v1`); arXiv eess.SP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All Lean declarations reside in `namespace Papers.arxiv_2507_10838` across the modules in [`Papers/arxiv_2507_10838/`](Papers/arxiv_2507_10838/):

1. **[`SlaqCvarEquivalence.lean`](Papers/arxiv_2507_10838/SlaqCvarEquivalence.lean)**:
   - Deterministic multi-terminal AWGN rate model $r_i(p_i, \sigma_i^2) = \log(1 + p_i / \sigma_i^2)$ (`linkRate`, Equation (1)), uniform terminal measure (`terminalMeasure` via `ProbabilityTheory.uniformOn`), and sum-least-$\alpha$th-quantile (SL$\alpha$Q) problem $P_N^*$ (`sumLeast`, `slaqFeasible`, `slaqOptimalValue`, Equation (2)).
   - Canonical Conditional Value-at-Risk (`cvarCost` via `ProbabilityTheory.cvar`, `negCvarNegReward`, Equations (3)–(4)), coherence (`isCoherentRiskMeasure_cvarCost` via `ProbabilityTheory.IsCoherentRiskMeasure`), and exact equivalence between SL$\alpha$Q and reflected CVaR for discretized quantiles $\bar{\alpha} = k / N_U$ (**Lemma 1**, `slaq_eq_negCvarNegReward`, `slaq_policy_eq_negCvarNegReward`, Equation (5)).
   - Convex CVaR primal reformulation $P_R^*$ (`cvarPrimalObj`, `concaveOn_cvarPrimalObj`, `cvarPrimalFeasible`, `cvarPrimalOptimalValue`, Equation (6)) and exact scaling $P_N^* = N_{\bar{\alpha}} P_R^*$ (`slaqOptimalValue_eq_mul_cvarPrimalOptimalValue`).

2. **[`OptimalPolicy.lean`](Papers/arxiv_2507_10838/OptimalPolicy.lean)**:
   - Lagrangian $\mathcal{L}(p, t, \mu)$ (`lagrangian`, Equation (7)), extended-real and real dual functions (`dualFuncEReal`, `dualFuncEReal_zero : q(0) = ⊤`, `dualFunc`, Equation (8)), dual problem $D_R^*$ (`dualOptimalValueEReal`, `dualOptimalValue`, Equation (9)), and interchangeability decomposition (`lagrangian_eq_add_empExpect_policySubObj`, `dualFunc_eq_add_sSup_varSubObj`).
   - Closed-form optimal resource policy (**Theorem 1**, `optimalPolicy`, `optimalPolicy_is_maximizer`, `optimalPolicyGeneral_is_maximizer`, Equations (10)–(11)), boundary counterexample for $t < 0$ (`optimalPolicy_neg_t_counterexample`), statistical variance cutoff $\hat{\sigma}^2 = e^{-t}/(\mu\alpha)$ (`optimalPolicy_rate_eq_var_of_le_cutoff`, `optimalPolicy_eq_waterfilling_of_gt_cutoff`), cell-edge rate decay (`optimalPolicy_rate_of_gt_cutoff`), and classical waterfilling limit at $\alpha = 1$ (`optimalPolicy_one_eq_classical_waterfilling`).

3. **[`OptimalVar.lean`](Papers/arxiv_2507_10838/OptimalVar.lean)**:
   - Empirical CDF (`empCdf`) bridged to Mathlib's pushforward CDF (`empCdf_eq_cdf_map` via `ProbabilityTheory.cdf`), Equation (13) stationarity functional (`varStationarityLhs`, `varStationarityLhs_eq_empExpect_max`), and global-$\mathbb{R}$ optimal Value-at-Risk characterization (**Theorem 2**, `exists_optimal_var_eq_one_sub_alpha`, `exists_optimal_var_kkt`, Equations (12)–(13)).
   - Canonical VaR maximizer `optimalVar` with uniqueness (`unique_optimal_var_kkt_of_lt_one`), continuity (`continuousOn_optimalVar_of_lt_one`), two-sided exponential bounds (`exp_optimalVar_le`, `inv_mul_sup_le_exp_optimalVar`), and 2-terminal boundary counterexample for large $\mu$ (`varStationarityLhs_no_nonneg_root_of_large_mu`).

4. **[`StrongDualityAndDualSet.lean`](Papers/arxiv_2507_10838/StrongDualityAndDualSet.lean)**:
   - Slater constraint qualification (`slaterVector`, `slaterVector_zero`), weak duality in `ℝ` and `EReal` (`cvarPrimalOptimalValue_le_dualFunc`, `cvarPrimalOptimalValue_le_dualFuncEReal`, `cvarPrimalOptimalValue_le_dualOptimalValueEReal`), dual attainment (`dualFunc_eq_lagrangian_optimalVar`), subgradient inequality (`dualFunc_subgradient_le`), convexity (`convexOn_dualFunc`), and continuity (`continuousOn_dualFunc`).
   - Existence of a strictly positive dual minimizer $\mu^* > 0$, $t^* > 0$ for $\alpha < 1$, exact Equation (13) equality $\Phi(t^*) = 1 - \alpha$, primal-dual budget tightness $\mathbb{E}[p^*] = \bar{P}_0$, and exact strong duality $P_R^* = D_R^* = q(\mu^*)$ in `EReal` and `ℝ` (`exists_dual_minimizer_and_strong_duality`, `strong_duality_cvar`).
   - Policy-function vs. vector primal equivalence (`cvarPrimalPolicyOptimalValue_eq_cvarPrimalOptimalValue`), Section 4 Remark 4 equal-rate terminal count (`card_equal_rate_ge_of_optimal`), $\alpha = 1$ classical waterfilling bridge (`optimalPolicy_one_eq_waterFillingAlloc`, `cvarPrimalOptimalValue_one_eq_waterFilling` via `waterFillingAlloc`), compact dual solution interval $\mathcal{D} = [0, K_{\mathcal{D}}]$ over all $\mu^* \ge 0$ (**Lemma 2**, `dualBoundConst`, `optimalDualSet`, `optimal_dual_mem_optimalDualSet_ereal`, `optimal_dual_mem_optimalDualSet`), and boundary counterexample at $\tilde{\mu} = 0$ (`dualBoundConst_zero_counterexample`).

5. **[`EdgeWaterfillingConvergence.lean`](Papers/arxiv_2507_10838/EdgeWaterfillingConvergence.lean)**:
   - Orthogonal projection onto $\mathcal{D}$ (`projInterval`, `projInterval_sq_dist_le`), dual subgradient $g_\mu$ (`dualSubgradient`, Equation (15)), and projected inexact dual subgradient descent iterates (**Algorithm 1**, `edgeWaterfillingStep`, `edgeWaterfillingTrajectory`, `timeAvgDualIterate`, Equation (14)).
   - Positive-iterate invariance threshold (`dualPushThreshold`, `edgeWaterfillingTrajectory_ge_lower_bound`), subgradient perturbation bound (`abs_dualSubgradient_diff_le`), ergodic optimality bound for $q(\bar{\mu}^{(n)}) - P_R^*$ (**Theorem 3**, `edgeWaterfilling_convergence_bound`), and budget-uniform $\mathcal{O}(1/\sqrt{T})$ guarantee for $\epsilon = \gamma = 1/\sqrt{T}$ valid for all $T \ge T_0$ (**Corollary 1**, `edgeWaterfilling_sqrt_budget_bound`).
   - Large-stepsize boundary counterexample hitting $\mu^{(1)} = 0$ where $q(0) = +\infty$ (`edgeWaterfilling_large_step_hits_zero_counterexample`) and full 4-terminal joint non-vacuity witness (`fourTerminalNoiseVar`, `fourTerminal_joint_nonvacuity`).

## Scope & Verification

- Every compiled definition, lemma, theorem, corollary, and intermediate analytical claim in `arXiv:2507.10838v1` (Sections 2–3 and the analytical cutoff, Remark 4 equal-rate, and $\alpha = 1$ classical waterfilling properties in Section 4) is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- Section 4 empirical simulations (Figures 1–5 and Table 1) are numerical experiments rather than formal mathematical statements; the 4-terminal network instantiation (`fourTerminal_joint_nonvacuity`) verifies that all standing and theorem-level hypotheses hold jointly on a non-degenerate multi-terminal AWGN instance.
- Four domain and boundary clarifications in the informal statements of Theorem 1, Theorem 2, Lemma 2, and Theorem 3 / Corollary 1 are documented with formal counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Formalization Notes

### Domain and Boundary Clarifications (`arXiv:2507.10838v1`)

All references below refer to the compiled source `main.tex` (`arXiv:2507.10838v1`).

### 1. Theorem 1 (`main.tex:205-213`, Section 3.1, Equation (11)): Nonnegativity Domain $t \ge 0$ and $\mu > 0$

- **Compiled statement (`arXiv:2507.10838v1`, `main.tex:199-213`, Section 3.1, Equations (10)–(11))**:
  For the inner resource subproblem
  $$\sup_{p \ge 0} \; -\alpha^{-1}\left(t - \log\left(1 + \frac{p}{\sigma^2}\right)\right)_+ - \mu p,$$
  where $t \in \mathbb{R}$ and $\mu \ge 0$ throughout Section 2–3 (cf. Equations (6)–(8) and (12)), Theorem 1 states that an optimal solution is given by
  $$p^*(\sigma^2) = \min\left\{\left(\frac{1}{\mu\alpha} - \sigma^2\right)_+,\; \sigma^2(e^t - 1)\right\}.$$
- **Mathematical discrepancy**:
  When $t < 0$ and $\sigma^2 > 0$, we have $e^t - 1 < 0$, so $\sigma^2(e^t - 1) < 0$. Consequently, the literal minimum in Equation (11) is strictly negative and violates the nonnegativity constraint $p \ge 0$ of Equation (10). (Additionally, at $\mu = 0$, the threshold $(\mu\alpha)^{-1}$ is undefined and $q(0) = +\infty$.)
- **Formal counterexample**:
  `Papers.arxiv_2507_10838.optimalPolicy_neg_t_counterexample` (`OptimalPolicy.lean`) proves that at $\alpha = 1/2$, $t = -1$, $\mu = 1$, and $\sigma^2 = 1$,
  $$\min\left\{\left(\frac{1}{\mu\alpha} - \sigma^2\right)_+,\; \sigma^2(e^t - 1)\right\} = e^{-1} - 1 < 0.$$
- **Sharp repair**:
  - Restricting to $\mu > 0$ and $t \ge 0$ (which holds for every optimal VaR level $t^* \ge 0$ in Theorem 2), Equation (11) satisfies $p^*(\sigma^2) \ge 0$ and attains the supremum in Equation (10) (`Papers.arxiv_2507_10838.optimalPolicy_nonneg` and `Papers.arxiv_2507_10838.optimalPolicy_is_maximizer`).
  - For arbitrary $t \in \mathbb{R}$ (and $\mu > 0$), clamping the second branch at zero gives the globally valid formula
    $$p_{\mathrm{gen}}^*(\sigma^2) = \min\left\{\left(\frac{1}{\mu\alpha} - \sigma^2\right)_+,\; \left(\sigma^2(e^t - 1)\right)_+\right\},$$
    which equals $0$ for $t < 0$, agrees with Equation (11) for $t \ge 0$, and maximizes Equation (10) for all $t \in \mathbb{R}$ (`Papers.arxiv_2507_10838.optimalPolicyGeneral_is_maximizer`).

### 2. Theorem 2 (`main.tex:225-232`, Section 3.2, Equation (13)): Complementary Slackness Boundary Case $t^* = 0$

- **Compiled statement (`arXiv:2507.10838v1`, `main.tex:219-232`, Section 3.2, Equations (12)–(13))**:
  For the VaR subproblem
  $$\sup_{t \in \mathbb{R}} \; t - \mathbb{E}\left[\alpha^{-1}\left(t - \log\left(1 + \frac{p^*}{\sigma^2}\right)\right)_+ + \mu p^*\right],$$
  Theorem 2 states that for any $\mu > 0$ and $\alpha \in (0, 1]$, an optimal solution $t^* \ge 0$ exists and satisfies the equality
  $$F_{\sigma^2}\!\left(\frac{e^{-t^*}}{\mu\alpha}\right) - \frac{\mu\alpha}{e^{-t^*}}\mathbb{E}\left[\sigma^2 \cdot \mathbf{1}_{\{\sigma^2 \le e^{-t^*}/(\mu\alpha)\}}\right] = 1 - \alpha.$$
- **Mathematical discrepancy**:
  For fixed $\mu > 0$, denote the left-hand side by $\Phi(t)$. Because $\Phi$ is nonincreasing on $[0, \infty)$, its maximum on $[0, \infty)$ is $\Phi(0)$. Whenever $\mu > (\alpha \min_i \sigma_i^2)^{-1}$, we have $(\mu\alpha)^{-1} < \min_i \sigma_i^2$, so $\{\sigma^2 \le (\mu\alpha)^{-1}\} = \emptyset$ and $\Phi(t) = 0$ for every $t \ge 0$. Hence, whenever $\alpha < 1$ and $\mu > (\alpha \min_i \sigma_i^2)^{-1}$, Equation (13) has no solution $t^* \ge 0$ because $\Phi(t) = 0 < 1 - \alpha$; instead, the constraint $t \ge 0$ is active and the unique global maximizer over $t \in \mathbb{R}$ is $t^* = 0$. (At every optimal dual multiplier $\mu^*$ when $P_0 > 0$, budget tightness guarantees $t^* > 0$ for $\alpha < 1$ and exact equality $\Phi(t^*) = 1 - \alpha$ for all $\alpha \in (0, 1]$.)
- **Formal counterexample**:
  `Papers.arxiv_2507_10838.varStationarityLhs_no_nonneg_root_of_large_mu` (`OptimalVar.lean`) proves on the non-degenerate 2-terminal network $\sigma^2 = (1, 2)$ with $\alpha = 1/2$ and $\mu = 4 > 2 = (\alpha \min_i \sigma_i^2)^{-1}$ that $\Phi(t) = 0 \ne 1/2 = 1 - \alpha$ for every $t \ge 0$, while $t^* = 0$ globally maximizes the VaR subproblem over all $t \in \mathbb{R}$.
- **Sharp repair**:
  - For all $\alpha \in (0, 1]$ and $\mu > 0$ satisfying $1 - \alpha \le \Phi(0)$ (automatic at $\alpha = 1$, and satisfied at every optimal dual multiplier $\mu^*$ when $P_0 > 0$), there exists $t^* \ge 0$ globally maximizing the VaR objective over all $t \in \mathbb{R}$ and satisfying $\Phi(t^*) = 1 - \alpha$ (`Papers.arxiv_2507_10838.exists_optimal_var_eq_one_sub_alpha`).
  - For arbitrary $\mu > 0$ and $\alpha \in (0, 1]$, there exists $t^* \ge 0$ globally maximizing the VaR objective over all $t \in \mathbb{R}$ and satisfying the KKT complementarity conditions $\Phi(t^*) \le 1 - \alpha$ and $t^* = 0 \lor \Phi(t^*) = 1 - \alpha$ (`Papers.arxiv_2507_10838.exists_optimal_var_kkt`, `Papers.arxiv_2507_10838.optimalVar_kkt`), with exact equality $\Phi(t^*) = 1 - \alpha$ at every optimal dual multiplier $\mu^*$ when $P_0 > 0$ (`Papers.arxiv_2507_10838.exists_dual_minimizer_and_strong_duality`).

### 3. Lemma 2 (`main.tex:258-265`, Section 3.3): Strict Positivity of the Reference Dual Multiplier $\tilde{\mu} > 0$

- **Compiled statement (`arXiv:2507.10838v1`, `main.tex:258-265`, Section 3.3, Lemma 2)**:
  For an arbitrary $\tilde{\mu} \ge 0$ and any Slater vector $(\bar{p}, \bar{t})$, every optimal dual variable lies in the compact interval
  $$\mathcal{D} = \left\{ \mu \ge 0 \;\middle|\; \mu \le \frac{q(\tilde{\mu}) - \bar{t} + \alpha^{-1} \mathbb{E}[(\bar{t} - r(\bar{p}, \cdot))_+]}{\bar{P}_0 - \mathbb{E}[\bar{p}]} \triangleq K_{\mathcal{D}} \right\}.$$
- **Mathematical discrepancy**:
  At $\tilde{\mu} = 0$, the dual function diverges: $q(0) = +\infty$ (`Papers.arxiv_2507_10838.dualFuncEReal_zero`), so $K_{\mathcal{D}} = +\infty$ is not a finite real bound. Moreover, in Lean the real-valued `dualFunc` uses `Real.sSup`, which totalizes unbounded sets to $0$ at $\tilde{\mu} = 0$ and would falsely collapse `dualBoundConst` to $0$ (when $\bar{p} = 0, \bar{t} = 0$).
- **Formal counterexample**:
  `Papers.arxiv_2507_10838.dualBoundConst_zero_counterexample` (`StrongDualityAndDualSet.lean`) proves on the 2-terminal network `twoTerminalNoiseVar` ($\sigma^2 = (1, 2)$) with $\alpha = 1/2$, $P_0 = 20$, Slater vector $(\bar{p}, \bar{t}) = (0, 0)$, and $\tilde{\mu} = 0$ that `dualFuncEReal ... 0 = ⊤`, whereas the totalized real formula gives `dualBoundConst ... 0 = 0`, so no positive dual minimizer $\mu^* > 0$ lies in `optimalDualSet ... 0 = {0}`.
- **Sharp repair**:
  Requiring $\tilde{\mu} > 0$ guarantees finite $q(\tilde{\mu}) \in \mathbb{R}$ (`Papers.arxiv_2507_10838.dualFuncEReal_of_pos`) and $K_{\mathcal{D}} > 0$ (`Papers.arxiv_2507_10838.dualBoundConst_pos`), under which every dual multiplier $\mu^* \ge 0$ with $q(\mu^*) \le q(\tilde{\mu})$ in `EReal` automatically satisfies $\mu^* > 0$ and lies in $\mathcal{D} = [0, K_{\mathcal{D}}]$ (`Papers.arxiv_2507_10838.optimal_dual_mem_optimalDualSet_ereal`, `Papers.arxiv_2507_10838.optimal_dual_mem_optimalDualSet`).

### 4. Theorem 3 (`main.tex:279-286`, Section 3.3) & Corollary 1 (`main.tex:289-295`, Section 3.3): Positive Initialization, Nonnegative VaR Estimates, & Stepsize Guard Away from $\mu = 0$

- **Compiled statement (`arXiv:2507.10838v1`, `main.tex:266-295`, Section 3.3, Algorithm 1, Theorem 3, and Corollary 1)**:
  Algorithm 1 projects dual iterates onto Lemma 2's interval $\mathcal{D} = [0, K_{\mathcal{D}}]$ via $\mu^{(n)} = \mathcal{P}_{\mathcal{D}}(\mu^{(n-1)} - \gamma g_\mu(\hat{t}^*, \mu^{(n-1)}))$. Theorem 3 states the finite-bound convergence guarantee for any $\gamma > 0$ and iteration index $n \ge 0$, and Corollary 1 specializes to $\epsilon = \gamma = 1/\sqrt{T}$ for any fixed budget $T$.
- **Mathematical discrepancy**:
  At the left endpoint $\mu = 0 \in \mathcal{D}$, the dual function diverges: $q(0) = \sup_{p \ge 0, t \in \mathbb{R}} \mathcal{L}(p, t, 0) = +\infty$ (`Papers.arxiv_2507_10838.dualFuncEReal_zero`), and the waterfilling threshold $(\mu \alpha)^{-1}$ is undefined. Without restricting $\mu^{(0)} > 0$ and keeping the stepsize $\gamma$ small enough that iterates do not overshoot past $0$ onto the boundary $\mathcal{P}_{\mathcal{D}}(\cdot) = 0$, the algorithm can land on $\mu^{(1)} = 0$ even when $\mu^{(0)} > 0$ and the VaR estimate is exact ($\epsilon = 0$). In addition, Algorithm 1 evaluates Equation (11) at $\hat{t}^{(i)}$, which requires $\hat{t}^{(i)} \ge 0$ (consistent with Theorem 1's $t \ge 0$ domain and Theorem 2's $t^* \ge 0$) so that $p^*(\sigma^2) \ge 0$ and $g_\mu(\hat{t}^{(i)}, \mu^{(i)}) \le \bar{P}_0$; and the time-average $\bar{\mu}^{(n)} = \frac{1}{n}\sum_{i=0}^{n-1} \mu^{(i)}$ and the denominator $2 n \gamma$ require $n > 0$ rather than $n \ge 0$.
- **Formal counterexample**:
  `Papers.arxiv_2507_10838.edgeWaterfilling_large_step_hits_zero_counterexample` (`EdgeWaterfillingConvergence.lean`) proves on the non-degenerate 2-terminal network $\sigma^2 = (1, 2)$ with $\alpha = 1/2$, $P_0 = 20$ ($\bar{P}_0 = 10$), Slater vector $(\bar{p}, \bar{t}) = (0, 0)$, and reference $\tilde{\mu} = 2$ that $K_{\mathcal{D}} = 2$, $\mu^{(0)} = 2 \in (0, K_{\mathcal{D}}]$, and $t^*(2) = 0$; yet with exact VaR ($\epsilon = 0$, $\hat{t}^{(0)} = 0$) and $\gamma = 1$ (corresponding to $T = 1$ in Corollary 1), the first projected step produces $\mu^{(1)} = \mathcal{P}_{[0, 2]}(2 - 1 \cdot 10) = 0$, where `dualFuncEReal ... (μSeq 1) = ⊤`.
- **Sharp repair**:
  - Define the intrinsic positive threshold `dualPushThreshold P₀ ε σSq` ($> 0$), below which every terminal receives power $\ge \bar{P}_0$ and hence $g_\mu(\hat{t}, \mu) \le 0$ (`dualSubgradient_nonpos_of_le_dualPushThreshold`).
  - Whenever $\mu^{(0)} \in (0, K_{\mathcal{D}}]$, $\gamma \bar{P}_0 < \mathrm{dualPushThreshold}\ P_0\ \epsilon\ \sigma^2$, and $0 \le \hat{t}^{(i)}$ with $|\hat{t}^{(i)} - t^*(\mu^{(i)})| \le \epsilon$, every iterate remains uniformly bounded away from zero: $\mu^{(i)} \ge \mu_{\min} > 0$ (`edgeWaterfillingTrajectory_ge_lower_bound`), which automatically yields finite uniform bounds $K_{\mathrm{VaR}}, K_g > 0$ and proves **Theorem 3** for all $n > 0$ (`edgeWaterfilling_convergence_bound`).
  - For **Corollary 1** ($\epsilon = \gamma = 1/\sqrt{T}$), the stepsize guard holds automatically for all $T \ge T_0$ for an explicit threshold $T_0 > 0$, yielding truly $T$-uniform constants $K_{\mathrm{VaR}}, K_g > 0$ valid for all $T \ge T_0$ (`edgeWaterfilling_sqrt_budget_bound`).
