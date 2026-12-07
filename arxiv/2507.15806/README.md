# Power-Constrained Policy Gradient Methods for LQR

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Ashwin Verma, Aritra Mitra, Lintao Ye,
and Vijay Gupta, *"Power-Constrained Policy Gradient Methods for LQR"* (`arXiv:2507.15806v1`).

## Source & Attribution

- **Title**: *Power-Constrained Policy Gradient Methods for LQR*
- **Author(s)**: Ashwin Verma, Aritra Mitra, Lintao Ye, Vijay Gupta
- **Copyright**: Copyright © 2025 Ashwin Verma, Aritra Mitra, Lintao Ye, Vijay Gupta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.15806 (`arXiv:2507.15806v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All seven modules and the umbrella module [Papers/arxiv_2507_15806.lean](Papers/arxiv_2507_15806/)
compile without `sorry`, `admit`, or custom axioms, proved in Lean with standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). Reusable supporting theory imported from `PaperLib`
(smooth descent inequalities, discrete-time controllability/Lyapunov/Riccati stability, and LQG
stationary covariance) is likewise proved in Lean with standard Lean axioms.

The formalization covers all compiled mathematical definitions, propositions, lemmas, and theorems
of `arXiv:2507.15806v1`:
- **Appendix A** (Lemma 2, Corollary 1): water-filling reciprocal-sum optimization with lower-bound
  and budget constraints (`PowerAllocation.lean`).
- **Section III-A** (Algorithm 1, Allocation Scheme 2, Proposition 3, Theorem 4, Remark 1): analog
  encoder-channel-decoder `PAGD`, Rademacher channel noise, and global smooth Polyak–Łojasiewicz
  convergence under constant and geometric schedules (`GlobalPAGD.lean`). Note that combining
  global $L$-smoothness, global $\mu$-PL dominance, and globally bounded gradients on $\mathbb{R}^d$
  forces $f$ to be constant (`eq_of_isSmoothObjective_of_satisfiesPL_of_hasBoundedGradOn_univ`), so
  `GlobalPAGD.lean` proves both the positive-gain/trajectory-bounded theorems
  (`constant_power_pagd_suboptimality_le`, `geom_power_pagd_suboptimality_le`) and the literal
  global-domain statements (`prop_constant_power_pagd`, `thm_geom_power_pagd`), plus a non-vacuous
  $\mathbb{R}^2$ quadratic benchmark (`exists_nonvacuous_global_pagd_witness`).
- **Section III-B** (Assumption 2, Definition 1, Theorem 5): local $(L, D)$-smoothness,
  almost-surely bounded noise, `CtG` sublevel invariance and convergence (`LocalPAGD.lean`).
- **Section II & Section IV** (Problem 1, Eq. (1), Section IV parameter bounds, Lemma 1,
  Theorem 6): infinite-horizon discrete-time stochastic LQR rollout, ergodic stage-cost
  convergence, global DARE optimality, Euclidean Fréchet policy gradient (`LQRModel.lean`),
  sublevel contraction, gradient bounds, local $(L, D)$-smoothness, $\mu$-PL gradient domination
  (`LQRSublevel.lean`, `LQRLandscape.lean`), matrix-space `PAGD` convergence, probability-one
  stabilizing sublevel invariance, and average power feasibility (`LQRApplication.lean`).

Four minor discrepancies in `arXiv:2507.15806v1` are documented in `## Formalization Notes` below
with verified Lean counterexamples and sharp amended theorems:
1. Dual vs. transposed recursion for stationary state covariance $\Sigma_K$ following Eq. (1).
2. Matrix power inside vs. outside the norm in Lemma 1(a) ($\|(A + B K)^k\| \le \zeta(1 - \xi)^k$).
3. Omitted square exponent on the geometric-phase sum in Theorem 5 (and Appendix C).
4. Running index $K_t$ vs. terminal iterate $K_T$ and inherited omitted square in Theorem 6.

## Module Map

| Module | Source Coverage | Key Declarations |
| --- | --- | --- |
| [PowerAllocation.lean](Papers/arxiv_2507_15806/PowerAllocation.lean) | Eq. (2), Allocation Scheme 2, Lemma 2, Corollary 1 | `optThresholdIdx`, `optWeight`, `geomOptWeight`, `ctgSwitchIdx`, `ctgPower`, `geomPower`, `sum_div_sq_ctgPower`, `ctgPower_le_sum_div_sq` |
| [GlobalPAGD.lean](Papers/arxiv_2507_15806/GlobalPAGD.lean) | Algorithm 1, Assumption 1, Assumptions 3–5, Problem 2, Proposition 3, Theorem 4, Remark 1 | `pagdEncode`, `pagdDecode`, `pagdFinIter`, `IsZeroMeanBoundedVarNoise`, `constant_power_pagd_suboptimality_le`, `prop_constant_power_pagd`, `thm_geom_power_pagd`, `exists_nonvacuous_global_pagd_witness` |
| [LocalPAGD.lean](Papers/arxiv_2507_15806/LocalPAGD.lean) | Assumption 2, Definition 1, Theorem 5 | `IsAlmostSurelyBoundedNoise`, `IsLocallySmoothOn`, `localPowerLowerBound`, `local_pagd_on_domain`, `thm_local_pagd`, `thm_local_pagd_prob_mem_sublevelSet_eq_one`, `counterexample_local_pagd_unsquared_bound` |
| [LQRModel.lean](Papers/arxiv_2507_15806/LQRModel.lean) | Section II, Eq. (1) | `closedLoopMatrix`, `lqrStateCov`, `lqrPolicyCostMatrix`, `lqrCost`, `tendsto_ergodic_stageCost_lqrCost`, `lqrOptPolicy`, `lqrOptValue_le_lqrCost`, `lqrGrad`, `hasFDerivAt_lqrCost_vec` |
| [LQRSublevel.lean](Papers/arxiv_2507_15806/LQRSublevel.lean) | Section IV parameter bounds, Lemma 1(a)–(c) | `IsLQRParamBound`, `lqrSublevelSet`, `norm_closedLoopMatrix_pow_le`, `norm_policy_le_lqrZeta`, `norm_lqrGrad_le_lqrGradBound`, `isSchurStable_of_norm_sub_le_lqrSmoothRadius` |
| [LQRLandscape.lean](Papers/arxiv_2507_15806/LQRLandscape.lean) | Lemma 1(c)–(d) | `norm_lqrGrad_sub_le_lqrSmoothConst`, `lqrPLConst_mul_sub_le_norm_lqrGrad_sq`, `lqrCost_landscape_properties`, `exists_isLQRParamBound_fin_two`, `counterexample_stationaryCov_transpose_fin_two`, `counterexample_norm_pow_closedLoop_fin_two` |
| [LQRApplication.lean](Papers/arxiv_2507_15806/LQRApplication.lean) | Section IV, Problem 1, Theorem 6 | `flatMatrixEquiv`, `lqrPagdFinIter`, `thm_lqr_pagd`, `thm_lqr_pagd_prob_mem_sublevelSet_eq_one`, `thm_lqr_pagd_avg_encode_power_le`, `counterexample_lqr_pagd_unsquared_bound`, `exists_nonvacuous_lqr_pagd_witness` |
| [../arxiv_2507_15806.lean](Papers/arxiv_2507_15806/) | Top-level paper re-export | Re-exports all seven modules |

## Formalization Notes

This section records verified mathematical discrepancies found in the compiled LaTeX source of
Ashwin Verma, Aritra Mitra, Lintao Ye, and Vijay Gupta, *"Power-Constrained Policy Gradient
Methods for LQR"* (`arXiv:2507.15806v1`), together with explicit Lean 4 counterexamples on genuine
intended-domain objects satisfying every standing assumption and the corresponding sharp repaired
statements proved in this formalization.

### 1. Transposed closed-loop factors in the stationary state covariance recursion

- **Source location (`arXiv:2507.15806v1`)**: Section II, following Eq. (1).
- **Printed statement**: The stationary state covariance $\Sigma_K$ is written as the solution of
  $$\Sigma_K = \Sigma_w + (A + B K)^\top \Sigma_K (A + B K).$$
- **Note**: For the closed-loop LTI state evolution $x_{t+1} = (A + B K) x_t + w_t$ with
  i.i.d. zero-mean disturbance covariance $\Sigma_w = \mathbb{E}[w_t w_t^\top]$, the stationary state
  covariance $\Sigma_K = \lim_{t \to \infty} \mathbb{E}[x_t x_t^\top]$ satisfies the dual Lyapunov
  equation
  $$\Sigma_K = \Sigma_w + (A + B K)\,\Sigma_K\,(A + B K)^\top,$$
  whereas $(A + B K)^\top (\cdot) (A + B K)$ is the adjoint operator for the primal policy
  cost-to-go matrix $P_K = Q + K^\top R K + (A + B K)^\top P_K (A + B K)$. Whenever $A + B K$ is
  non-normal and $Q, \Sigma_w$ do not commute appropriately with $A + B K$, the two solutions differ
  and substituting the transposed Stein series into $\mathrm{tr}((Q + K^\top R K)\Sigma_K)$ changes
  the infinite-horizon ergodic LQR objective $J(K)$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2507_15806.counterexample_stationaryCov_transpose_fin_two` in
    [LQRLandscape.lean](Papers/arxiv_2507_15806/LQRLandscape.lean) constructs an explicit controllable two-state system
    $(A, B, Q, R, \Sigma_w)$ with $Q \succ 0$, $R \succ 0$, $\Sigma_w \succ 0$, and Schur-stable
    feedback $K = 0$ showing that $\Sigma_K \neq \Sigma_w + (A + B K)^\top \Sigma_K (A + B K)$ and
    that $\mathrm{tr}((Q + K^\top R K)\,\mathrm{steinSeries}(A + B K, \Sigma_w)) \neq J(K)$.
  - Adjusted formulation: `lqrStateCov_eq_add_mul_transpose`, `eq_lqrStateCov_of_eq_add_mul_transpose`, and
    the ergodic time-average convergence theorem `tendsto_ergodic_stageCost_lqrCost` in
    [LQRModel.lean](Papers/arxiv_2507_15806/LQRModel.lean).

### 2. Norm-power order in closed-loop exponential stability

- **Source location (`arXiv:2507.15806v1`)**: Section IV, Lemma 1(a).
- **Printed statement**: For every $K \in \mathcal{K}$, $\|A + B K\|^k \le \zeta (1 - \xi)^k$ for
  all $k \in \mathbb{Z}_{\ge 0}$, where $\zeta = \sqrt{\bar{J} / (\beta_0 \sigma_w^2)}$ and
  $\xi = 1 / (2 \zeta^2)$.
- **Note**: Stability of the closed-loop system implies exponential decay of the powers of
  $A + B K$, i.e. $\|(A + B K)^k\| \le \zeta (1 - \xi)^k$, rather than the $k$-th power of the
  single-step norm $\|A + B K\|^k$. A Schur-stable non-normal matrix $A + B K$ can have single-step
  operator norm and Frobenius norm strictly greater than $1$ while $(A + B K)^k \to 0$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2507_15806.counterexample_norm_pow_closedLoop_fin_two` in
    [LQRLandscape.lean](Papers/arxiv_2507_15806/LQRLandscape.lean) exhibits a controllable two-state LQR system satisfying
    all standing parameter bounds (`IsLQRParamBound`), a policy $K = 0 \in \mathcal{K}(16)$, a unit
    vector $v \in \mathbb{R}^2$, and $k = 3$ where both $\|(A + B K) v\|_2^3$ and
    $\|A + B K\|_F^3$ strictly exceed $\zeta (1 - \xi)^3$.
  - Adjusted formulation: `norm_closedLoopMatrix_pow_mulVec_le` and `norm_closedLoopMatrix_pow_le` in
    [LQRSublevel.lean](Papers/arxiv_2507_15806/LQRSublevel.lean) establish $\|(A + B K)^k\|_F \le \zeta (1 - \xi)^k$ (and
    the operator-norm bound $\|(A + B K)^k v\|_2 \le \zeta (1 - \xi)^k \|v\|_2$) for all $k \ge 0$
    and all $K \in \mathcal{K}(\bar{J})$.

### 3. Omitted square exponent in the local `PAGD` convergence bound

- **Source location (`arXiv:2507.15806v1`)**: Section III-B, Theorem 5, and Appendix C.
- **Printed statement**: The second noise term inside the suboptimality upper bound is printed as
  $$L G^2 \eta^2 \sigma_N^2 \left(
    \frac{\sum_{t = 0}^{t_{\mathrm{switch}} - 1} \gamma_{\mu\eta}^{2(T - t - 1)}}{\sigma_{\mathrm{lb}}^2}
    + \frac{\sum_{t = t_{\mathrm{switch}}}^{T - 1} \gamma_{\mu\eta}^{T - t - 1}}{T\bar{\sigma}_p^2 - t_{\mathrm{switch}} \sigma_{\mathrm{lb}}^2}
  \right).$$
- **Note**: Substituting the water-filling formula of Lemma 2 (Appendix A) with weights
  $a_t = \gamma_{\mu\eta}^{2(T - t - 1)}$ yields
  $(\sum_{t = t_{\mathrm{switch}}}^{T-1} \sqrt{a_t})^2 =
  (\sum_{t = t_{\mathrm{switch}}}^{T-1} \gamma_{\mu\eta}^{T-t-1})^2$ in the numerator of the
  geometric-phase term. Omitting the square exponent underestimates the bound whenever
  $\sum_{t = t_{\mathrm{switch}}}^{T-1} \gamma_{\mu\eta}^{T-t-1} > 1$. Note that the analogous
  purely geometric bound in Theorem 4 includes this square. Additionally, sublevel invariance holds
  almost surely over the finite horizon $t \le T$ under Assumption 2 rather than for all $t \ge 0$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2507_15806.counterexample_local_pagd_unsquared_bound` in
    [LocalPAGD.lean](Papers/arxiv_2507_15806/LocalPAGD.lean) exhibits a concrete scalar quadratic objective
    $f(x) = \frac{1}{2}\|x\|^2$ over $T = 5$ steps with symmetric Rademacher channel noise
    satisfying every standing and local hypothesis of Theorem 5 whose exact expected terminal
    suboptimality $\mathbb{E}[f(x_T) - f^\star]$ strictly exceeds the unsquared formula.
  - Adjusted formulation: `thm_local_pagd` in [LocalPAGD.lean](Papers/arxiv_2507_15806/LocalPAGD.lean) (via
    `sum_div_sq_ctgPower` in [PowerAllocation.lean](Papers/arxiv_2507_15806/PowerAllocation.lean)) proves almost-sure
    sublevel invariance for $t \le T$ and the sharp `CtG` convergence bound with the square
    exponent restored on the geometric-phase numerator.

### 4. Index typo and inherited omitted square in the LQR `PAGD` convergence bound

- **Source location (`arXiv:2507.15806v1`)**: Section IV, Theorem 6.
- **Printed statement**: The left-hand side is written as $\mathbb{E}[J(K_t) - J^\star]$ rather than
  $\mathbb{E}[J(K_T) - J^\star]$, and the geometric-phase numerator on the right-hand side is printed
  as $\sum_{t = t_{\mathrm{switch}}}^{T - 1} \gamma_{\mu\eta}^{T - t - 1}$ without the square.
- **Note**: Problem $\mathcal{P}_0$ (Problem 1) optimizes the terminal iterate $K_T$ (and the bound
  on the right-hand side has contraction factor $(1 - \mu\eta)^T$ and horizon-$T$ `CtG` sum), so the
  intended left-hand side is $\mathbb{E}[J(K_T) - J^\star]$. In addition, the geometric-phase
  numerator inherits the omitted square exponent from Theorem 5. Note that because the Section IV
  parameter bounds assume $J^\star \le \bar{J} / 4$, the invariance condition
  $J^\star + \max(J(K_0) - J^\star, \bar{J} / 4) \le \bar{J}$ holds automatically for every
  initial gain $K_0 \in \mathcal{K}(\bar{J})$ without requiring $J(K_0) \le \bar{J} / 2$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2507_15806.counterexample_lqr_pagd_unsquared_bound` in
    [LQRApplication.lean](Papers/arxiv_2507_15806/LQRApplication.lean) constructs an explicit controllable LQR system
    ($A = 0$, $B = Q = R = \Sigma_w = 1$, $K_0 = 0$, $\bar{J} = 4$, $T = 100000$, $\eta = 10^{-7}$,
    symmetric matrix Rademacher noise of radius $\Delta = \sigma_N = 10^{-21}$) satisfying every
    hypothesis of `thm_lqr_pagd` for which $\mathbb{E}[J(K_T) - J^\star]$ strictly exceeds the
    unsquared formula.
  - Adjusted formulation: `thm_lqr_pagd` in [LQRApplication.lean](Papers/arxiv_2507_15806/LQRApplication.lean) establishes
    probability-one stabilizing sublevel invariance $K_t \in \mathcal{K}(\bar{J})$ for all
    $t \le T$ and the sharp terminal suboptimality bound at $K_T$ with the square restored.
