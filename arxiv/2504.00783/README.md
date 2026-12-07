# Modified Projected Gauss–Newton Method for Constrained Nonlinear Least-Squares: Application to Power Flow Analysis

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2504.00783v1` on constrained nonlinear least-squares optimization via the Modified Projected Gauss–Newton (`MPG-N`) method, its global stationarity and Kurdyka–Łojasiewicz (`KL`) convergence rate analysis without Jacobian nondegeneracy, and its application to $N$-bus alternating-current (`AC`) power flow analysis.

## Formalization Notes

The notes below record mathematical statement discrepancies encountered while formalizing Yassine Nabou, Lucian Toma, and Ion Necoara, *"Modified projected Gauss-Newton method for constrained nonlinear least-squares: application to power flow analysis"*, `arXiv:2504.00783v1` (`main.tex`), along with machine-checked counterexamples satisfying the paper's standing assumptions and the corresponding amended statements proved in Lean 4.

---

### 1. Section II, Definition 1 (`arXiv:2504.00783v1`, `main.tex` lines 153–157): Limit vs. Lower Limit in the Fréchet Subdifferential

- **Compiled source statement**: Definition 1 (`main.tex`, line 156) defines the Fréchet subdifferential $\widehat{\partial} f(x)$ at $x \in \mathrm{dom}\, f$ as the set of vectors $g_x \in \mathbb{R}^n$ satisfying
  $$\lim_{x \neq y,\, y \to x} \frac{f(y) - f(x) - \langle g_x, y - x \rangle}{\|x - y\|} \ge 0.$$
- **Note**: In variational analysis (Mordukhovich `[Mor:06]`, Rockafellar–Wets `[Rock:98]` Definition 8.3, cited in `main.tex` lines 158–165), the Fréchet (regular) subdifferential uses $\liminf_{y \to x,\, y \neq x}$ rather than a two-sided limit $\lim$. On $\mathbb{R}$ with the paper's sharp least-squares objective $f(x) = \|x\|$ ($F = \mathrm{id}$, $\mathbf{C} = \mathbb{R}$) at $x = 0$ and the interior subgradient $g_0 = 1/2 \in \widehat{\partial} f(0) = [-1, 1]$, the difference quotient equals $1/2$ for all $y > 0$ and $3/2$ for all $y < 0$, so no two-sided limit exists in $\overline{\mathbb{R}}$ as $y \to 0$ ($y \neq 0$).
- **Counterexample**: `Papers.arxiv_2504_00783.erratum_def1_lim_not_exists` (`Papers/arxiv_2504_00783/Preliminaries.lean`).
- **Formalized statement**: `Papers.arxiv_2504_00783.mem_hilbertFrechetSubdiff_iff_liminf` (`Papers/arxiv_2504_00783/Preliminaries.lean`), characterizing membership in `Papers.arxiv_2504_00783.hilbertFrechetSubdiff` via `Filter.liminf` along `𝓝[≠] x`.

---

### 2. Section III, Subproblem Dual Reformulation (`arXiv:2504.00783v1`, `main.tex` lines 271–280): Subtracted Quadratic Term in Completing the Square

- **Compiled source statement**: Lines 276–279 rewrite the subproblem $\min_{y \in \mathbf{C}} \Psi_M(y; x)$ via minimax duality and complete the square in $y - x$, writing
  $$\max_{\|s\| \le 1} \frac{M}{2}\left\|\Pi_{\mathbf{C}}\!\left(x - \frac{1}{M}\nabla F(x)^{\top} s\right) - x + \frac{1}{M}\nabla F(x)^{\top} s\right\|^2 - \frac{1}{2M}\|F(x)^{\top} s\|^2 + \langle s, F(x) \rangle.$$
- **Note**: Completing the square on $\langle \nabla F(x)^{\top} s, y - x \rangle + \frac{M}{2}\|y - x\|^2$ subtracts $\frac{1}{2M}\|\nabla F(x)^{\top} s\|^2$ rather than $\frac{1}{2M}\|F(x)^{\top} s\|^2$ (omitting $\nabla$). Even when $m = n = 1$, taking $\mathbf{C} = \mathbb{R}$, $M = 1$, and the constant residual $F(x) = 1$ at $x = 0$ gives $\min_{y \in \mathbb{R}} \Psi_1(y; 0) = 1$, whereas the supremum over $|s| \le 1$ of $-\frac{1}{2}(F(0) s)^2 + s F(0) = -\frac{1}{2} s^2 + s$ equals $1/2$.
- **Counterexample**: `Papers.arxiv_2504_00783.erratum_subproblem_dual_counterexample` (`Papers/arxiv_2504_00783/Algorithm.lean`).
- **Formalized statement**: `Papers.arxiv_2504_00783.mpgnDualObjective` and `Papers.arxiv_2504_00783.mpgnModel_mpgnStep_eq_sSup_mpgnDualObjective` (`Papers/arxiv_2504_00783/Algorithm.lean`).

---

### 3. Section III-B, Theorem 2 (`arXiv:2504.00783v1`, `main.tex` lines 405–411): Iterate Boundedness / Nonempty Limit-Point Set

- **Compiled source statement**: Theorem 2 (`main.tex`, lines 405–411) states that under the assumptions of Lemma 4 and the Kurdyka–Łojasiewicz (`KL`) property (Eq. (6)) of $f$ on the limit-point set $\Omega(x_0)$, $f(x_k)$ converges to $f_*$ linearly when $q \ge 2$ and at rate $\mathcal{O}(k^{-q / (2 - q)})$ when $q < 2$, without assuming boundedness of $(x_k)_{k \ge 0}$ (or nonemptiness of $\Omega(x_0)$).
- **Note**: Applying the `KL` inequality on $\Omega(x_0)$ at $y_{k+1} = \mathrm{prox}_{\mu f}(x_k)$ for large $k$ requires $\mathrm{dist}(y_{k+1}, \Omega(x_0)) \to 0$. On an unbounded closed convex set $\mathbf{C}$ with a non-coercive smooth map $F$, an `MPG-N` sequence can diverge to infinity even when a global zero-residual minimizer $x^* \in \mathbf{C}$ exists: on $\mathbb{R}$ with $\mathbf{C} = \mathbb{R}$, $F(x) = x / (x^2 + 1)$ ($L_F = 4$, global minimizer $x^* = 0$ with $F(0) = 0$), $x_0 = 2$, $\delta = 1$, and $M_k = 5$, the `MPG-N` iterates satisfy $x_{k+1} = x_k + (x_k^2 - 1) / (5 (x_k^2 + 1)^2) \to +\infty$. Consequently $\Omega(x_0) = \emptyset$, Definition 2 holds vacuously on $\Omega(x_0)$ at $f_* = 0$ with $q = 2$, and $f(x_k) \to 0$, yet $f(x_k) \ge \frac{1}{2}(k + 8)^{-1/3}$ for all $k \ge 0$, ruling out both Q-linear and R-linear convergence.
- **Counterexample**: `Papers.arxiv_2504_00783.erratum_thm2_unbounded_counterexample` (`Papers/arxiv_2504_00783/KLRates.lean`).
- **Amended statements**: `Papers.arxiv_2504_00783.mpgn_kl_convergence_rates_of_isBounded` (assuming bounded iterates), `Papers.arxiv_2504_00783.mpgn_kl_convergence_rates_of_nonempty_limitSet` (assuming $\Omega(x_0) \neq \emptyset$, equivalent to iterate boundedness in proper spaces via `Papers.arxiv_2504_00783.isBounded_range_iff_nonempty_isCompact_mpgnLimitSet`), `Papers.arxiv_2504_00783.mpgn_kl_convergence_rates_of_isCompact` (for compact $\mathbf{C}$), and `Papers.arxiv_2504_00783.powerFlow_mpgn_kl_convergence_rates` (unconditional on the compact AC power flow box).
- **Proof-algebra remarks**: In the proof display of Theorem 2 (`main.tex`, lines 422 and 425), combining $\frac{3 L_F}{2}\|y_{k+1} - x_k\|^2$ with Lemma 4(1) and Lemma 2(1) gives $C_2 = \frac{3 L_F \mu}{\delta(\mu - 3 L_F)}$ (`Papers.arxiv_2504_00783.mpgn_kl_gap_recurrence_of_isBounded`) rather than placing $3 L_F$ in the denominator; similarly, in the proof display of Theorem 1 (`main.tex`, lines 378–382), combining $\frac{\mu^3}{\mu - 3 L_F}\|x_{k+1} - x_k\|^2$ with $\frac{\delta}{2}\|x_{k+1} - x_k\|^2 \le f(x_k) - f(x_{k+1})$ yields numerator factor $2\mu^3$ rather than $6\mu^3$ (`Papers.arxiv_2504_00783.min_subdiffDistZero_proxMu_le`). Neither proof-display constant affects the qualitative big-$\mathcal{O}$ statement of Theorem 1 or the repaired rate statements of Theorem 2.

---

### 4. Section IV, Polar Nodal Reactive Power Formula (`arXiv:2504.00783v1`, `main.tex` line 451): Sine-Term Sign

- **Compiled source statement**: Line 451 expands the imaginary part of $F(v)_i = \mathrm{diag}(v v^{\mathsf{H}} Y^{\mathsf{H}})_i$ (Eq. (14), line 435) for $Y = G + \mathrm{i} B$ and $v_k = u_k \exp(\mathrm{i}\theta_k)$ as
  $$q_i(u, \theta) = -\sum_{k=1}^{N} u_i u_k \bigl(B(i, k) \cos(\theta_i - \theta_k) + G(i, k) \sin(\theta_i - \theta_k)\bigr).$$
- **Note**: Expanding $v_i \overline{v_k} \overline{Y_{ik}} = u_i u_k (\cos(\theta_i - \theta_k) + \mathrm{i}\sin(\theta_i - \theta_k))(G(i, k) - \mathrm{i} B(i, k))$ gives imaginary part $u_i u_k (G(i, k)\sin(\theta_i - \theta_k) - B(i, k)\cos(\theta_i - \theta_k))$, i.e.,
  $$q_i(u, \theta) = -\sum_{k=1}^{N} u_i u_k \bigl(B(i, k) \cos(\theta_i - \theta_k) - G(i, k) \sin(\theta_i - \theta_k)\bigr),$$
  consistent with the sign used in lines 468–469 when differentiating $q_i$ with respect to $u$.
- **Counterexample**: `Papers.arxiv_2504_00783.erratum_reactivePower_sign_counterexample` (`Papers/arxiv_2504_00783/NodalPower.lean`, concrete $2$-bus feasible state in `powerFlowBox 2 (1 / 2) (3 / 2)`).
- **Formalized statement**: `Papers.arxiv_2504_00783.reactivePower` and `Papers.arxiv_2504_00783.complexPowerInjection_polar_eq` (`Papers/arxiv_2504_00783/NodalPower.lean`).

---

### 5. Section IV, Partial Derivatives of Active and Reactive Power (`arXiv:2504.00783v1`, `main.tex` lines 464, 467, and 468)

- **Compiled source statements**:
  1. Line 464 writes $\frac{\partial p_i}{\partial u_i} = 2 G(i, i) + \sum_{k \neq i} u_k \bigl(G(i, k)\cos(\theta_i - \theta_k) + B(i, k)\sin(\theta_i - \theta_k)\bigr)$.
  2. Line 467 writes $\frac{\partial p_i}{\partial \theta_k} = -u_i u_k \bigl(-B(i, k)\cos(\theta_i - \theta_k) - G(i, k)\sin(\theta_i - \theta_k)\bigr)$ for $k \neq i$.
  3. Line 468 writes $\frac{\partial q_i}{\partial u_i} = -2 B(i, i) - \sum_{k \neq i} u_k \bigl(B(i, k)\cos(\theta_i - \theta_k) - G(i, k)\sin(\theta_i - \theta_k)\bigr)$.
- **Discrepancies**:
  1. In $\partial p_i / \partial u_i$ (line 464), differentiating the diagonal $k = i$ term $u_i^2 G(i, i)$ with respect to $u_i$ gives $2 u_i G(i, i)$ rather than $2 G(i, i)$ whenever $u_i \neq 1$ and $G(i, i) \neq 0$.
  2. In $\partial p_i / \partial \theta_k$ for $k \neq i$ (line 467), differentiating $u_i u_k \bigl(G(i, k)\cos(\theta_i - \theta_k) + B(i, k)\sin(\theta_i - \theta_k)\bigr)$ with respect to $\theta_k$ gives $u_i u_k \bigl(G(i, k)\sin(\theta_i - \theta_k) - B(i, k)\cos(\theta_i - \theta_k)\bigr)$, whereas line 467 evaluates to $+u_i u_k B(i, k)\cos(\theta_i - \theta_k) + u_i u_k G(i, k)\sin(\theta_i - \theta_k)$.
  3. In $\partial q_i / \partial u_i$ (line 468), differentiating the diagonal $k = i$ term $-u_i^2 B(i, i)$ with respect to $u_i$ gives $-2 u_i B(i, i)$ rather than $-2 B(i, i)$ whenever $u_i \neq 1$ and $B(i, i) \neq 0$.
- **Counterexamples**: `Papers.arxiv_2504_00783.erratum_dp_du_diag_counterexample`, `Papers.arxiv_2504_00783.erratum_dp_dtheta_offdiag_counterexample`, and `Papers.arxiv_2504_00783.erratum_dq_du_diag_counterexample` (`Papers/arxiv_2504_00783/NodalPower.lean`, on feasible $2$-bus states in `powerFlowBox 2 (1 / 2) (3 / 2)`).
- **Amended statements**: `Papers.arxiv_2504_00783.dpDuDiag`, `Papers.arxiv_2504_00783.dpDthetaOffDiag`, `Papers.arxiv_2504_00783.dqDuDiag`, `Papers.arxiv_2504_00783.hasGradientAt_activePower`, `Papers.arxiv_2504_00783.hasGradientAt_reactivePower`, and `Papers.arxiv_2504_00783.hasFDerivAt_powerFlowResidual` (`Papers/arxiv_2504_00783/NodalPower.lean`).

---

### 6. Section IV, Merit-Function Gradient Display (`arXiv:2504.00783v1`, `main.tex` line 475): Unsquared vs. Half-Squared Residual Norm

- **Compiled source statement**: After defining the unsquared Euclidean norm objective $f(x) = \|(p(x) - s_R;\, q(x) - s_I)\|$ in Eq. (15) (`main.tex`, lines 457–460), line 475 writes
  $$\nabla f(x) = \sum_{i=1}^{N} \frac{\partial p_i(x)}{\partial x}\bigl(p_i(x) - s_{R,i}\bigr) + \frac{\partial q_i(x)}{\partial x}\bigl(q_i(x) - s_{I,i}\bigr).$$
- **Note**: The right-hand sum equals $(DF_{\mathrm{PF}}(x))^{\top} F_{\mathrm{PF}}(x)$, which is the gradient of the half-squared residual $\frac{1}{2}\|F_{\mathrm{PF}}(x)\|^2$ (matching the projected gradient update direction on `main.tex` line 101). At any point where $F_{\mathrm{PF}}(x) \neq 0$, the Euclidean gradient of the unsquared norm $x \mapsto \|F_{\mathrm{PF}}(x)\|$ carries an additional factor $\|F_{\mathrm{PF}}(x)\|^{-1}$, so the two expressions differ whenever $\|F_{\mathrm{PF}}(x)\| \notin \{0, 1\}$ and $(DF_{\mathrm{PF}}(x))^{\top} F_{\mathrm{PF}}(x) \neq 0$.
- **Counterexample**: `Papers.arxiv_2504_00783.erratum_powerFlow_grad_norm_counterexample` (`Papers/arxiv_2504_00783/NodalPower.lean`, concrete $2$-bus feasible state in `powerFlowBox 2 (1 / 2) (3 / 2)`).
- **Amended statements**: `Papers.arxiv_2504_00783.hasGradientAt_half_norm_powerFlowResidual_sq`, `Papers.arxiv_2504_00783.hasGradientAt_norm_powerFlowResidual` (`Papers/arxiv_2504_00783/NodalPower.lean`), and `Papers.arxiv_2504_00783.pgdStep_powerFlowResidual_eq` (`Papers/arxiv_2504_00783/PowerFlow.lean`).

---

### 7. Section III, Adaptive Doubling Line-Search Bound (`arXiv:2504.00783v1`, `main.tex` lines 222–249, Eq. (9)): Effective Modulus `L_F + δ` vs. `2 * L_F`

- **Compiled source statement**: The `MPG-N` algorithm box (`main.tex`, lines 222–228) chooses $L_0, \delta > 0$ and asks at each step for $L_0 \le M_k \le 2 L_F$ satisfying Eq. (9); when $L_F$ is unknown, lines 241–244 apply the doubling line search (`while (9) fails, M_k = 2 M_k; M_{k+1} = max(M_k / 2, L_0)`), while Lemma 1 (`main.tex`, lines 247–249) guarantees Eq. (9) once $M_k \ge L_F + \delta$.
- **Note**: Doubling $M_k$ after a rejection strictly below $L_F + \delta$ can overshoot $2 L_F$ up to $2(L_F + \delta)$ even when $0 < \delta < L_F$ and $0 < L_0 < L_F$: on $\mathbb{R}$ with $F(x) = \frac{1}{2} x^2$ ($L_F = 1$), $\delta = 1/2$, $L_0 = M_{\mathrm{init}} = 3/5$, and $x_0 = 1$, Eq. (9) fails at $3/5$ and $6/5$, so the doubling rule selects $M_0 = 12/5 > 2 L_F$ (and when $\delta > L_F$, no $M_k \le 2 L_F$ need satisfy Eq. (9) at all). Unconditionally, the doubling line search satisfies `IsMPGNSequence` with the effective Lipschitz modulus $L_F + \delta$ (giving $M_k \le 2(L_F + \delta)$); whenever a dyadic multiple $2^K L_0$ lies in $[L_F + \delta, 2 L_F]$ and $M_{\mathrm{init}} = L_0$, it satisfies `IsMPGNSequence` with the unmodified modulus $L_F$ (`M_k \le 2 L_F`).
- **Counterexample**: `Papers.arxiv_2504_00783.lineSearch_overshoot_two_mul_counterexample` (`Papers/arxiv_2504_00783/Algorithm.lean`).
- **Formalized statements**: `Papers.arxiv_2504_00783.isMPGNSequence_mpgnLineSearchSeq`, `Papers.arxiv_2504_00783.isMPGNSequence_mpgnLineSearchSeq_of_dyadic_mem` (`Papers/arxiv_2504_00783/Algorithm.lean`), `Papers.arxiv_2504_00783.isMPGNSequence_lineSearch_powerFlow`, and `Papers.arxiv_2504_00783.isMPGNSequence_lineSearch_powerFlow_of_dyadic_mem` (`Papers/arxiv_2504_00783/PowerFlow.lean`).

## Source & Attribution

- **Title**: *Modified projected Gauss-Newton method for constrained nonlinear least-squares: application to power flow analysis*
- **Authors**: Yassine Nabou, Lucian Toma, and Ion Necoara
- **Copyright**: Copyright © 2025 Yassine Nabou, Lucian Toma, and Ion Necoara (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: https://arxiv.org/abs/2504.00783 — formalized version: `arXiv:2504.00783v1` (submitted 1 April 2025; DOI: https://doi.org/10.23919/ECC57647.2023.10178179, *2023 European Control Conference (ECC)*)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed under `CC BY 4.0` on an "as-is" and "as-available" basis without warranties or representations of any kind, as set forth in Section 5 of the `CC BY 4.0` legal code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 source files in `Papers/arxiv_2504_00783/` and the companion documentation file `README.md` constitute an AI-generated formalization adapted from `arXiv:2504.00783v1`. Mathematical definitions, assumptions, lemmas, and theorems have been translated and proved in Lean 4, with statement discrepancies and repaired formulations documented in `## Formalization Notes`. No endorsement by, sponsorship from, or affiliation with the original authors or copyright holders is implied.

## Scope

All Lean modules in this directory are verified in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms and zero open-conjecture hypotheses:

- **Sections I–III (`Preliminaries.lean`, `Algorithm.lean`, `KLRates.lean`)**: Formalizes every definition, assumption, lemma, and theorem of the general `MPG-N` optimization theory on real Hilbert spaces (`[ProperSpace E]` where finite-dimensional cluster compactness is invoked): operator-induced primal/dual norms, sharp and squared constrained nonlinear least-squares objectives, Newton–Raphson and projected gradient updates, Lipschitz-Jacobian quadratic error bounds, weakly convex Moreau-envelope $C^1$ smoothness, Hilbert Fréchet and limiting (Mordukhovich) subdifferentials, strong convexity and projection-dual minimax reformulation of the `MPG-N` subproblem, constant-parameter and adaptive doubling line-search iterate generation, sufficient-descent telescoping, $O(k^{-1/2})$ proximal subgradient decay, cluster-point Mordukhovich stationarity, and Q-linear ($q \ge 2$) / $O(k^{-q/(2 - q)})$ sublinear ($q < 2$) functional-value convergence rates under the `KL` property.
- **Sections IV & IV-A (`NodalPower.lean`, `PowerFlow.lean`, `KLRates.lean`)**: Formalizes the $N$-bus complex nodal power injection $F(v) = \mathrm{diag}(v v^{\mathsf{H}} Y^{\mathsf{H}})$, its exact polar expansion $p(u, \theta) + \mathrm{i} q(u, \theta)$, the compact convex voltage-angle box $[u_{\min}, u_{\max}]^N \times [-\pi, \pi]^N$, analytical partial derivatives and Fréchet Jacobian, $C^\infty$ smoothness and Lipschitz Jacobian regularity on the box, universal phase-shift Jacobian non-injectivity for $N \ge 1$, unconditional $O(k^{-1/2})$ proximal stationarity, unconditional existence of stationary cluster points, unconditional `KL` convergence rates on the compact box, general $N$-bus planted-load global optimality ($s_R = p(x^*)$, $s_I = q(x^*)$), and a concrete $2$-bus singular-Jacobian convergence benchmark.
- **Empirical simulation plots (`Section IV-A`, `Figure 2`)**: The empirical iteration-history plots comparing `MPG-N` and `PGD` on external IEEE 14-, 39-, 57-, and 118-bus benchmark files (`[ICEG:13]`, whose bus data tables are not bundled in the `arXiv:2504.00783v1` source) are numerical experiments rather than mathematical theorems; the analytical planted-load problem construction used in Section IV-A is formalized for arbitrary $N$-bus networks in `Papers.arxiv_2504_00783.isMinOn_powerFlowObjective_planted_load` and instantiated on a lossy inductive $2$-bus network in `Papers.arxiv_2504_00783.exists_two_bus_planted_mpgn_convergence`.

## Module Map & Source Correspondence (`arXiv:2504.00783v1`)

| Module | Paper Section(s) | Key Formalized Declarations (`namespace Papers.arxiv_2504_00783`) |
|:--- |:--- |:--- |
| `Preliminaries.lean` | Sections I–III (Eqs. (1)–(2), (4)–(7); Definitions 1–2; Assumption 1) | `operatorNorm`, `operatorDualNorm`, `abs_inner_le_operatorNorm_mul_operatorDualNorm`, `constrainedLSObjective`, `constrainedLSSqObjective`, `newtonRaphsonStep`, `pgdStep`, `IsLipschitzJacobianOn`, `SatisfiesMPGNAssumption`, `norm_sub_linearized_le_of_isLipschitzJacobianOn`, `proxMu`, `moreauEnvMu`, `isWeaklyConvexEReal_constrainedLSObjective`, `hasGradientAt_moreauEnvMu`, `contDiff_one_moreauEnvMu`, `hilbertFrechetSubdiff`, `hilbertLimitingSubdiff`, `subdiffDistZero`, `HasKLPropertyOn` |
| `Algorithm.lean` | Sections III, III-A (Eqs. (8)–(13); Lemmas 1–4; Theorem 1) | `mpgnModel`, `strongConvexOn_mpgnModel`, `mpgnStep`, `isMinOn_mpgnModel_zero_iff_eq_newtonRaphsonStep`, `SatisfiesMPGNDescent`, `IsMPGNSequence`, `satisfiesMPGNDescent_of_sub_ge`, `mpgnConstSeq`, `mpgnLineSearchSeq`, `isMPGNSequence_mpgnLineSearchSeq`, `isMPGNSequence_mpgnLineSearchSeq_of_dyadic_mem`, `lineSearch_overshoot_two_mul_counterexample`, `mpgnDualObjective`, `mpgnModel_mpgnStep_eq_sSup_mpgnDualObjective`, `mpgn_descent_step`, `summable_norm_sub_sq_mpgn`, `norm_proxMu_sub_mpgn_sq_le`, `subdiffDistZero_proxMu_le`, `min_subdiffDistZero_proxMu_le`, `isBigO_min_subdiffDistZero_proxMu`, `zero_mem_hilbertLimitingSubdiff_of_mapClusterPt` |
| `KLRates.lean` | Section III-B (Theorem 2) & Section IV `KL` specialization | `mpgnLimitSet`, `isBounded_range_iff_nonempty_isCompact_mpgnLimitSet`, `zero_mem_hilbertLimitingSubdiff_of_mem_mpgnLimitSet`, `constrainedLSObjective_eq_of_mem_mpgnLimitSet`, `convergesQLinearlyTo_of_kl_gap_recurrence_ge_two`, `sublinear_bound_of_kl_gap_recurrence_lt_two`, `isBigO_of_kl_gap_recurrence_lt_two`, `mpgn_kl_gap_recurrence_of_isBounded`, `mpgn_kl_convergence_rates_of_isBounded`, `mpgn_kl_convergence_rates_of_nonempty_limitSet`, `mpgn_kl_convergence_rates_of_isCompact`, `powerFlow_mpgn_kl_convergence_rates`, `exists_two_dim_singular_kl_linear_convergence`, `exists_two_dim_singular_kl_sublinear_convergence` |
| `NodalPower.lean` | Section IV (Eqs. (14)–(15)) | `admittanceMatrix`, `polarVoltage`, `complexLoad`, `complexPowerInjection`, `activePower`, `reactivePower`, `complexPowerInjection_polar_eq`, `powerFlowBox`, `powerFlowResidual`, `norm_complexPowerInjection_sub_eq_norm_powerFlowResidual`, `activePowerGrad`, `reactivePowerGrad`, `hasGradientAt_activePower`, `hasGradientAt_reactivePower`, `powerFlowJacobian`, `contDiff_powerFlowResidual`, `hasFDerivAt_powerFlowResidual`, `exists_lipschitz_fderiv_powerFlowResidual_on_box`, `hasGradientAt_half_norm_powerFlowResidual_sq`, `hasGradientAt_norm_powerFlowResidual`, `not_injective_fderiv_powerFlowResidual` |
| `PowerFlow.lean` | Sections IV & IV-A (Eq. (15), planted-load benchmark) | `powerFlowObjective`, `powerFlowSqObjective`, `isMinOn_powerFlowObjective_tfae`, `pgdStep_powerFlowResidual_eq`, `mpgnModel_mpgnStep_powerFlow_eq_sSup_mpgnDualObjective`, `powerFlowLipConst`, `satisfiesMPGNAssumption_powerFlow`, `isMPGNSequence_const_powerFlow`, `isMPGNSequence_lineSearch_powerFlow`, `isMPGNSequence_lineSearch_powerFlow_of_dyadic_mem`, `powerFlow_mpgn_mismatch_descent`, `isBigO_powerFlow_mpgn_min_subdiffDistZero`, `exists_stationary_clusterPt_powerFlow_mpgn`, `isMinOn_powerFlowObjective_planted_load`, `exists_two_bus_planted_mpgn_convergence` |
