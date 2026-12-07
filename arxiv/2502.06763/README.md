# Distributed Constraint-Coupled Optimization: Harnessing ADMM-consensus for robustness

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2502.06763` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement discrepancies in `main_.tex`
(`arXiv:2502.06763`) together with their compiling Lean 4 counterexamples (under all standing
problem assumptions) and amended statements in `namespace Papers.arxiv_2502_06763`.

---

### 1. Unsplit Global Right-Hand Side $b$ vs. Split Local Offsets $b_i$ (`∑ i, b_i = b`)

- **Source location (`arXiv:2502.06763`, `main_.tex`)**:
  - Equation `(5)` (`\label{eq:agg}`, lines 1014–1024): defines the target aggregate vector with
    first block $\alpha^x(x) := \frac{1}{N} \sum_{i=1}^N (A_i x_i - b)$.
  - Equation `(6a)` (`\label{eq:wit_cit}`, lines 1031–1047), Algorithm 1 (`\label{algo:algo}`,
    line 1126), the unnumbered aggregate input display $g(x, \lambda)$ (line 1233, following `(9a)`–`(9c)`
    `\label{eq:distributed_primadual_aggregate}`), and Algorithm 2 (`\label{algo:ralgo}`,
    line 1557): each agent uses the unsplit vector $A_i x_i^t - b$ in its local consensus-ADMM
    proxy, whereas the closed-form update `(7a)` (`\label{eq:ADMM_update}`, line 1072) writes
    $A_i x_i^t - b_i$, and Theorem 1 (`\label{th:convegence}`, `(8)`, lines 1168–1179) asserts
    convergence of Algorithm 1 to $(x^\star, \mathbf{1}\lambda^\star)$ solving
    $\sum_{i=1}^N A_i x_i^\star = b$.
- **Note**:
  In the centralized primal-dual method `(4b)` (`\label{eq:centralized_primal_dual}`, line 1004),
  the dual ascent direction uses $\frac{1}{N}(A x^t - b) = \frac{1}{N}\sum_{i=1}^N A_i x_i^t - \frac{1}{N} b$.
  By contrast, averaging the unsplit local quantities $A_i x_i - b$ across $N$ agents yields
  $$\frac{1}{N} \sum_{i=1}^N (A_i x_i - b) = \frac{1}{N} A x - b = \frac{1}{N}(A x - N b).$$
  Whenever $N \ge 2$ and $b \ne 0$, this steady-state consensus proxy vanishes at $A x = N b$ rather
  than at $A x^\star = b$. Consequently, running Algorithm 1 with unsplit $A_i x_i^t - b$ does not
  admit $(x^\star, \mathbf{1}\lambda^\star)$ as a fixed point for any ADMM state $z$, and for small
  stepsizes $\gamma \in (0, \bar\gamma)$ its primal-dual trajectory converges exponentially to the
  saddle point of the shifted problem $A x = N b$ instead of $(x^\star, \mathbf{1}\lambda^\star)$.
- **Compiling Lean counterexamples (satisfying all standing assumptions)**:
  On the connected 2-agent instance `twoAgent_problemAssumptions_witness` ($N = 2$, $m = 1$,
  $G = K_2$, $f_0(x_0) = \lVert x_0 \rVert^2$ on $\mathbb{R}^2$, $f_1(x_1) = 2\lVert x_1\rVert^2$
  on $\mathbb{R}^1$, full-row-rank $A = \begin{bmatrix} 1 & 0 & 1 \end{bmatrix}$, $b = [3]$, unique
  KKT saddle point $x^\star = (2, 0, 1)$, $\lambda^\star = [-4]$):
  - `Papers.arxiv_2502_06763.unsplit_offset_not_fixedPt_twoAgent`
    (`Papers/arxiv_2502_06763/ErrataWitnesses.lean`): for all $\kappa \in \mathbb{R}$, $\rho > 0$,
    $\beta \in (0, 1)$, $\gamma \ne 0$, and every edge vector $z$, `distStep` with
    `b_loc := fun _ ↦ b` satisfies `distStep ... (χStar, z) ≠ (χStar, z)`.
  - `Papers.arxiv_2502_06763.unsplit_offset_not_tendsto_twoAgent`
    (`Papers/arxiv_2502_06763/ErrataWitnesses.lean`): for all $\kappa, \rho > 0$ and
    $\beta \in (0, 1)$, there exists $\bar\gamma > 0$ such that for all $\gamma \in (0, \bar\gamma)$
    and every initialization $p_0$, the primal-dual trajectory `distTraj` with `b_loc := fun _ ↦ b`
    does not converge to `χStar` (it converges exponentially to the saddle point solving
    $A \bar x = 2 b = [6]$).
- **Formalized statement**:
  Consistent with `(7a)` ($A_i x_i^t - b_i$), each agent uses a local offset `b_loc i` such that
  `∑ i : Fin N, b_loc i = b` (for instance `b_loc i := (1 / N) • b` when $b$ is known). Under this
  splitting condition, exact average reconstruction (`distReducedDrift_admmReducedEq`, `(17)`) and
  global exponential convergence (`distTraj_exp_decay`, `distTraj_primal_dual_exp_decay`, and
  `distTraj_uniform_split_exp_decay` in `DistributedConvergence.lean`) hold in full generality.

---

### 2. Parenthesization of $\frac{1}{N}\mathbf{1}(A x - b)$ in Centralized Drift `(11)`

- **Source location (`arXiv:2502.06763`, `main_.tex`)**:
  The second block row of equation `(11)` (`\label{eq:al}`, lines 1349–1354) writes the dual block
  of the centralized drift $g(\chi)$ as
  $$\frac{1}{N}\mathbf{1} A x - b - \kappa J \lambda,$$
  whereas the consensus Lagrangian `(2)` (`\label{eq:lagrangian}`, line 957) is
  $\mathcal{L}(x, \lambda) = \sum_{i=1}^N f_i(x_i) + \frac{1}{N}\sum_{i=1}^N \lambda_i^\top(A x - b) - \frac{\kappa}{2}\lambda^\top J \lambda$
  and the componentwise centralized update `(4b)` (`\label{eq:centralized_primal_dual}`, line 1004)
  is $\lambda_i^{t+1} = \lambda_i^t + \gamma\bigl(\kappa(\frac{1}{N}\sum_{j=1}^N \lambda_j^t - \lambda_i^t) + \frac{1}{N}(A x^t - b)\bigr)$,
  followed immediately by Lemma 1 (`\label{lemma:centralized_method}`, line 1362) stating that
  $(x^\star, \mathbf{1}\lambda^\star)$ is the unique equilibrium of `(10)`.
- **Note**:
  In `(11)`, the consensus lifting matrix $\mathbf{1} = 1_N \otimes I_m$ maps $\mathbb{R}^m \to
  \mathbb{R}^{N m}$, so $b \in \mathbb{R}^m$ cannot be subtracted directly without $\mathbf{1}$, and
  even after lifting $b$ to $\mathbf{1} b$, omitting parentheses around $(A x - b)$ gives
  $\frac{1}{N}\mathbf{1} A x^\star - \mathbf{1} b = \bigl(\frac{1}{N} - 1\bigr)\mathbf{1} b \ne 0$
  for $N \ge 2$ and $b \ne 0$, contradicting Lemma 1's equilibrium claim and `(4b)`.
- **Compiling Lean counterexample**:
  `Papers.arxiv_2502_06763.unparenthesized_dualDrift_nonzero_twoAgent`
  (`Papers/arxiv_2502_06763/ErrataWitnesses.lean`) verifies on the 2-agent instance that
  `(1 / 2) • consensusLift 2 1 (coupledLin A_loc xStar) - consensusLift 2 1 b - κ • consensusDisagree 2 1 (consensusLift 2 1 lamStar) ≠ 0`.
- **Formalized statement**:
  `centralizedDrift` (`CentralizedAnalysis.lean`) defines the dual block as the exact stacked form
  of `(4b)` and $\nabla_\lambda \mathcal{L}(x, \lambda)$, namely
  `-κ • consensusDisagree N m χ.snd + (1 / (N : ℝ)) • consensusLift N m (coupledLin A_loc χ.fst - b)`,
  for which `centralizedDrift_eq_zero_iff` and `lemma_centralized_method` hold as stated.

---

### Minor Typographical & Formalization Notes (Non-Formalization notes)

For completeness, we note routine typographical conventions in `main_.tex` that are handled
directly in the formalization without requiring statement changes:

- **Relaxation parameter symbol**: Equations `(6b)` and `(7b)` and Theorem 1 denote the Peaceman–Rachford relaxation parameter by
  $\beta \in (0, 1)$, whereas the pseudocode in Algorithm 1 (line 1152) and Algorithm 2 (line 1584)
  writes $(1 - \alpha) z_{ij}^t + \alpha m_{ji}^t$; we use `β` uniformly.
- **Dual vector stacking shorthand in Theorem 1**: Display `(8)` (line 1174) writes
  $\lambda^t - \lambda^\star$ with $\lambda^t \in \mathbb{R}^{N m}$ and $\lambda^\star \in \mathbb{R}^m$,
  abbreviated for $\lambda^t - \mathbf{1}\lambda^\star$ as written explicitly in the proof on line
  1528 (`consensusLift N m lamStar`).
- **Dual step sign & proxy argument typos in Algorithm 1 / `(9)` / Algorithm 2**: Algorithm 1
  (line 1138) and Algorithm 2 (line 1569) place a single minus sign before the stacked primal-dual
  update block while `(4b)` and `(9b)` have $+$ on the dual block; `(9b)` (`\label{eq:distributed_primadual_aggregate}`,
  line 1210), the unnumbered `align*` block following `(9c)` (lines 1222–1228), and Algorithm 2
  (lines 1554–1580) also contain minor subscript/argument typos such as
  $\hat\alpha^x(\lambda^t, z^t)$ and $\hat\alpha_j^x$ inside agent $i$'s local step. All updates are
  formalized from the unambiguous componentwise formulas `(4a)`–`(4b)`, `(7a)`–`(7b)`, and
  `(9a)`–`(9c)`.
- **Section 6 converter loss at the origin**: Equation `(21)` (`\label{eq:ploss}`, line 1631) writes
  $P_{\mathrm{loss}}^i(x_i) = a_i \lVert x_i \rVert^2 + b_i \lVert x_i \rVert + c_i$; when
  $b_i \ne 0$, the Euclidean norm term is non-differentiable at $x_i = 0$
  (`not_differentiableAt_microgridLoss_zero`), whereas `microgrid_isProblemAssumptions` establishes
  Assumption 1 in the smooth quadratic regime $b_i = 0$.

## Source & Attribution

- **Title**: *Distributed Constraint-Coupled Optimization: Harnessing ADMM-consensus for robustness*
- **Author(s)**: Mohamed Abdelmouamin Messilem, Guido Carnevale, Ruggero Carli
- **Copyright**: Copyright © 2025 Mohamed Abdelmouamin Messilem, Guido Carnevale, Ruggero Carli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.06763 (`arXiv:2502.06763v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, algorithms, intermediate lemmas, and main convergence results are proved in Lean 4
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with **zero
megatheorems** and **zero open-conjecture hypotheses**:

- **Local constraint offset splitting (`∑ i, b_loc i = b`)**: Equation `(7a)`
  of the source writes $A_i x_i^t - b_i$, whereas equations `(5)`, `(6a)`, Algorithm 1, the unnumbered aggregate input display
  $g(x, \lambda)$ (`main_.tex:1233`), and Algorithm 2 write $A_i x_i^t - b$.
  Because the consensus-ADMM proxy averages the local inputs across all $N$ agents, using an
  unsplit $A_i x_i - b$ on each agent reconstructs $\frac{1}{N}(A x - N b)$ rather than
  $\frac{1}{N}(A x - b)$ whenever $N \ge 2$ and $b \ne 0$, shifting the limit point to
  $A x = N b$. The distributed algorithm and Theorem 1 are therefore parameterized by local offsets
  `b_loc : Fin N → ConsensusDual m` satisfying `∑ i, b_loc i = b` (including the canonical uniform
  split `b_loc i := (1 / N) • b` in `distTraj_uniform_split_exp_decay`), and standing-assumption
  counterexamples for the unsplit choice are proved in `ErrataWitnesses.lean` and documented in
  `## Formalization Notes`.
- **Section 5 (Algorithm 2)**: The source introduces the asynchronous and packet-loss protocol
  (`Algorithm 2`) with qualitative remarks on local update gating and does not
  state an asynchronous convergence theorem. We formalize the time-varying protocol `robustAlgStep`
  / `robustAlgTraj`, its exact reduction to `distStep` when all agents are active and all packets
  arrive (`robustAlgStep_all_active_recv_eq_distStep`), its local freeze/update rules
  (`robustAlgStep_local_cases`), and fixed-point invariance of the optimal consensus-ADMM state
  under arbitrary activation and packet-loss schedules (`robustAlgStep_fixed_of_consensus`).
- **Section 6 (Three-phase microgrid case study)**: Section 6 formulates an illustrative numerical
  optimization problem (`(19)`–`(23)`, `\label{eq:cost}`–`\label{eq:problem_dis}`) without theorems;
  Figure 1 (`Accuracy.jpg`) is an empirical simulation plot not included in the arXiv TeX bundle.
  We formalize the 6-dimensional `dq`-current cost and Kirchhoff coupling model (`microgridCost`,
  `microgridCoupling`), prove that the smooth quadratic regime `b = 0` (`R_g > 0`, `a_j > 0`)
  satisfies `IsProblemAssumptions` (`microgrid_isProblemAssumptions`), and prove that when
  `b_j ≠ 0` the Euclidean norm term $b_j \lVert x_j \rVert$ in `(21)` is not
  differentiable at the origin (`not_differentiableAt_microgridLoss_zero`).

## Shared Prerequisite Modules (`PaperLib/`)

The paper's cited external building blocks—discrete-time two-timescale composite Lyapunov
convergence (Carnevale et al., 2024) and directed-edge consensus-ADMM spectral reduction
(Bastianello et al., 2021; Carnevale et al., 2025)—are formalized from scratch under standard Lean
axioms in three reusable modules:

- `PaperLib/Optimization/DiscreteTimescale/CompositeLyapunov.lean`: Coupled slow-fast discrete
  systems (`Optimization.twoTimeScaleStep`, `Optimization.twoTimeScaleTraj`), slow and fast
  Lyapunov certificates (`Optimization.IsSlowLyapunov`, `Optimization.IsFastLyapunov`), explicit
  stepsize threshold $\bar\gamma > 0$ and exponential decay
  (`Optimization.exists_stepsize_twoTimeScale_exp_decay`), and discrete-time Stein series
  construction of quadratic fast Lyapunov functions for Schur-stable linear operators
  (`Optimization.exists_isFastLyapunov_of_isSchurStable`).
- `PaperLib/Optimization/ConsensusADMM/Operator.lean`: Involutive dart-reversal matrix $S$,
  tail-incidence matrix $D$, degree-resolvent $H$, strongly convex local ADMM variational
  subproblem (`Optimization.isMinOn_admmLocalProxy_subproblem`), affine Peaceman–Rachford operator
  $T z + g(u)$, and fixed-point consensus averaging on preconnected graphs.
- `PaperLib/Optimization/ConsensusADMM/Spectral.lean`: Orthonormal basis matrices $B$ and $M$ for
  $\ker(I - T)$ and $\ker(I - T)^\perp$, proxy invariance under $\ker(I - T)$
  (`Optimization.admmLocalProxy_eq_reducedProxy`), strict contractivity and Schur stability of the
  reduced operator $T_\perp = M^\top T M$ for $\rho > 0$ and $\beta \in (0, 1)$
  (`Optimization.consensusAdmmReducedMatrix_isSchurStable`), parameterized equilibrium $z_\perp^{\mathrm{eq}}(u)$
  with exact average reconstruction on connected graphs
  (`Optimization.consensusAdmmReducedProxy_eq_avg_of_connected`), and global Lipschitz continuity of
  $u \mapsto z_\perp^{\mathrm{eq}}(u)$.

## Paper Section-to-Module Mapping

| Paper Section / Item (`main_.tex`) | Module (`Papers/arxiv_2502_06763/`) | Key Declarations |
|:--- |:--- |:--- |
| §2 Problem formulation `(1)`, Assumptions 1–2, standard Lagrangian $L$, consensus Lagrangian $\mathcal{L}$ `(2)` | `ProblemSetup.lean` | `PrimalSpace`, `ConsensusDual`, `AgentDual`, `coupledMatrix`, `coupledLin`, `IsProblemAssumptions`, `stdLagrangian`, `IsStdSaddlePoint`, `existsUnique_stdSaddlePoint`, `consensusLagrangian`, `IsConsensusSaddlePoint`, `existsUnique_consensusSaddlePoint`, `consensusSaddlePoint_eq_consensusLift` |
| §3 Centralized primal-dual dynamics `(3a)`–`(4b)` & §4.2 Aggregate drift `(10)`–`(11)`, Lemma 1 (`\label{lemma:centralized_method}`, `(12a)`–`(12d)`), Appendix A proof `(A.1)`–`(A.8)` | `CentralizedAnalysis.lean` | `centralizedDrift`, `centralizedStep`, `centralizedTraj`, `centralizedDrift_eq_zero_iff`, `existsUnique_centralizedDrift_eq_zero`, `centralizedLyapunov`, `lemma_centralized_method`, `isSlowLyapunov_centralizedLyapunov`, `lipschitz_centralizedDrift` |
| §3 Consensus-ADMM proxy `(5)`–`(7b)`, §4.1 Aggregate reformulation `(9a)`–`(9c)`, §4.3 Orthogonal decomposition `(13)`–`(17)` & Lemma 2 (`\label{lemma:lyapunov_pz}`, `(18a)`–`(18c)`) | `DistributedConsensus.lean` | `admmNodeInput`, `localPrimalProxy`, `localDualProxy`, `isMinOn_localProxy_subproblem`, `distSlowDrift`, `distAdmmStep`, `distStep`, `distTraj`, `admmBasisB`, `admmBasisM`, `zKerProj`, `zPerpProj`, `distSlowDrift_eq_reduced`, `admmReducedStep`, `admmReducedEq`, `distTraj_proj_eq_twoTimeScaleTraj`, `distReducedDrift_admmReducedEq`, `exists_admm_fastLyapunov`, `lipschitz_admmReducedEq`, `lipschitz_distReducedDrift` |
| §3 Algorithm 1 & Theorem 1 (`\label{th:convegence}`, `(8)`), §4.4 Proof of Theorem 1, §5 Algorithm 2, §6 Microgrid model `(19)`–`(23)` | `DistributedConvergence.lean` | `algOneProxy`, `algOnePrimalStep`, `algOneDualStep`, `algOneDartStep`, `distTraj_succ_algOne_eq`, `distTraj_exp_decay`, `distTraj_primal_dual_exp_decay`, `distTraj_uniform_split_exp_decay`, `robustAlgStep`, `robustAlgTraj`, `robustAlgStep_all_active_recv_eq_distStep`, `robustAlgStep_local_cases`, `robustAlgStep_fixed_of_consensus`, `microgridCost`, `microgridCoupling`, `microgrid_isProblemAssumptions`, `not_differentiableAt_microgridLoss_zero`, `twoAgent_distributedConvergence_witness` |
| Source discrepancy counterexamples on connected 2-agent instance | `ErrataWitnesses.lean` | `unsplit_offset_not_fixedPt_twoAgent`, `unsplit_offset_not_tendsto_twoAgent`, `unparenthesized_dualDrift_nonzero_twoAgent` |
