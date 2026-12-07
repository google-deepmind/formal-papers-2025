# Adaptive Control with Set-Point Tracking and Linear-like Closed-loop Behavior (`arXiv:2508.12225v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mohamad T. Shahab, *"Adaptive Control with Set-Point Tracking and Linear-like Closed-loop Behavior"*, `arXiv:2508.12225v1` (`cdc25_pp_arxiv_v1.tex`).

## Formalization Notes

All items below refer strictly to `cdc25_pp_arxiv_v1.tex` (`arXiv:2508.12225v1`).

### 1. Missing $\rho^{-N}$ Factor and $j = 0$ Index in Kreisselmeier Gain Bound (Appendix, lines 1547–1559)

- **Location**: Appendix, unnumbered display equation immediately following Proposition 3 (`\label{prop2}`, lines 1547–1559).
- **Issue**: The paper writes
  $$\overline{\gamma} = \left[\gamma_1 + \sum_{i=0}^2 \beta_i\right]^N \sup_{j \ge 0} \left(\frac{\sqrt[N]{\gamma_1}}{\rho}\left[\sigma + \gamma_1 \sum_{i=0}^2 (N\alpha_i + \beta_i)(jN)^{\frac{i-2}{2}}\right]\right)^{jN}.$$
  This printed expression has two algebraic discrepancies:
  1. For $j = 0$, the exponent $(i - 2)/2$ for $i \in \{0, 1\}$ evaluates to $-1$ and $-1/2$ at $jN = 0$. The $t - \tau = jN + r$ ($0 \le r < N$) remainder blocks require $\rho^{-r} \le \rho^{-N}$, so the prefactor is $\bigl[(\gamma_1 + \sum_{i=0}^2 \beta_i) / \rho\bigr]^N$ together with $\max\{1, \sup_{j \ge 1} q(j)^{jN}\}$ (covering $j = 0$).
  2. Without the $\rho^{-N}$ factor, when $\rho \in (0, 1)$ is small enough relative to $\gamma_1 + \sum_{i=0}^2 \beta_i$, the printed prefactor times $\rho^{t-\tau}$ drops below $\|\Phi_{A+\Delta}(t, \tau)\|$ on remainder steps $0 < t - \tau < N$.
- **Resolution & Formalization**:
  - `PaperLib.Optimization.Control.DiscreteLyapunov.Kreisselmeier` (`Dynamics.kreisselmeierGainBound`) formalizes the amended bound $\overline{\gamma} = \bigl[(\gamma_1 + \sum_{i=0}^2 \beta_i)/\rho\bigr]^N \max\{1, \sup_{j \ge 1} q(j)^{jN}\}$ and proves $\|\Phi_{A+\Delta}(t, \tau)\| \le \overline{\gamma} \rho^{t - \tau}$ for all $t \ge \tau \ge t_0$.
  - `Papers/arxiv_2508_12225/Errata.lean` (`kreisselmeier_paperFormula_counterexample`) constructs a concrete $1 \times 1$ system ($A(t) = [1/25]$, $\Delta(0) = [1/25]$, $\Delta(t) = 0$ for $t \ne 0$, $\sigma = 1/25$, $\gamma_1 = 1001/1000$, $\beta_0 = 1/25$, $\alpha_i = \beta_1 = \beta_2 = 0$, $\rho = 1/15$, $N = 3$) satisfying every hypothesis (i)–(iii) of Proposition 3, where both the $j \ge 0$ and $j \ge 1$ printed formulas give bounds strictly less than $\|\Phi_{A+\Delta}(1, 0)\| = 2/25$ at $(t, \tau) = (1, 0)$, while `Dynamics.kreisselmeier_discreteTransition_bound` holds for all $t \ge \tau \ge 0$.

### 2. Omitted Lower-Right $I_n$ Block in Lifting Matrix $\mathcal{V}_n$ Display (Section II, lines 589–611)

- **Location**: Section II, display matrix following line 589 (`cdc25_pp_arxiv_v1.tex`, lines 589–611).
- **Issue**: Line 589 states $\mathcal{V}_n \in \mathbb{R}^{(2n+1) \times (2n+1)}$, and lines 616–632 apply $\mathcal{V}_n$ to $[1, a_1, \dots, a_n, b_1, \dots, b_n]^\top$ to produce $\theta^* = [\overline{a}_1, \dots, \overline{a}_{n+1}, b_1, \dots, b_n]^\top$. However, the displayed matrix in lines 591–609 shows only the upper-left $(n+1) \times (n+1)$ bidiagonal block acting on $[1, a_1, \dots, a_n]^\top$ and omits the lower-right $n \times n$ identity block $I_n$ acting on $[b_1, \dots, b_n]^\top$ (zeroing rows $n+1, \dots, 2n$ if read literally).
- **Resolution & Formalization**:
  - `Papers/arxiv_2508_12225/PlantModel.lean` (`liftingMatrix`, `det_liftingMatrix`, `isUnit_liftingMatrix`, `liftParam_eq_liftingMatrix_mulVec`) defines $\mathcal{V}_n = \mathrm{diag}(L_{n+1}, I_n) \in \mathbb{R}^{(2n+1) \times (2n+1)}$, proves $\det(\mathcal{V}_n) = (-1)^n$ (so $\mathcal{V}_n$ is invertible for all $n$), and proves $\mathcal{V}_n [1, \theta^\top]^\top = \theta^*$.
  - `Papers/arxiv_2508_12225/Errata.lean` (`truncatedLiftingMatrix`, `det_truncatedLiftingMatrix_eq_zero`, `truncatedLiftingMatrix_mulVec_tail`) verifies that the matrix omitting the lower-right $I_n$ block is singular ($\det = 0$ for $n > 0$) and annihilates all $b_1, \dots, b_n$ entries whenever $b \ne 0$.

## Source & Attribution

- **Title**: *Adaptive Control with Set-Point Tracking and Linear-like Closed-loop Behavior*
- **Author(s)**: Mohamad T. Shahab
- **Copyright**: Copyright © 2025 Mohamad T. Shahab (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.12225 (`arXiv:2508.12225v1`); arXiv eess.SY (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

| Module | Paper Section | Contents |
|---|---|---|
| `Papers/arxiv_2508_12225.lean` | Barrel export | Re-exports all 10 formalization modules |
| `Papers/arxiv_2508_12225/PlantModel.lean` | Section II | Bi-infinite & causal ARX plant (`IsPlantTrajectory`, `IsPlantTrajectoryFrom`), admissibility & nonzero static gain assumptions, lifting matrix $\mathcal{V}_n$, lifted parameter set $\overline{\mathcal{S}}$, coprimeness, and auxiliary regressor form |
| `Papers/arxiv_2508_12225/ParameterEstimator.lean` | Subsection III-A | Modified projection parameter estimator, single-step Lyapunov inequality, and Proposition 1(i)–(ii) |
| `Papers/arxiv_2508_12225/ControlLaw.lean` | Subsection III-B & Section IV | Target characteristic polynomial $z^{2n+1}\mathbf{A}^*(z^{-1})$, Schur root radius $\underline{\lambda}$, Sylvester/Bézout Diophantine controller synthesis, and global Lipschitz continuity of $K_{\theta^*}$ on $\overline{\mathcal{S}}$ |
| `Papers/arxiv_2508_12225/ClosedLoopMatrix.lean` | Section IV | $(2n+1)\times(2n+1)$ closed-loop auxiliary matrix $\mathcal{A}_{\theta^*}$ and algebraic characteristic polynomial identity $\det(z I_{2n+1} - \mathcal{A}_{\theta^*}) = z^{2n+1}\mathbf{A}^*(z^{-1})$ |
| `Papers/arxiv_2508_12225/ClosedLoopDynamics.lean` | Subsection III-B, Section IV & Appendix | Causal and bi-infinite closed-loop trajectory specifications (`IsClosedLoopTrajectory`, `IsPlantClosedLoopTrajectory`), constructive recursive existence, state-space perturbation model $\psi(t+1) = [\mathcal{A}_{\hat{\theta}(t)} + \Xi(t)]\psi(t)$, compactness bounds, crude growth bound, and uniform frozen-time exponential bound |
| `Papers/arxiv_2508_12225/ClosedLoopAnalysis.lean` | Section IV & Appendix | Cauchy–Schwarz cumulative perturbation/variation bounds, Kreisselmeier LTV stability on $S_{\mathsf{good}}$, and Proposition 2 |
| `Papers/arxiv_2508_12225/StateBound.lean` | Section V & Appendix | Overall state vector $\phi(t) \in \mathbb{R}^{2(n+1)}$, Claim 1 on $\psi(t)$, and input-output state reconstruction |
| `Papers/arxiv_2508_12225/MainResult.lean` | Section V & Appendix | Theorem 1(i) linear-like bound, Remark 2 bounded-gain-with-bias inequality, time-domain Bézout output identity, Theorem 1(ii) asymptotic set-point tracking, and combined Theorem 1 |
| `Papers/arxiv_2508_12225/SimulationExample.lean` | Section VI | Second-order unstable non-minimum-phase simulation plant, parameter boxes $\mathcal{S}$ and $\overline{\mathcal{S}}_{\mathrm{box}}$, $\mathbf{A}^*(z^{-1}) = 1 - \frac{3}{5}z^{-1}$, and constructive trajectory inhabitation of Theorem 1 |
| `Papers/arxiv_2508_12225/Errata.lean` | Section II & Appendix | Formal counterexamples for the Kreisselmeier gain bound formula and omitted $I_n$ block in the $\mathcal{V}_n$ display (see `## Formalization Notes`) |

## Paper-to-Lean Fidelity Table

| Paper Item | Source Location (`cdc25_pp_arxiv_v1.tex`) | Lean Identifier (`Papers.arxiv_2508_12225.*`) | Statement Fidelity | Proof Fidelity | Axioms | Notes |
|---|---|---|---|---|---|---|
| Plant difference equation | Sec. II, lines 464–504 | `IsPlantTrajectory`, `IsPlantTrajectoryFrom` | Exact | Exact | Standard Lean axioms | Bi-infinite ($t \in \mathbb{Z}$) and causal ($t \ge t_0$) forms |
| Standing Assumptions 1 & 2 | Sec. II, lines 506–530 | `IsAdmissibleParamSet`, `HasNonzeroStaticGain` | Exact | Exact | Standard Lean axioms | Convex compact coprime $\mathcal{S}$; $\sum_{j=1}^n b_j \ne 0$ |
| Lifting matrix $\mathcal{V}_n$ & lifted set $\overline{\mathcal{S}}$ | Sec. II, lines 588–651 | `liftingMatrix`, `liftParam`, `auxParamSet` | Exact (corrected) | Exact | Standard Lean axioms | Includes lower-right $I_n$ block (`## Formalization Notes` #2) |
| Coprimeness & nonzero static gain on $\overline{\mathcal{S}}$ | Sec. II, lines 683–685 | `isCoprime_auxPoly_of_mem_auxParamSet`, `auxStaticGain_ne_zero` | Exact | Exact | Standard Lean axioms | Proved via root sharing / polynomial algebra |
| Auxiliary plant regressor identity | Sec. II, lines 652–677 | `auxOutput_eq_inner_regressor` | Exact | Exact | Standard Lean axioms | $\overline{y}(t+1) = \psi(t)^\top \theta^* + \overline{w}(t)$ |
| Modified projection estimator | Subsec. III-A, lines 752–802 | `estimatorPreUpdate`, `estimatorStep` | Exact | Exact | Standard Lean axioms | Uses `GameTheory.hilbertProjection` |
| Proposition 1(i)–(ii) | Subsec. III-A, lines 805–872 | `estimator_lyapunov_bound`, `estimator_step_norm_le_of_le_norm_sq`, `estimator_large_regressor_lyapunov_bound` | Exact | Exact | Standard Lean axioms | Full Lyapunov & large-regressor estimates |
| Target polynomial, Bézout equation & control law | Subsec. III-B, lines 880–953 | `charTargetPoly`, `IsSchurTargetPoly`, `bezout_controller_eq`, `bezout_controller_unique`, `controlGainVec` | Exact | Exact | Standard Lean axioms | Solved via Sylvester resultant invertibility |
| Lipschitz continuity of $K_{\theta^*}$ on $\overline{\mathcal{S}}$ | Appendix, lines 1644–1664 | `continuousOn_controlGainVec`, `exists_lipschitz_controlGainVec_on_auxParamSet` | Exact | Exact | Standard Lean axioms | Resolvent identity on compact $\overline{\mathcal{S}}$ |
| Closed-loop matrix $\mathcal{A}_{\theta^*}$ & characteristic polynomial | Sec. IV, lines 974–1026 | `closedLoopAuxMatrix`, `charpoly_closedLoopAuxMatrix_eq_bezout`, `charpoly_closedLoopAuxMatrix` | Exact | Exact | Standard Lean axioms | Block column elimination + cycle sign |
| Closed-loop state recursion & perturbation $\Xi(t)$ | Subsec. III-B & Sec. IV, lines 942–1045 | `IsClosedLoopTrajectory`, `IsPlantClosedLoopTrajectory`, `exists_closedLoopTrajectory`, `closedLoopPsi_succ_eq_add_single`, `perturbationMatrix` | Exact | Exact | Standard Lean axioms | Causal pre-`t₀` initial history via `effectiveDisturbance` |
| Crude bound & uniform frozen-time exponential bound | Appendix, lines 1460–1486, 1603–1620 | `norm_regressorVec_succ_le`, `exists_uniform_frozen_pow_bound` | Exact | Exact | Standard Lean axioms | Compact finite-subcover over Stein stability |
| Kreisselmeier LTV stability | Appendix, lines 1497–1560 | `Dynamics.kreisselmeier_discreteTransition_bound` (from `PaperLib.Optimization.Control.DiscreteLyapunov.Kreisselmeier`) | Exact (corrected) | Exact | Standard Lean axioms | Missing $\rho^{-N}$ & $j=0$ index fixed (`## Formalization Notes` #1) |
| Proposition 2 | Sec. IV & Appendix, lines 1070–1112, 1572–1944 | `prop_2_large_regressor_bound` | Exact | Exact | Standard Lean axioms | $S_{\mathsf{good}}$ / $S_{\mathsf{bad}}$ decomposition |
| Claim 1 | Appendix, lines 2070–2143 | `claim_1_regressor_bound` | Exact | Exact | Standard Lean axioms | $S_{\mathsf{L}}$ / $S_{\mathsf{S}}$ decomposition |
| Theorem 1(i) | Sec. V & Appendix, lines 1179–1203, 2145–2398 | `theorem_1_linear_like_bound` | Exact | Exact | Standard Lean axioms | Uniform $\gamma > 0$ independent of $(t_0, \theta, \boldsymbol{\phi}_0, \theta_0, \mu, r, w)$ |
| Remark 2 (bounded gain with bias) | Sec. V, lines 1237–1253 | `remark_2_bounded_gain_with_bias` | Exact | Exact | Standard Lean axioms | Geometric series bound $(1-\lambda)^{-1} M_w$ |
| Theorem 1(ii) | Sec. V & Appendix, lines 1206–1208, 2400–2562 | `frozen_time_bezout_output_identity`, `theorem_1_asymptotic_tracking`, `theorem_1_main` | Exact | Exact | Standard Lean axioms | Commutator terms explicitly bounded & shown $o(1)$; holds for all $\boldsymbol{\phi}_0$ and constant $w(t)$ ($t \ge t_0$) |
| Simulation example (`n = 2`) | Sec. VI, lines 1306–1381 | `simSet`, `simAuxBox`, `simAStar`, `simTheta`, `simTheta0`, `exists_sim_closedLoopTrajectory_theorem_1` | Exact | Exact | Standard Lean axioms | Verifies Theorem 1 directly at $t_0 = 0$ with $w(t) = 1/2$ |

## Formalization Design Notes

1. **Causal vs. bi-infinite initial conditions (`IsClosedLoopTrajectory` vs. `IsPlantClosedLoopTrajectory`)**:
   Proposition 2 and Claim 1 use the difference disturbance $\overline{w}(t_0) = w(t_0) - w(t_0 - 1)$ at $t = t_0$, which relies on the plant equation at $t = t_0 - 1$ (`IsPlantClosedLoopTrajectory`). In `MainResult.lean`, causal trajectories `IsClosedLoopTrajectory` impose the plant difference equation only for $t \ge t_0$ so that arbitrary initial states $\boldsymbol{\phi}_0 \in \mathbb{R}^{2(n+1)}$ are decoupled from $w$; replacing pre-$t_0$ values of $w$ by `effectiveDisturbance` yields a bi-infinite `IsPlantClosedLoopTrajectory`, and shifting to $t_1 = t_0 + 1$ makes $\overline{w}(t) = 0$ for all $t \ge t_1$ under any disturbance constant on $[t_0, \infty)$.
2. **Time-varying gain commutator in `frozen_time_bezout_output_identity`**:
   At time $s$, applying the Bézout identity frozen at $\hat{\theta}(s - 1)$ alongside the actually applied control differences $\overline{u}(s - r) = K_{\hat{\theta}(s - 1 - r)}^\top \psi(s - 1 - r)$ yields an additional finite sum $\sum_{r=1}^n b_r(\hat{\theta}(s - 1)) (K_{\hat{\theta}(s - 1 - r)} - K_{\hat{\theta}(s - 1)})^\top \psi(s - 1 - r)$ beyond the prediction-error terms in `\eqref{y_track2}`. Since $\hat{\theta}(t+1) - \hat{\theta}(t) \to 0$, $K_{\theta^*}$ is Lipschitz on compact $\overline{\mathcal{S}}$, and $\psi(t)$ is bounded, this commutator vanishes as $s \to \infty$.
