# Formalization of `arXiv:2501.17333`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies and hypothesis clarifications identified in the compiled LaTeX source (`arXiv:2501.17333`) during formalization, together with compiling counterexamples in [`Errata.lean`](Papers/arxiv_2501_17333/Errata.lean) (and [`NomOptimization.lean`](Papers/arxiv_2501_17333/NomOptimization.lean)) and amended theorem statements in [`NNControlStability.lean`](Papers/arxiv_2501_17333/NNControlStability.lean).

### 1. Theorem 2.1 (Eq. (5), Section 2, lines 215–221)

- **Source statement**: For any $r \in \mathcal{R}$, the nominal one-step-ahead predictive control law ensures
  $$\|x(t) - \bar{x}_r\| \le \frac{3\sqrt{\bar{\lambda}_P}\,\delta}{\theta}$$
  for all $t \ge 0$, where $\bar{\lambda}_P = \sup_{t \ge 0} \lambda_{\max}(P^\ast(t))$ and $\delta = \sup_{t \ge 0} \|f(x(t)) - A_t x(t)\|$.
- **Note**:
  1. At $t = 0$, $x(0) = x_0$ is arbitrary, so $\|x(0) - \bar{x}_r\|$ need not satisfy the bound (for example, when $\delta = 0$ and $x_0 \ne \bar{x}_r$, the right-hand side is $0$ while $\|x(0) - \bar{x}_r\| > 0$).
  2. Even for $t \ge 1$ or asymptotically as $t \to \infty$, changing coordinates between the weighted norm $\|\cdot\|_{P^\ast(t)}$ and the Euclidean norm $\|\cdot\|$ introduces the conditioning factor $\sqrt{\bar{\lambda}_P / \underline{\lambda}_P}$, where $\underline{\lambda}_P = \inf_{t \ge 0} \lambda_{\min}(P^\ast(t)) > 0$, and time-varying $P^\ast(t)$ requires bounding $\|P^\ast(t+1) - P^\ast(t)\| \le \Delta^\ast_P$ together with a positive effective decay margin $\beta_0 = \theta - \sqrt{\Delta^\ast_P}\sqrt{\bar{\lambda}_P / \underline{\lambda}_P} > 0$.
- **Counterexample**: `erratum_theorem21_initial_time` in [`Errata.lean`](Papers/arxiv_2501_17333/Errata.lean) constructs a controllable 2D linear system ($A = \frac{1}{2} I_2$, $B = [1, 0]^\top$, $\delta = 0$, $\bar{x}_r = 0$, $x_0 = (1, 0)^\top$, $\theta = 1$) where $\|x(0) - \bar{x}_r\| = 1 > 0 = 3\sqrt{\bar{\lambda}_P}\,\delta/\theta$.
- **Formalization**: `theorem_2_1_repaired` and `theorem_2_1_repaired_unit` in [`NNControlStability.lean`](Papers/arxiv_2501_17333/NNControlStability.lean) provide uniform all-time max-bounds ($\|x(t) - \bar{x}_r\| \le \max(V(0), r_{\mathrm{level}}) / \sqrt{\underline{\lambda}_P}$ in general, and $\|x(t) - \bar{x}_r\| \le \max(\|x(0) - \bar{x}_r\|, \delta / \theta)$ when $P^\ast(t) = I_n$ with $0 < \theta < 1$) together with eventual asymptotic bounds $r_{\mathrm{level}} / \sqrt{\underline{\lambda}_P} + \varepsilon$ (respectively $\delta / \theta + \varepsilon$) for every $\varepsilon > 0$, where $r_{\mathrm{level}} = \max(\alpha_0, \sqrt{\bar{\lambda}_P}\,\alpha_0 / \beta_0)$ and $\alpha_0 = (\sqrt{\bar{\lambda}_P} + \sqrt{\Delta^\ast_P})\,\delta$. (The explicit decaying $\rho^t$ transient for general affine contraction recurrences is proved in `affine_seq_bound` in [`Defs.lean`](Papers/arxiv_2501_17333/Defs.lean) and exposed directly in `nnControl_repaired_stability`.)

### 2. Time-Varying $P^\ast(t)$ vs. $P^\ast(t+1)$ in Proof of Theorem 4.2 (Section 4, line 539)

- **Source statement**: In the proof of Theorem 4.2 (Section 4, line 539), the paper states
  $$\|f(x(t)) + g(x(t)) u^\ast(t) - \bar{x}_r\|_{P^\ast(t+1)} - \|x(t) - \bar{x}_r\|_{P^\ast(t)} \le 3\sqrt{\bar{\lambda}_P}\,\delta - \theta \|x(t) - \bar{x}_r\|.$$
- **Note**: Constraint Eq. (3d) at time $t$ uses a single matrix $P^\ast(t)$ in both terms:
  $$\|x^+ - \bar{x}_r\|_{P^\ast(t)} - \|x(t) - \bar{x}_r\|_{P^\ast(t)} \le -\theta \|x(t) - \bar{x}_r\|.$$
  Replacing $P^\ast(t)$ by $P^\ast(t+1)$ in the first term omits the matrix variation $\|P^\ast(t+1) - P^\ast(t)\|$. Even on a controllable linear system ($\delta = 0$, $\Delta u = \Delta P = 0$), successive optimal matrices $P^\ast(0)$ and $P^\ast(1)$ can rescale between steps so that $\|x(1) - \bar{x}_r\|_{P^\ast(1)} - \|x(0) - \bar{x}_r\|_{P^\ast(0)}$ is arbitrarily large and positive.
- **Counterexample**: `erratum_line539_timeVaryingP` in [`Errata.lean`](Papers/arxiv_2501_17333/Errata.lean) exhibits a controllable 2D linear system ($A = \begin{bmatrix} 0 & 1000 \\ 9/10 & 0 \end{bmatrix}$, $B = [1, 0]^\top$, $\delta = 0$, $\theta = 1$, $P \succeq \frac{1}{100} I_2$) starting at $x_0 = (2, 0)^\top$ where every pair of consecutive one-step optimal solutions satisfies $\|x(1)\|_{P^\ast(1)} - \|x(0)\|_{P^\ast(0)} > 96 > -2 = 3\sqrt{\bar{\lambda}_P}\,\delta - \theta\|x(0)\|$.
- **Formalization**: `optimalStep_lyapunov_descent_drift` and `nnControl_repaired_stability` in [`NNControlStability.lean`](Papers/arxiv_2501_17333/NNControlStability.lean) incorporate the temporal drift bound $\|P^\ast(t+1) - P^\ast(t)\| \le \Delta^\ast_P$, adding $\sqrt{\Delta^\ast_P}\,\|x^+ - \bar{x}_r\|$ to the step-by-step Lyapunov bound.

### 3. Unconstrained Vector Triangle Inequality for $\tilde{P}(t+1)$ in Eq. (14) (Section 4, line 526; Section 1, line 104)

- **Source statement**: Section 1 (line 104) defines $\|x\|_Q = \sqrt{|x^\top Q x|}$ for arbitrary $Q \in \mathbb{R}^{n \times n}$, and Section 4 (line 526, Eq. (14)) applies the vector triangle inequality $\|z_1 + z_2\|_{\tilde{P}(t+1)} \le \|z_1\|_{\tilde{P}(t+1)} + \|z_2\|_{\tilde{P}(t+1)}$ to $\tilde{P}(t+1) = P^\ast(t+1) + \Delta P(t+1)$ without assuming $\tilde{P}(t+1) \succeq 0$. (By contrast, Footnote 2 at line 532 states the matrix-sum inequality $\|z\|_{Q_1} - \|z\|_{Q_2} \le \|z\|_{Q_1 + Q_2} \le \|z\|_{Q_1} + \|z\|_{Q_2}$ for a fixed vector $z$, which holds universally for arbitrary $Q_1, Q_2 \in \mathbb{R}^{n \times n}$ and is proved in `absWeightedNorm_add_le` and `sub_absWeightedNorm_le_add`.)
- **Note**: When $Q$ is indefinite (for instance, if $\Delta P(t+1)$ destroys positive semidefiniteness of $\tilde{P}(t+1)$), the functional $z \mapsto \sqrt{|z^\top Q z|}$ vanishes on the isotropic cone $\{z : z^\top Q z = 0\}$, which is not closed under vector addition; hence the vector triangle inequality $\|z_1 + z_2\|_Q \le \|z_1\|_Q + \|z_2\|_Q$ fails without $Q \succeq 0$, and no finite constant $C$ can bound $\|z_1 + z_2\|_Q \le C(\|z_1\|_Q + \|z_2\|_Q)$ for arbitrary indefinite $Q$.
- **Counterexample**: `erratum_indefinite_triangle_inequality` in [`Errata.lean`](Papers/arxiv_2501_17333/Errata.lean) takes $Q = \mathrm{diag}(1, -1)$, $z_1 = (1, 1)^\top$, and $z_2 = (1, -1)^\top$, giving $\|z_1\|_Q + \|z_2\|_Q = 0 < 2 = \|z_1 + z_2\|_Q$.
- **Formalization**: `absWeightedNorm_add_vec_le_of_posSemidef` in [`Defs.lean`](Papers/arxiv_2501_17333/Defs.lean) proves the exact vector triangle inequality $\|z_1 + z_2\|_Q \le \|z_1\|_Q + \|z_2\|_Q$ under $Q \succeq 0$ (and `nnDeltaV_le_split` in [`NNControlStability.lean`](Papers/arxiv_2501_17333/NNControlStability.lean) explicitly requires `(PStar (t + 1) + ΔP (t + 1)).PosSemidef`), while `absWeightedNorm_add_le` and `sub_absWeightedNorm_le_add` in [`Defs.lean`](Papers/arxiv_2501_17333/Defs.lean) formalize the Footnote 2 matrix-sum bounds $\|z\|_{Q_1} - \|z\|_{Q_2} \le \|z\|_{Q_1 + Q_2} \le \|z\|_{Q_1} + \|z\|_{Q_2}$ for arbitrary square matrices $Q_1, Q_2 \in \mathbb{R}^{n \times n}$.

### 4. Non-Invariance of Euclidean Ball $\Phi$ in Theorem 4.2 (Section 4, lines 513–575)

- **Source statement**: Theorem 4.2 claims that for sufficiently large $\theta$, the Euclidean ball $\Phi = \{x : \|x - \bar{x}_r\| \le \sigma\}$ is positively invariant, inferring positive invariance directly from $\Delta V(t) < 0$ whenever $\|x(t) - \bar{x}_r\| > \sigma$.
- **Note**: Even when $V(x, r, \tilde{P}) = \|x - \bar{x}_r\|_{\tilde{P}}$ decreases strictly outside $\Phi$ (and even with constant $\tilde{P} = P^\ast$ and $\Delta u = \Delta P = 0$), the Euclidean norm $\|x(t) - \bar{x}_r\|$ is not monotone along trajectories of an anisotropic Lyapunov function: a state inside the Euclidean ball $\{x : \|x - \bar{x}_r\| \le \sigma\}$ can lie in a higher Lyapunov sublevel set and map in one step to a state of strictly larger Euclidean norm outside $\Phi$.
- **Counterexample**: `erratum_theorem42_ball_not_invariant` in [`Errata.lean`](Papers/arxiv_2501_17333/Errata.lean) constructs a controllable 2D nilpotent affine system ($f(x) = (5x_2, \delta_0)^\top$, $g(x) = (0, 1)^\top$, $\bar{x}_r = 0$, $\bar{u}_r = (-\delta_0)$, $\delta_0 > 0$) where for **every** $\sigma > 0$, **every** $\theta > 0$, and **every** control $u$, the point $x_0 = (0, \sigma)^\top \in \Phi$ admits a feasible Lyapunov matrix $P = \mathrm{diag}(1, (5+\theta)^2)$ yet maps in one step to $x(1) = (5\sigma, \delta_0 + u_0)^\top$ with $\|x(1)\| \ge 5\sigma > \sigma$.
- **Formalization**: `nnControl_repaired_stability` and `nnControl_constMetric_positiveInvariantSet` in [`NNControlStability.lean`](Papers/arxiv_2501_17333/NNControlStability.lean) establish positive invariance of Lyapunov sublevel sets $\{x : \|x - \bar{x}_r\|_{\tilde{P}} \le R\}$ (for $R \ge \max(\alpha, \sqrt{\tilde{\lambda}_{\max}}\,\sigma)$), a uniform Euclidean bound over all $t \ge 0$, and asymptotic attractiveness of the Euclidean ball $\{x : \|x - \bar{x}_r\| \le \max(\alpha, \sqrt{\tilde{\lambda}_{\max}}\,\sigma)/\sqrt{\tilde{\lambda}_{\min}} + \varepsilon\}$ (which reduces to radius $\sqrt{\tilde{\lambda}_{\max}/\tilde{\lambda}_{\min}}\,\sigma + \varepsilon$ when $\beta < \sqrt{\tilde{\lambda}_{\max}}$).

### 5. Lower Bound on $\sigma$ in Remark 4.3 (Section 4, lines 579–581)

- **Source statement**: Remark 4.3 (lines 579–581, distinct from Remark 4.4 on retraining at lines 583–585) states that since $\theta$ is a design parameter, $\sigma$ in Eq. (20) can be made arbitrarily small by increasing $\theta$.
- **Note**: Feasibility of Eq. (3d) at any state $x \ne \bar{x}_r$ requires
  $$\theta \|x - \bar{x}_r\| \le \|x - \bar{x}_r\|_P - \|x^+ - \bar{x}_r\|_P \le \|x - \bar{x}_r\|_P \le \sqrt{\lambda_{\max}(P)}\,\|x - \bar{x}_r\|,$$
  which forces $\theta \le \sqrt{\lambda_{\max}(P)} \le \sqrt{\bar{\lambda}_P}$. Consequently, the nominal term $3\sqrt{\bar{\lambda}_P}\,\delta / \theta$ in Eq. (20) is bounded below by $3\delta$ whenever a feasible solution exists at any $x \ne \bar{x}_r$ (and for fixed $P$, $\theta$ cannot be increased past $\sqrt{\lambda_{\max}(P)}$ without rendering Eq. (3d) infeasible).
- **Counterexample / Proof**: `erratum_remark43_sigma_lower_bound` in [`Errata.lean`](Papers/arxiv_2501_17333/Errata.lean) proves in arbitrary dimension $n \ge 1$ that `IsOneStepFeasible f g θ x xBar u P` with $\theta > 0$ and $x \ne \bar{x}_r$ implies $\theta \le \sqrt{\lambda_{\max}(P)}$ and $3\delta \le 3\sqrt{\bar{\lambda}_P}\,\delta/\theta$.

### 6. Unattained Infimum over Open Cone $P \succ 0$ and Boundary Vanishing of $G_2$ (Section 2, Eq. (3c); Section 3, lines 375–380)

- **Source statement**: Problem (3) minimizes $J(x(t), r, u, P)$ over the open cone $P \succ 0$ (Eq. (3c)), and the NOM constraint penalty $G_2$ (Eq. (7b), lines 375–380) is defined as $0$ when $P \succ 0$ and $c |\lambda_{\min}(P)|$ otherwise.
- **Note**:
  1. Because $\{P : P \succ 0\}$ is open, the infimum of $J(x(t), r, u, P)$ over feasible $(u, P)$ need not be attained: minimizing $V(x(t), r, P)^2$ can drive an eigenvalue of $P$ to $0^+$ while keeping Eq. (3d) satisfied.
  2. On the boundary $\{P : P \succeq 0,\, \neg(P \succ 0)\}$ of singular positive-semidefinite matrices, $\lambda_{\min}(P) = 0$, so $G_2 = c |\lambda_{\min}(P)| = 0$ despite $P \nsucc 0$.
- **Counterexamples**:
  - `erratum_open_posDef_argmin_unattained` in [`Errata.lean`](Papers/arxiv_2501_17333/Errata.lean) constructs a controllable 2D linear system at $x_0 = (2, 0)^\top$ where every feasible $(u, P)$ has $J(x_0, 0, u, P) > 181/25 = 7.24$, while $u = 0$, $P(\varepsilon) = \mathrm{diag}((1 + \frac{9}{10}\sqrt{\varepsilon})^2, \varepsilon)$ ($\varepsilon \to 0^+$) approaches $181/25$ arbitrarily closely, so no minimizer exists in $P \succ 0$.
  - `nomConstraintPosDef_singular_psd_zero` in [`NomOptimization.lean`](Papers/arxiv_2501_17333/NomOptimization.lean) proves `nomConstraintPosDef c P = 0` for any singular positive-semidefinite matrix $P$.

### 7. Parenthesization in Discrete-Time Benchmark Equation (Section 5, Eq. (22b), line 695)

- **Source statement**: Line 695 (Eq. (22b)) writes $x_2(t+1) = x_2(t) + \Delta T(x_1(t)^3 + (x_2(t)^2 + 1))u(t)$, placing $u(t)$ outside the outer parenthesis so that it multiplies both $x_1(t)^3$ and $x_2(t)^2 + 1$.
- **Note**: The continuous-time system in lines 687–688 (Eqs. (21a)–(21b)) is $\dot{x}_1 = x_2$, $\dot{x}_2 = x_1^3 + (x_2^2 + 1)u$, whose forward-Euler discretization is $x_2(t+1) = x_2(t) + \Delta T x_1(t)^3 + \Delta T (x_2(t)^2 + 1) u(t)$. `simEulerDrift` and `simEulerGain` in [`SimulationWitness.lean`](Papers/arxiv_2501_17333/SimulationWitness.lean) formalize the exact forward-Euler discretization of lines 687–688.

### 8. Quantitative Hypotheses for Theorem 2.2 (Section 2)

- **Source statement**: Theorem 2.2 states qualitatively that when a NN trained to imitate the control scheme in Eq. (3) is utilized in the closed loop, the tracking error $\|x(t) - \bar{x}_r\|$ remains bounded and there exists $\vartheta > 0$ such that $\|x(t) - \bar{x}_r\| \le \vartheta$ as $t \to \infty$, without specifying quantitative error, metric, or contraction assumptions.
- **Note**: Without explicit conditions on the NN approximation errors $\Delta u(t)$ and $\Delta P(t)$, positive semidefiniteness and spectral conditioning of the perturbed Lyapunov matrix $\tilde{P}(t) = P^\ast(t) + \Delta P(t)$, step-to-step optimal metric drift, and a positive contraction margin, closed-loop boundedness need not follow.
- **Formalization**: `theorem_2_2_repaired` in [`NNControlStability.lean`](Papers/arxiv_2501_17333/NNControlStability.lean) establishes both conclusions (uniform boundedness $\exists B,\, \forall t,\, \|x(t) - \bar{x}_r\| \le B$ and eventual boundedness $\exists \vartheta > 0,\, \forall^\infty t,\, \|x(t) - \bar{x}_r\| \le \vartheta$) under the explicit quantitative hypotheses of `nnControl_repaired_stability`: $\mu_g$-Lipschitz continuity of $g$ on $\mathcal{X}$ with $x(t), \bar{x}_r \in \mathcal{X}$; pointwise one-step feasibility of $(u^\ast(t), P^\ast(t))$ for Eq. (3d) with uniform eigenvalue bounds $0 < \underline{\lambda}_P \le \lambda_{\min}(P^\ast(t)) \le \lambda_{\max}(P^\ast(t)) \le \bar{\lambda}_P$; positive semidefiniteness and uniform eigenvalue bounds $0 < \underline{\lambda}_{\tilde{P}} \le \lambda_{\min}(\tilde{P}(t)) \le \lambda_{\max}(\tilde{P}(t)) \le \bar{\lambda}_{\tilde{P}}$ on $\tilde{P}(t) = P^\ast(t) + \Delta P(t)$; uniform bounds $\delta$, $\overline{\Delta P}$, $\overline{\Delta u}$, and $\Delta^\ast_P$ on the linearization error, NN approximation errors, and metric drift; and a strictly positive effective contraction margin `0 < nnBeta`. Non-vacuity of these joint hypotheses is witnessed in `witness_nnControl_repaired_stability` in [`SimulationWitness.lean`](Papers/arxiv_2501_17333/SimulationWitness.lean).

## Source & Attribution

- **Title**: *A Guaranteed-Stable Neural Network Approach for Optimal Control of Nonlinear Systems*
- **Author(s)**: Anran Li, John P. Swensen, Mehdi Hosseinzadeh
- **Copyright**: Copyright © 2025 Anran Li, John P. Swensen, Mehdi Hosseinzadeh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.17333 (`arXiv:2501.17333v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization (all declarations inside `namespace Papers.arxiv_2501_17333`) of the mathematical framework, Neural Optimization Machine (NOM) formulation, closed-loop stability analysis, and Section 5 nonlinear benchmark system from *A Guaranteed-Stable Neural Network Approach for Optimal Control of Nonlinear Systems* (`arXiv:2501.17333`).

All proofs are verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [`Papers/arxiv_2501_17333.lean`](Papers/arxiv_2501_17333/): Umbrella module re-exporting all formalization leaves.
- [`Papers/arxiv_2501_17333/Defs.lean`](Papers/arxiv_2501_17333/Defs.lean):
  - Matrix-weighted seminorms `absWeightedNorm` ($\|x\|_Q = \sqrt{|x^\top Q x|}$), positive-semidefinite triangle inequality (`absWeightedNorm_add_vec_le_of_posSemidef`), Footnote 2 matrix-sum bounds (`absWeightedNorm_add_le`, `sub_absWeightedNorm_le_add`), and eigenvalue sandwich bounds (`absWeightedNorm_sandwich`).
  - Discrete-time control-affine nonlinear system (`closedLoopStep`, `closedLoopTraj` built on `Dynamics.stateRollout`), Fréchet Jacobian linearization (`linearizedA`), pointwise stabilizability (`IsStabilizableOn` via `Matrix.IsStabilizable`), input-gain Lipschitz continuity (`IsInputGainLipschitzOn`), and steady-state admissibility (`IsSteadyStatePair`, `IsAdmissibleRef`).
  - One-step-ahead predictive optimal control problem (`lyapunovV`, `oneStepState`, `oneStepCost`, `IsOneStepFeasible`, `IsOneStepOptimal`, `IsOneStepOptimalOn`) and discrete-time affine contraction recurrences (`affine_seq_bound`, `affine_seq_sublevel_invariant`, `affine_seq_eventually_le`).
- [`Papers/arxiv_2501_17333/NomOptimization.lean`](Papers/arxiv_2501_17333/NomOptimization.lean):
  - Upper-triangular symmetric matrix parameterization (`symmTriSize`, `symmTriIdx`, `symmMatrixOfVec`, `vecOfSymmMatrix`, `symmMatrixEquiv`).
  - NOM Hadamard-product affine input layers (`nomControlInput`, `nomLyapunovInput`), identity recovery, symmetry preservation, and $\ell_2$ operator-norm perturbation bounds under random weight/bias initialization (`l2OpNorm_nomLyapunovInput_sub_le`).
  - ReLU constraint neurons (`nomConstraintDeltaV` for $G_1$, `symmPartMinEigenvalue`, `nomConstraintPosDef` for $G_2$), total NOM loss (`nomLoss`), finite multi-start selection (`nomMultiStartMinLoss`, `exists_nomMultiStart_attains_min`), and Section 4 grid training dataset (`nomTrainingDataset`).
- [`Papers/arxiv_2501_17333/NNControlStability.lean`](Papers/arxiv_2501_17333/NNControlStability.lean):
  - Step-by-step NN approximation error and optimal-step bounds (`nnDeltaV_eq`, `nnDeltaV_le_split`, `nnDeltaV_le_perturbation`, `nnInputError_weightedNorm_le`, `optimalStep_pred_norm_le`, `optimalStep_error_norm_le`, `optimalStep_lyapunov_descent_sameP`, `optimalStep_lyapunov_descent_drift`).
  - Positive-definite Weyl perturbation bounds (`posDef_add_perturbation_bounds`) and affine Lyapunov descent (`nnAlpha`, `nnBeta`, `nnSigma`, `nnDeltaV_affine_bound`).
  - Repaired main stability and tracking theorems: `nnControl_repaired_stability` (amended Theorem 4.2), `nnControl_constMetric_positiveInvariantSet`, `theorem_2_1_repaired` and `theorem_2_1_repaired_unit` (amended Theorem 2.1), and `theorem_2_2_repaired` (amended Theorem 2.2).
- [`Papers/arxiv_2501_17333/SimulationWitness.lean`](Papers/arxiv_2501_17333/SimulationWitness.lean):
  - Section 5 nonlinear benchmark system (`simOperatingBox`, `simEulerDrift`, `simEulerGain`, `simLinearizedA`), steady-state admissibility (`simEuler_isSteadyStatePair`), exact Jacobian (`simEuler_linearizedA`), global pointwise stabilizability (`simEuler_isStabilizableOn`), and input-gain Lipschitz bound (`simEuler_isInputGainLipschitzOn`).
  - Concrete two-dimensional nonlinear joint non-vacuity witness (`witness_nnControl_repaired_stability`) simultaneously satisfying every hypothesis of `nnControl_repaired_stability` with nonzero nonlinearity, input-gain Lipschitz constant, NN control/Lyapunov approximation errors, and time-varying optimal Lyapunov matrices.
- [`Papers/arxiv_2501_17333/Errata.lean`](Papers/arxiv_2501_17333/Errata.lean):
  - Compiling counterexamples on `EuclideanSpace ℝ (Fin 2)` and `Matrix (Fin 2) (Fin 2) ℝ` demonstrating six mathematical discrepancies in the source preprint under its standing assumptions; see [Formalization Notes](#formalization-notes).

## Scope & Notes

- All mathematical definitions, NOM constructions, intermediate perturbation inequalities, and closed-loop stability theorems (Theorems 2.1, 2.2, and 4.2 in mathematically amended form) are formalized and proved under standard Lean axioms.
- Empirical solver runtime/control-effort tables (Section 5, Table I) and Parrot Bebop 2 quadrotor hardware experiments (Section 6) are empirical evaluations rather than mathematical theorems; the Section 5 nonlinear system model itself is formalized in `SimulationWitness.lean`.
