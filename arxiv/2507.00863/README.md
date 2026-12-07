# REAP-T: A MATLAB Toolbox for Implementing Robust-to-Early Termination Model Predictive Control

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record minor formula discrepancies and exact mathematical hypotheses identified during formalization of the compiled LaTeX source `mainarXive.tex` (*REAP-T: A MATLAB Toolbox for Implementing Robust-to-Early Termination Model Predictive Control*, by Mohsen Amiri and Mehdi Hosseinzadeh, `arXiv:2507.00863v1`).

---

### 1. Prediction-Based Terminal Input Offset for $\omega \ge 1$

- **Source location**: `mainarXive.tex` (`arXiv:2507.00863v1`), Section 3.6, inline definition following Equation `(10)` (maximal output admissible set, line 374), line 377.
- **Printed Statement**: For $\omega \ge 1$, the closed-loop predicted state and control input are printed as
  $$\tilde{x}(\omega \mid x) = (A + BK)^\omega x + \sum_{j=1}^\omega (A + BK)^{j-1}(B\bar{\mathbf{u}}_r - BK\bar{\mathbf{x}}_r),$$
  $$\hat{u}(\omega \mid x) = K(A + BK)^\omega x + K\sum_{j=1}^\omega (A + BK)^{j-1}(B\bar{\mathbf{u}}_r - BK\bar{\mathbf{x}}_r) + (B\bar{\mathbf{u}}_r - BK\bar{\mathbf{x}}_r).$$
- **Note**:
  1. **Dimension mismatch ($n \neq p$)**: Here $x \in \mathbb{R}^n$, $u \in \mathbb{R}^p$, $B \in \mathbb{R}^{n \times p}$, and $K \in \mathbb{R}^{p \times n}$, so the trailing term $B\bar{\mathbf{u}}_r - BK\bar{\mathbf{x}}_r$ belongs to $\mathbb{R}^n$, whereas $\hat{u}(\omega \mid x)$ and the first two terms belong to $\mathbb{R}^p$.
  2. **Failure of terminal feedback law and input feasibility ($n = p$)**: Under the terminal feedback control law $\kappa(z, r) = \bar{\mathbf{u}}_r + K(z - \bar{\mathbf{x}}_r) = Kz + (\bar{\mathbf{u}}_r - K\bar{\mathbf{x}}_r)$ defined at the start of Section 3.6, evaluating $\kappa(\tilde{x}(\omega \mid x), r)$ gives trailing offset $+(\bar{\mathbf{u}}_r - K\bar{\mathbf{x}}_r)$ rather than $+(B\bar{\mathbf{u}}_r - BK\bar{\mathbf{x}}_r)$.
- **Formalized Counterexample**:
  - `Papers.arxiv_2507_00863.printedPredTermInput` and `Papers.arxiv_2507_00863.printedPredTermInput_steadyState_counterexample` in [PredictionTerminalSet.lean](Papers/arxiv_2507_00863/PredictionTerminalSet.lean) (re-exported by [TerminalSets.lean](Papers/arxiv_2507_00863/TerminalSets.lean)) exhibit a controllable, observable, Schur-stable 1-state, 1-input, 1-output discrete-time LTI system ($A = [0]$, $B = [2]$, $C = [1]$, $D = [0]$, $K = [0]$) with steady-state configuration $(\bar{\mathbf{x}}_r, \bar{\mathbf{u}}_r) = ([2], [1])$ and interior steady input $\bar{\mathbf{u}}_r \in \operatorname{Int}([-3/2, 3/2])$ such that at $(x, \omega) = (\bar{\mathbf{x}}_r, 1)$, the printed formula evaluates to $[2] \neq \bar{\mathbf{u}}_r$ and lies outside the input box $\mathcal{U} = [-3/2, 3/2]$.
- **Amended Formalization**:
  - `Papers.arxiv_2507_00863.predTermInput` in [PredictionTerminalSet.lean](Papers/arxiv_2507_00863/PredictionTerminalSet.lean) uses $+(\bar{\mathbf{u}}_r - K\bar{\mathbf{x}}_r)$ for $\omega \ge 1$, and `predTermInput_eq_terminalControl` proves $\tilde{u}(\omega \mid x) = \bar{\mathbf{u}}_r + K(\tilde{x}(\omega \mid x) - \bar{\mathbf{x}}_r)$ for all $\omega \in \mathbb{N}$.

---

### 2. Lyapunov-Based Terminal Ellipsoid Input-Constraint Numerators ($\Gamma_i$)

- **Source location**: `mainarXive.tex` (`arXiv:2507.00863v1`), Section 3.6, Equation `(12)` defining $\Gamma_i$ for the Lyapunov-based terminal constraint set $\Omega$ (following Equation `(11)`), lines 454–464.
- **Printed Statement**: For $i \in \{1, \dots, 2(n + p)\}$ (with $\mathds{1}_i$ denoting the standard coordinate basis vector of the corresponding state or input block, and uppercase $P$ printed for $p$ in the final index range $2n + P + 1, \dots, 2(n + p)$), the input-constraint thresholds are printed as
  $$\Gamma_i = \frac{(\mathds{1}_i^\top K\bar{\mathbf{u}}_r - \bar{u}_i)^2}{\mathds{1}_i^\top K\Psi^{-1}K^\top\mathds{1}_i}, \quad i = 2n+1, \dots, 2n+p,$$
  $$\Gamma_i = \frac{(-\mathds{1}_i^\top K\bar{\mathbf{u}}_r + \underline{u}_i)^2}{\mathds{1}_i^\top K\Psi^{-1}K^\top\mathds{1}_i}, \quad i = 2n+P+1, \dots, 2(n+p).$$
- **Note**:
  1. **Dimension mismatch ($n \neq p$)**: Since $K \in \mathbb{R}^{p \times n}$ and $\bar{\mathbf{u}}_r \in \mathbb{R}^p$, the matrix-vector product $K\bar{\mathbf{u}}_r$ is undefined whenever $n \neq p$.
  2. **Failure of input-box containment ($n = p$)**: Under the terminal feedback law $u = \bar{\mathbf{u}}_r + K(x - \bar{\mathbf{x}}_r)$, the coordinate residuals with respect to the input box bounds $\underline{u}_j \le u_j \le \bar{u}_j$ ($j \in \{1, \dots, p\}$) are
     $$u_j - \bar{u}_j = (e_j^\top K)(x - \bar{\mathbf{x}}_r) + (e_j^\top \bar{\mathbf{u}}_r - \bar{u}_j), \qquad \underline{u}_j - u_j = (-e_j^\top K)(x - \bar{\mathbf{x}}_r) + (-e_j^\top \bar{\mathbf{u}}_r + \underline{u}_j).$$
     Applying the ellipsoidal Cauchy–Schwarz inequality $(v^\top(x - \bar{\mathbf{x}}_r))^2 \le \|x - \bar{\mathbf{x}}_r\|_\Psi^2 (v^\top \Psi^{-1} v)$ with $v = K^\top e_j$ requires the squared margins $(e_j^\top \bar{\mathbf{u}}_r - \bar{u}_j)^2$ and $(-e_j^\top \bar{\mathbf{u}}_r + \underline{u}_j)^2$ in the numerators (using $\bar{\mathbf{u}}_r$ rather than $K\bar{\mathbf{u}}_r$).
- **Formalized Counterexample**:
  - `Papers.arxiv_2507_00863.printedLyapGammaUpperInput` and `Papers.arxiv_2507_00863.printedLyapGamma_counterexample` in [TerminalSets.lean](Papers/arxiv_2507_00863/TerminalSets.lean) exhibit a controllable, observable, Schur-stable 1-state, 1-input, 1-output discrete-time LTI system ($A = [0]$, $B = [1]$, $C = [1]$, $D = [0]$, $K = [1/2]$) with Lyapunov matrix $\Psi = [1] \succ 0$ solving $(A + BK)^\top \Psi (A + BK) - \Psi = [-3/4] \prec 0$ and interior steady state $(\bar{\mathbf{x}}_r, \bar{\mathbf{u}}_r) = ([1/2], [1/2]) \in \operatorname{Int}([-2, 2] \times [-1, 1])$, together with a state $x = [7/4]$ that satisfies all four quadratic inequalities when $K\bar{\mathbf{u}}_r$ is used in the input numerators, yet yields terminal control input $\kappa(x, r) = [9/8] \notin [-1, 1] = \mathcal{U}$.
- **Amended Formalization**:
  - `Papers.arxiv_2507_00863.lyapGamma` and `Papers.arxiv_2507_00863.lyapTerminalSet` in [TerminalSets.lean](Papers/arxiv_2507_00863/TerminalSets.lean) use $(e_j^\top \bar{\mathbf{u}}_r - \bar{u}_j)^2$ and $(-e_j^\top \bar{\mathbf{u}}_r + \underline{u}_j)^2$ for the upper and lower input branches over extended-real boxes (`extendedStateBox` and `extendedInputBox`) with reference matching `q.2 = r`, and `lyapTerminalSet_mem_extendedStateBox_and_inputBox` and `isPositiveInvariantSet_lyapTerminalSet` prove full state/input constraint satisfaction and positive invariance.

---

### 3. Cost Weight Definiteness and Detectability ($Q_x, Q_u$)

- **Source location**: `mainarXive.tex` (`arXiv:2507.00863v1`), Section 2.1 (Equation `(6)` and surrounding text, line 157), Section 3.4, and Section 3.8.
- **Note**:
  1. **State weight $Q_x \succeq 0$ and detectability of $(A, Q_x)$**: While Section 2.1 writes generically that $Q_x, Q_u, Q_N$ are positive semi-definite, existence and uniqueness of a stabilizing DARE solution (`existsUnique_stabilizingDARE_of_isControllable`) and closed-loop state/output convergence (`tendsto_reapClosedLoopTraj_output`, `reap_endToEnd_dare_lyapunov_convergence`, `reap_endToEnd_prediction_convergence`) hold under `Qx.PosSemidef` together with detectability of $(A, Q_x)$ (`Matrix.IsDetectable sys.A Qx`, which is automatically satisfied whenever $Q_x \succ 0$ via `isDetectable_of_posDef`). Without detectability of $(A, Q_x)$, the controllable scalar system $A = [2], B = [1]$ with $Q_x = [0] \succeq 0$ and $Q_u = [1] \succ 0$ admits the positive semidefinite DARE solution $Q_N = [0]$ with unstable closed-loop matrix $A + BK = [2]$ (`not_isSchurStable_dare_of_not_detectable` in [MPCAndClosedLoop.lean](Papers/arxiv_2507_00863/MPCAndClosedLoop.lean)). When $(A, Q_x)$ is observable, $Q_N \succ 0$ holds (`posDef_stabilizingDARE_of_isObservable`).
  2. **Necessity of $Q_u \succ 0$**: Strict positive definiteness $Q_u \succ 0$ is required for the DARE inverse $(Q_u + B^\top Q_N B)^{-1}$ and for closed-loop output convergence in the presence of feedthrough ($D \neq 0$). When $Q_u = 0$, an admissible early-terminated trajectory can sustain a nonzero feedthrough component with constant output $y(k) = [1/2] \neq 0$ (`not_tendsto_output_of_not_posDef_Qu` in [MPCAndClosedLoop.lean](Papers/arxiv_2507_00863/MPCAndClosedLoop.lean)); for strictly proper systems ($D = 0$), $Q_u \succeq 0$ suffices (`tendsto_reapClosedLoopTraj_output_of_D_eq_zero`).

---

### 4. Extended-Real Box Constraints and Algorithm 1 Termination

- **Source location**: `mainarXive.tex` (`arXiv:2507.00863v1`), Section 3.3 (Equations `(8)`–`(9)`) and Section 3.6 (Equation `(10)` and Algorithm 1).
- **Note**:
  - `predTerminalSet`, `maximalOutputAdmissibleSet`, and `lyapTerminalSet` are formalized over `extendedStateBox` and `extendedInputBox` (`EReal` bounds permitting `⊥` / `-Inf` and `⊤` / `Inf`) with reference matching `q.2 = r`.
  - In Algorithm 1 (`algo1SupVal`), the supremum over an unbounded-above feasible slice is represented as `⊤ : WithTop ℝ`, and finite termination (`exists_isAlgo1TerminatedAt_of_isSchurStable`, `reap_endToEnd_prediction_convergence`) is proved under the condition that every coordinate is either completely unconstrained (`(-∞, +∞)`) or finite two-sided bounded (verified for the F-16 extended-real box in `f16StateMin_f16StateMax_bounds`).

## Source & Attribution

- **Title**: *REAP-T: A MATLAB Toolbox for Implementing Robust-to-Early Termination Model Predictive Control*
- **Author(s)**: Mohsen Amiri, Mehdi Hosseinzadeh
- **Copyright**: Copyright © 2025 Mohsen Amiri, Mehdi Hosseinzadeh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.00863 (`arXiv:2507.00863v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a Lean 4 formalization of the mathematical theory and benchmark configurations presented in *REAP-T: A MATLAB Toolbox for Implementing Robust-to-Early Termination Model Predictive Control* (`arXiv:2507.00863v1`, compiled source `mainarXive.tex`).

All definitions, lemmas, and theorems live inside `namespace Papers.arxiv_2507_00863` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

### Formalized Scope and Omissions

- **Included**: All compiled mathematical models, optimization problems, invariance and convergence theorems, and numerical benchmark specifications in Sections 2, 3, and 4 of `mainarXive.tex` (LTI dynamics and zero-order hold discretization, Kalman controllability and observability criteria, finite and extended-real box constraints, steady-state configurations and admissible references, finite-horizon MPC formulation and region of attraction, virtual discrete-time primal-dual gradient flow, Polyak modified barrier KKT equivalence, DARE terminal cost and feedback gain design, prediction-based terminal set and Algorithm 1 finite termination, Lyapunov-based terminal ellipsoid and conservatism comparison, Logical Execution Time one-step actuation delay augmentation, warm starting, logic-based acceptance/rejection recursive feasibility and closed-loop convergence, and Section 4 benchmark parameters for the Parrot Bebop 2 drone and F-16 lateral dynamics).
- **Omitted**: MATLAB graphical user interface (GUI) layout, interactive callback widgets, file/workspace I/O, plotting utilities, and numerical runtime simulation time-series plots.

## Module & Section Correspondence

| Module | Compiled Source Coverage (`mainarXive.tex`, `arXiv:2507.00863v1`) | Key Declarations (`Papers.arxiv_2507_00863`) |
|:--- |:--- |:--- |
| [SystemAndConstraints.lean](Papers/arxiv_2507_00863/SystemAndConstraints.lean) | Section 2 (Equations `(1)`–`(5)`), Sections 3.2, 3.3, 3.4, 3.5 | `ContinuousLTISystem`, `DiscreteLTISystem`, `zohDiscretize`, `isControllable_iff_kalmanRank`, `isObservable_iff_kalmanRank`, `stateBox`, `inputBox`, `extendedStateBox`, `extendedInputBox`, `IsSteadyState`, `IsAdmissibleReference`, `admissibleReferenceSet`, `exists_distinct_steadyStates_witness` |
| [VirtualREAPFlow.lean](Papers/arxiv_2507_00863/VirtualREAPFlow.lean) | Section 2.2 (Equation `(7)`), Section 3.8 (One-step Delay Implementation) | `reapVirtualStep`, `reapVirtualTraj`, `polyakDualProjection`, `reapVirtualTraj_dual_nonneg`, `polyakModifiedBarrier`, `polyakBarrier_stationary_iff_isKKTPoint`, `reapVirtualTraj_barrier_eq_const_of_kkt`, `letAugmentedA`, `letAugmentedB`, `letAugmentedTraj_inl_eq_delayedControlTrajectory`, `isControllable_letAugmented` |
| [MPCFormulation.lean](Papers/arxiv_2507_00863/MPCFormulation.lean) | Section 2.1 (Equation `(6)`), Section 3.4 (Region of Attraction & MPC Optimality) | `quadWeightNormSq`, `mpcPredState`, `mpcCost`, `IsMPCFeasible`, `regionOfAttraction`, `IsMPCOptimal`, `convex_mpcFeasibleSet`, `convex_regionOfAttraction`, `exists_mpcOptimal_of_mem_regionOfAttraction`, `mpcOptimal_unique_on_horizon` |
| [MPCAndClosedLoop.lean](Papers/arxiv_2507_00863/MPCAndClosedLoop.lean) | Section 3.4, Section 3.6 (DARE & terminal law), Section 3.8 (Warm Starting & AR Mechanism) | `dareOperator`, `IsDARE`, `terminalGain`, `terminalControlLaw`, `existsUnique_stabilizingDARE_of_isControllable`, `posDef_stabilizingDARE_of_isObservable`, `warmStartControl`, `acceptRejectSelect`, `reapClosedLoopTraj`, `tendsto_reapClosedLoopTraj_steadyState`, `tendsto_reapClosedLoopTraj_output`, `exists_reapClosedLoop_witness`, `not_isSchurStable_dare_of_not_detectable`, `not_tendsto_output_of_not_posDef_Qu` |
| [PredictionTerminalSet.lean](Papers/arxiv_2507_00863/PredictionTerminalSet.lean) | Section 3.6 (Equation `(10)`, Algorithm 1, Remarks 3.4–3.5) | `predTermState`, `predTermInput`, `predTerminalSet`, `maximalOutputAdmissibleSet`, `algo1ConstraintFun`, `IsAlgo1TerminatedAt`, `predTerminalSet_eq_maximalOutputAdmissibleSet_of_isAlgo1TerminatedAt`, `isPositiveInvariantSet_predTerminalSet_of_isAlgo1TerminatedAt`, `exists_isAlgo1TerminatedAt_of_isSchurStable` |
| [TerminalSets.lean](Papers/arxiv_2507_00863/TerminalSets.lean) | Section 3.6 (Equations `(11)`–`(12)`, Lyapunov-based terminal set & Comparison) | `exists_lyapMatrix_of_isSchurStable`, `lyapGamma`, `lyapTerminalSet`, `lyapTerminalSet_mem_extendedStateBox_and_inputBox`, `lyapTerminalSet_mem_stateBox_and_inputBox`, `isPositiveInvariantSet_lyapTerminalSet`, `lyapTerminalSet_subset_predTerminalSet`, `exists_lyapTerminalSet_ssubset_predTerminalSet_witness` |
| [TutorialBenchmarks.lean](Papers/arxiv_2507_00863/TutorialBenchmarks.lean) | Section 3.6 (Comparison), Section 3.8, Section 4.1 (Parrot Bebop 2 Drone), Section 4.2 (F-16 Aircraft) | `regionOfAttraction_mono`, `regionOfAttraction_lyap_subset_pred`, `reap_endToEnd_dare_lyapunov_convergence`, `reap_endToEnd_prediction_convergence`, `bebopSamplePeriod`–`bebopInitState_ne_refState`, `f16SamplePeriod`–`f16StateMin_f16StateMax_bounds` |

## Source Notes

Minor formula discrepancies in the compiled Section 3.6 expressions of `arXiv:2507.00863v1`—specifically, an extra matrix factor $B$ in the constant offset of $\hat{u}(\omega \mid x)$ for $\omega \ge 1$ and an extra matrix factor $K$ in the input-bound numerators of $\Gamma_i$—as well as the exact $(Q_x, Q_u)$ detectability/positivity and extended-box termination hypotheses are documented and verified with Lean counterexamples in `## Formalization Notes`.
