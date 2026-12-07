# Predictive Control Barrier Functions for Discrete-Time Linear Systems with Unmodeled Delays

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2510.01059v1` (*Predictive Control Barrier Functions for Discrete-Time Linear Systems with Unmodeled Delays*, by Juan Augusto Paredes Salazar, James Usevitch, and Ankit Goel), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All citations below refer to `main.tex` (`arXiv:2510.01059v1`).

### 1. Reversed Input Index in Multi-Step LTI Prediction (Section IV, eq. (13), line 708)

- **Source statement**: Line 708 writes $x_{k + \ell_{\mathrm{h}}} = A^{\ell_{\mathrm{h}}} x_k + \sum_{i = 0}^{\ell_{\mathrm{h}} - 1} A^i B u_{k + i}$.
- **Discrepancy & counterexample**: The discrete convolution index is reversed; $u_{k + i}$ should be $u_{k + \ell_{\mathrm{h}} - 1 - i}$ (the constant-input specialization eq. (14) at line 714 is unaffected). For the scalar LTI system $A = [2]$, $B = [1]$, $x_0 = 0$, $u_0 = 1$, $u_1 = 0$, and $\ell_{\mathrm{h}} = 2$, the actual state is $x_2 = A B u_0 + B u_1 = 2$, whereas the unedited sum evaluates to $1 \ne 2$ (`Papers.arxiv_2510_01059.linear_ss_dt_horizon_index_counterexample`).
- **Repair formalized**: `Papers.arxiv_2510_01059.controlTrajectory_add_horizon` proves the exact multi-step identity $x_{k + \ell_{\mathrm{h}}} = A^{\ell_{\mathrm{h}}} x_k + \sum_{i = 0}^{\ell_{\mathrm{h}} - 1} A^i B u_{k + \ell_{\mathrm{h}} - 1 - i}$, from which `Papers.arxiv_2510_01059.controlTrajectory_const_horizon` derives the constant-input prediction equation (14).

### 2. Subsampled LTI Relative Degree Ceiling Ratio and Non-Cancellation Condition (Section IV, Proposition IV.1, eq. (16), line 767)

- **Source statement**: Line 767 states that if the relative degree of $h(x_k)$ with respect to $u_k$ is $\rho$, then the relative degree of $h(\chi_j)$ with respect to $v_j$ is $\lceil \ell_{\mathrm{h}} / \rho \rceil$.
- **Discrepancies & counterexamples**:
  1. *Inverted ratio*: The ratio in the statement is inverted relative to the proof at line 785, which derives $r = \min\{m \in \mathbb{N} : m \ge \rho / \ell_{\mathrm{h}}\} = \lceil \rho / \ell_{\mathrm{h}} \rceil$ (and uses $r = 1$ when $\rho = \ell_{\mathrm{h}}$ at line 792). For the discrete-time double integrator $A = \begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix}$, $B = \begin{bmatrix} 0 \\ 1 \end{bmatrix}$, $C = [1 \; 0]$ ($\rho = 2$) with horizon $\ell_{\mathrm{h}} = 4$, the unedited statement gives $\lceil \ell_{\mathrm{h}} / \rho \rceil = \lceil 4 / 2 \rceil = 2$, whereas both the proof's subsampled Markov parameter ($C A^3 B = 3 \ne 0$) and the constant-input horizon system (16) $(A_4, B_4, C)$ ($C B_4 = 6 \ne 0$) have exact relative degree $\lceil \rho / \ell_{\mathrm{h}} \rceil = 1$ (`Papers.arxiv_2510_01059.subsampled_relative_degree_ceil_counterexample`).
  2. *Possible cancellation when $\ell_{\mathrm{h}} \nmid \rho$*: For the constant-input horizon system (16) $\chi_{j+1} = A_{\ell_{\mathrm{h}}} \chi_j + B_{\ell_{\mathrm{h}}} v_j$, the $q$-th Markov parameter is $C A_{\ell_{\mathrm{h}}}^q B_{\ell_{\mathrm{h}}} = \sum_{i = 0}^{\ell_{\mathrm{h}} - 1} C A^{q \ell_{\mathrm{h}} + i} B$. When $\ell_{\mathrm{h}} \mid \rho$ (including $\ell_{\mathrm{h}} = \rho$), every summand at $q = \rho / \ell_{\mathrm{h}} - 1$ except $C A^{\rho - 1} B \ne 0$ vanishes, so exact relative degree $\rho / \ell_{\mathrm{h}}$ holds unconditionally. When $\ell_{\mathrm{h}} \nmid \rho$, however, nonzero Markov parameters in the sum can cancel: for $A = \begin{bmatrix} 0 & 1 \\ 1 & -1 \end{bmatrix}$, $B = \begin{bmatrix} 1 \\ -1 \end{bmatrix}$, $C = [1 \; 0]$ ($\rho = 1$) and $\ell_{\mathrm{h}} = 2$, we have $\lceil \rho / \ell_{\mathrm{h}} \rceil = 1$, yet $C B_2 = C B + C A B = 1 + (-1) = 0$ while $C A_2 B_2 = -1 \ne 0$, giving exact relative degree $2 > \lceil \rho / \ell_{\mathrm{h}} \rceil$ (`Papers.arxiv_2510_01059.pred_relative_degree_cancellation_counterexample`).
- **Repair formalized**: `Papers.arxiv_2510_01059.pred_markov_eq_sum`, `Papers.arxiv_2510_01059.pred_markov_eq_zero_of_lt_ceil`, `Papers.arxiv_2510_01059.hasLtiRelativeDegree_pred_ceil` (exact relative degree $r = \lceil \rho / \ell_{\mathrm{h}} \rceil$ under $C A_{\ell_{\mathrm{h}}}^{r - 1} B_{\ell_{\mathrm{h}}} \ne 0$), `Papers.arxiv_2510_01059.hasLtiRelativeDegree_pred_of_dvd` (unconditional when $\ell_{\mathrm{h}} \mid \rho$), `Papers.arxiv_2510_01059.hasLtiRelativeDegree_pred_one_of_eq` ($\rho = \ell_{\mathrm{h}}$), and the proof-level subsampled results `Papers.arxiv_2510_01059.subsampled_markov_eq_zero_of_lt_ceil` and `Papers.arxiv_2510_01059.subsampled_relative_degree_ceil`.

### 3. Convexity of Half-Space Polytopes (Section III-B, line 618)

- **Source statement**: Line 618 states: *"Note that all polytopic constraints of the form $Ax \leq b$ are not necessarily convex."*
- **Discrepancy & disproof**: Every set of the form $\mathcal{P} = \{x \in \mathbb{R}^n : A x \le b\}$ is a finite intersection of closed half-spaces (a `TauCeti.IsConvexPolyhedron`) and is therefore closed and convex for all $A \in \mathbb{R}^{p \times n}$ and $b \in \mathbb{R}^p$. Formalized as the explicit disproof `Papers.arxiv_2510_01059.not_exists_nonconvex_polytopicSet`, together with `Papers.arxiv_2510_01059.isConvexPolyhedron_polytopicSet`, `Papers.arxiv_2510_01059.convex_polytopicSet`, `Papers.arxiv_2510_01059.isClosed_polytopicSet`, and `Papers.arxiv_2510_01059.convex_boxPolytopeSet`.

### 4. Box Constraint Upper-Bound Vector Typo (Section III-B, line 615)

- **Source statement**: For the position and velocity constraints $p_{\min} \le p \le p_{\max}$ and $v_{\min} \le v \le v_{\max}$, the matrix-inequality display at line 615 writes the upper-bound vector as $[x_{\max}, -x_{\min}, v_{\max}, -v_{\min}]^\top$ instead of $[p_{\max}, -p_{\min}, v_{\max}, -v_{\min}]^\top$.
- **Formalization**: `Papers.arxiv_2510_01059.boxPolytopeUpperRHS` uses the consistent position-velocity bounds `![p_max, -p_min, v_max, -v_min]` (`Papers.arxiv_2510_01059.mem_polytopicSet_boxPolytope_iff`).

## Source & Attribution

- **Title**: *Predictive Control Barrier Functions for Discrete-Time Linear Systems with Unmodeled Delays*
- **Author(s)**: Juan Augusto Paredes Salazar, James Usevitch, Ankit Goel
- **Copyright**: Copyright © 2025 Juan Augusto Paredes Salazar, James Usevitch, Ankit Goel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.01059 (`arXiv:2510.01059v1`); arXiv eess.SY (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Coverage

Every mathematical definition, proposition, theorem, algorithm, and control-design formulation in `main.tex` (`arXiv:2510.01059v1`) is formalized and proved in `namespace Papers.arxiv_2510_01059` under standard Lean axioms:

- **Section II (Problem Formulation)**: Sampled-data state/output signals, reference tracking error series identity, zero-order hold (ZOH) signal reconstruction on $[k T_s, (k + 1) T_s)$, and closed-loop forward invariance under a safety filter `f_cbf`.
- **Section III (High-Order DT-CBF, Theorem III.1, Proposition III.2)**: General nonlinear discrete-time relative degree (`HasRelativeDegree`), high-order discrete-time control barrier function auxiliary hierarchy $\psi_{j,i}$, sublinear `ODE.IsClassK` forward invariance (including level-dependent class-$\mathcal{K}$ functions from Remark 1 and an intended-domain double-integrator non-vacuity witness), relative-degree-one specialization and geometric decay bound $h(x_k) \ge \gamma^k h(x_0)$ for $\gamma \in (0, 1)$, and convex polytopic constraints $\{x : Ax \le b\}$ bridged to `TauCeti.polyhedron` and `TauCeti.IsConvexPolyhedron` (with an explicit disproof of the line 618 non-convexity remark; see `## Formalization Notes`).
- **Section IV (Predictive Control Barrier Function, Proposition IV.1)**: Constant-input $\ell_{\mathrm{h}}$-step iteration $f^{\ell_{\mathrm{h}}}$, multi-step LTI prediction matrices $(A_{\ell_{\mathrm{h}}}, B_{\ell_{\mathrm{h}}})$ (with counterexample to the reversed convolution index in eq. (13); see `## Formalization Notes`), exact equivalence between nonlinear and LTI relative degree, amended Proposition IV.1 for both the proof's subsampled Markov parameter and the constant-input horizon system $(A_{\ell_{\mathrm{h}}}, B_{\ell_{\mathrm{h}}}, C)$ (including unconditional relative degree $\rho / \ell_{\mathrm{h}}$ when $\ell_{\mathrm{h}} \mid \rho$, counterexample to $\lceil \ell_{\mathrm{h}} / \rho \rceil$, and sharpness counterexample showing cancellation can occur when $\ell_{\mathrm{h}} \nmid \rho$; see `## Formalization Notes`), polytopic PCBF safety filter equivalence $\mathcal{A}_{\mathrm{s}} v_k \ge \mathcal{B}_{\mathrm{s}}(\chi_k)$, closed-loop invariance and strict positivity preservation (with non-vacuity witness), and exact 1D Euclidean projection solver.
- **Section V (Numerical Simulations, Algorithm 1 (`LQR_int`), Sections V-A & V-B)**:
  - Algorithm 1 (`LQR_int`) with discrete error derivative, augmented integral error, anti-windup feedback, steady-state fixed-point invariance, and anti-windup contraction bound.
  - Discretized double integrator with unknown input delay $m$: closed-form matrix powers $A^l$ and horizon input matrix $B_{\ell_{\mathrm{h}}}$ (wired to `predInputMatrix`), lifted delay-state trajectory realization proving exact LTI relative degree $\rho = m + 1$ and horizon-3 relative-degree-1 reduction, nominal `LQR_int` instantiation, 1D PCBF QP solver wired to `pcbfFilterMatrix`/`pcbfFilterRHS`/`scalarLinearProjector` with closed-loop safety, and feasible/infeasible command regimes.
  - Planar bicopter lateral flight: continuous-time 6-state dynamics and hover equilibrium, rotor thrust/torque allocation and inversion, decoupled translational and attitude discrete subsystems (including exact sampled attitude dynamics), nonlinear thrust/tilt transformation `f_map` and exact trigonometric decoupling, separable 2D constrained least-squares QP solver wired to `pcbfFilterMatrix`/`pcbfFilterRHS`/`scalarLinearProjector` with $L_2$-norm optimality and closed-loop safety, and feasible/infeasible flight regimes.

Empirical numerical simulation trajectories produced by external ODE/QP solvers (`ode45` and `lsqlin` time-series plots in Figures 2, 3, 5, and 6) and external video links are outside the scope of closed-form formalization, whereas all governing equations, closed-form QP minimizers, safe-set invariance guarantees, and parameter-regime feasibility/infeasibility properties are proved.

## Module Map

- `Papers/arxiv-2510.01059.lean` — Root module re-exporting all formalization modules.
- `Papers/arxiv-2510.01059/HighOrderCBF.lean` — Sections II and III (sampled-data architecture, ZOH, general `HasRelativeDegree`, DT-HOCBF Theorem III.1, RD=1 Proposition III.2, `TauCeti.IsConvexPolyhedron` polytopic constraints).
- `Papers/arxiv-2510.01059/PredictiveCBF.lean` — Section IV (iterated dynamics, LTI horizon prediction and eq. (13) counterexample, nonlinear/LTI relative-degree equivalence, amended Proposition IV.1 with counterexamples, polytopic PCBF safety filter, 1D QP projection solver).
- `Papers/arxiv-2510.01059/LqrIntegrator.lean` — Section V Algorithm 1 (`LQR_int` controller, block-gain splitting, anti-windup contraction, closed-loop rollout).
- `Papers/arxiv-2510.01059/DoubleIntegrator.lean` — Section V-A (delayed double integrator, lifted trajectory realization and relative degree $\rho = m + 1$, 1D PCBF QP solver and closed-loop safety, feasible/infeasible regimes).
- `Papers/arxiv-2510.01059/Bicopter.lean` — Section V-B (planar bicopter dynamics, hover equilibrium, sampled translational/attitude steps, `f_map` trigonometric decoupling, separable 2D PCBF QP solver and closed-loop safety, feasible/infeasible regimes).
