# Integration Error Regularization in Direct Optimal Control using Embedded Runge Kutta Methods

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2503.12621v1` (*Integration Error Regularization in Direct
Optimal Control using Embedded Runge Kutta Methods* by Jakob Harzer, Jochem De Schutter, and Moritz
Diehl).

## Formalization Notes

The notes below record formula and side-condition discrepancies identified while formalizing
**Jakob Harzer, Jochem De Schutter, and Moritz Diehl**, *"Integration Error Regularization in Direct
Optimal Control using Embedded Runge Kutta Methods"* (`arXiv:2503.12621v1`, submitted 2025-03-16,
`main.tex`). Each entry cites the exact compiled-source location in `arXiv:2503.12621v1`, explains
the mathematical discrepancy, references a machine-checked Lean counterexample satisfying all
standing assumptions of the paper, and summarizes the amended statement proved in Lean.

---

### 1. Omitted Step-Size Factor $h$ in the Embedded Error Stage-Sum Formula (`Eq. (7b)`)

- **Source location (`arXiv:2503.12621v1`)**:
  - Section 2.3 (*Error Estimate via Embedded Runge Kutta Methods*), Eq. (7b)
    (`sections/1_background.tex`, lines 72–77), compared against Eq. (2b) (`1_background.tex`, line 23) and
    Eq. (6) (`1_background.tex`, line 69).
- **Note**:
  In Section 2.1, Eq. (2b) and Section 2.3, Eq. (6), the primary and embedded Runge–Kutta updates
  over a shooting interval of step size $h = t_{\mathrm{f}} / N$ with stage derivatives
  $k_i = f(z_{k,i}, u_k)$ are defined by
  \[
    x_{k+1} = x_k + h \sum_{i=1}^{d} b_i k_i,
    \qquad
    \hat{x}_{k+1} = x_k + h \sum_{i=1}^{d} \hat{b}_i k_i.
  \]
  Subtracting these two equations in Eq. (7a) yields
  \[
    \hat{e}_k(x_k, u_k, z_k) = \hat{x}_{k+1} - x_{k+1} = h \sum_{i=1}^{d} (\hat{b}_i - b_i) k_i.
  \]
  However, the second equality in Eq. (7b) omits the step-size factor $h$ and writes
  \[
    \hat{e}_k(x_k, u_k, z_k) = \sum_{i=1}^{d} (\hat{b}_i - b_i) k_i.
  \]
  Whenever $h \ne 1$ and $\sum_{i=1}^{d} (\hat{b}_i - b_i) k_i \ne 0$, the unscaled expression in
  Eq. (7b) differs from $\hat{x}_{k+1} - x_{k+1}$ by a factor of $h$ (in particular, it does not
  vanish as $h \to 0$).
- **Lean counterexample**:
  `Papers.arxiv_2503_12621.errata_eq7b_missing_step_size_h` in
  `Papers/arxiv_2503_12621/Formulation.lean` constructs an explicit counterexample satisfying all
  standing assumptions of Section 2 on the 2-stage Heun–Euler 2(1) pair (`heunEulerTableau`,
  $b = (1/2, 1/2)^\top$, $\hat{b} = (1, 0)^\top$) with step size $h = 1/2$, initial state
  $x_0 = (1) \in \mathbb{R}^1$, constant control $u_0 = (1) \in \mathbb{R}^1$, linear dynamics
  $f(x, u) = -u_0 x$, and exact explicit stages $z_{0,0} = (1)$, $z_{0,1} = (1/2)$ solving the
  stage equations (`IsStageSolution`), proving that
  \[
    \hat{x}_1 - x_1 = \left(-\frac{1}{8}\right)
    \ne \left(-\frac{1}{4}\right)
    = \sum_{i=1}^{2} (\hat{b}_i - b_i) f(z_{0,i}, u_0).
  \]
- **Formalized statement**:
  `EmbeddedButcherTableau.errorEstimate`
  (`PaperLib/NumericalAnalysis/TimeIntegration/EmbeddedRungeKutta.lean`) and
  `Papers.arxiv_2503_12621.intervalErrorEstimate` define $\hat{e}_k = \hat{x}_{k+1} - x_{k+1}$,
  and `Papers.arxiv_2503_12621.intervalErrorEstimate_eq_h_smul_sum` (together with
  `EmbeddedButcherTableau.errorEstimate_eq_smul_sum`) proves the step-size-scaled identity
  \[
    \hat{e}_k(x_k, u_k, z_k) = h \sum_{i=1}^{d} (\hat{b}_i - b_i) f(z_{k,i}, u_k),
  \]
  along with `Papers.arxiv_2503_12621.intervalErrorEstimate_zero_step` establishing vanishing at
  $h = 0$.

---

### 2. Unstated Lower Bounds on $|\gamma_0|$ and $q$ for Eliminating Spurious Local Minima in the Minimal Example

- **Source location (`arXiv:2503.12621v1`)**:
  - Section 2.3 (`sections/1_background.tex`, line 136) and Section 3
    (`sections/2_minimalExample.tex`, line 63).
- **Note**:
  In Section 2.3, the zero-node embedded extension introduces a free nonzero weight $\gamma_0 \ne 0$
  without bounding $|\gamma_0|$ away from zero, and in Section 3 the minimal example is regularized
  with $p = 2$, $\omega = 1$, $e_{\max} = 0.2$, and different values of $q$ with the claim that
  convergence to the true optimum $u^* = 0$ is obtained independent of initialization. Because the
  embedded error estimate $\hat{e}(u) = -\gamma_0 u^5 / (1680 D(u))$ scales linearly in
  $\gamma_0$, the regularization penalty cannot overcome the negative slope of the unregularized
  GL8 objective on $[6, 30]$ when $|\gamma_0|$ is too small or when $q > 0$ is too small.
- **Lean counterexamples**:
  - `Papers.arxiv_2503_12621.minimalExampleRegCost_spurious_local_min_of_small_gamma` in
    `Papers/arxiv_2503_12621/MinimalExample.lean` proves that for $\gamma_0 = 1 / 1000$ and
    $q = 2$, the upper bound $u = 30$ remains a local minimizer of the regularized objective on
    $[0, 30]$ with cost strictly below the initialization $u = 10$.
  - `Papers.arxiv_2503_12621.minimalExampleRegCost_spurious_local_min_of_small_q` in
    `Papers/arxiv_2503_12621/MinimalExample.lean` proves that even at $\gamma_0 = 1$, for
    $q = 1 / 100$, $u = 30$ remains a local minimizer on $[0, 30]$ with cost strictly below
    $u = 10$.
- **Formalized statement**:
  `Papers.arxiv_2503_12621.minimalExampleRegCost_strictMonoOn` and
  `Papers.arxiv_2503_12621.minimalExampleRegCost_no_spurious_local_min` prove strict
  monotonicity on $[0, 30]$ and elimination of all nonzero local minimizers under the explicit
  sufficient bounds $1 \le |\gamma_0|$ and $1 / 2 \le q$ (covering $q = 1$, the benchmark
  $q = 2$, and all larger $q$).

## Source & Attribution

- **Title**: *Integration Error Regularization in Direct Optimal Control using Embedded Runge Kutta Methods*
- **Author(s)**: Jakob Harzer, Jochem De Schutter, Moritz Diehl
- **Copyright**: Copyright © 2025 Jakob Harzer, Jochem De Schutter, Moritz Diehl (retained under the
  source license).
- **Source**: https://arxiv.org/abs/2503.12621 (`arXiv:2503.12621v1`, submitted 2025-03-16;
  `arXiv math.OC (2025)`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is provided as-is without warranties of any kind,
  as set forth in Section 5 of CC BY 4.0 (see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2503_12621/*.lean`) and
  companion documentation (`README.md`) are an AI-generated mathematical formalization adapted from
  the source preprint `arXiv:2503.12621v1`.
- **Non-Endorsement**: Nothing in this formalization constitutes or implies endorsement by or
  affiliation with the original authors or copyright holders.

## Mathematical Scope

All formal mathematical definitions, discretization residuals, embedded Runge–Kutta error
estimators, generalized norm regularization trade-offs, asymptotic hard-constraint limits, and
analytical properties of the minimal example and hang glider problem from the compiled manuscript
(`main.tex`, Sections 1–5) are proved **in Lean with standard
axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external
megatheorem axioms, and zero unproven conjecture hypotheses:

- **Continuous-time OCP, direct multiple shooting & embedded error estimation (Sections 1–2)**:
  Continuous-time Bolza optimal control problems (`ContinuousOCP`), equidistant shooting meshes
  (`shootingStepSize`, `shootingTime`, `piecewiseConstControl`), implicit Runge–Kutta shooting
  residuals (`irkStageResidual`, `irkStepResidual`, `irkResidual_eq_zero_iff`), direct multiple
  shooting nonlinear programs (`DirectShootingNLP`, enforcing path constraints at both shooting
  nodes `(x_k, u_k)` and Runge–Kutta stages `(z_{k,i}, u_k)`), embedded error estimators
  (`intervalErrorEstimate`, `EmbeddedButcherTableau.errorEstimate`), the classical Heun–Euler 2(1)
  pair (`heunEulerTableau`), and zero-node $c_0 = 0$ embedded extensions of implicit schemes
  (`ButcherTableau.extendWithZeroNode`) with Vandermonde weight uniqueness and stiffly accurate
  First-Same-As-Last (FSAL) stage reuse (`zeroNodeExtension_shooting_fsal_reuse`).
- **Generalized $\ell_p^q$ error regularization & asymptotic box constraints (Section 3)**:
  Stacked error vectors (`stackedErrorVector`), single-tuning parameter bounds $E_{\mathrm{max}}(e_{\mathrm{max}})
  = e_{\mathrm{max}}[\omega, \dots, \omega]^\top$ (`singleTuningErrorBound`), weighted $\ell_p^q$
  penalty functions (`errorRegularizationCost`, `Optimization.weightedLpPenalty`), exact
  $e_{\mathrm{max}}^{-q}$ scaling and strict antitonicity (`errorRegularizationCost_singleTuning_scale`,
  `errorRegularizationCost_singleTuning_strictAnti`), optimality-vs-accuracy trade-offs
  (`regularizedNLP_optimality_tradeoff`, `regularizedNLP_exact_zero_error_preserved`), asymptotic
  convergence as $(p, q) \to (\infty, \infty)$ to the componentwise box constraints
  $-E_{\mathrm{max}} \le \hat{E}(w) \le E_{\mathrm{max}}$
  (`tendsto_errorRegularizationCost_strict_box`, `tendsto_errorRegularizationCost_outside_box`,
  `bddAbove_errorRegularizationCost_diag_iff_box`), and the error-alignment limitation counterexample
  (`exists_zero_errorEstimate_nonzero_primary_defect`).
- **Minimal stiffness example (Sections 1 & 3)**:
  Unique global optimality of $u^* = 0$ for the continuous problem $\min_{u \in [0, 30]} (1 - x(1))$
  with $\dot{x} = -u x$, $x(0) = 1$; exact derivation of the single-step 4-stage Gauss–Legendre
  (GL8) diagonal Padé $(4, 4)$ endpoint ($851 / 3206$ at $u = 30$) and objective ($2355 / 3206$ at
  $u = 30$); rigorous proof that $u = 30$ is a spurious strict local minimizer on $[0, 30]$ whose
  basin contains $[5, 30)$ (including the initialization $u_{0,b} = 10$); exact $O(u^5)$ embedded
  error estimate via the zero-node GL8 extension; proof that weighted $\ell_2^q$ regularization
  ($p = 2, \omega = 1, e_{\mathrm{max}} = 1/5, 1/2 \le q$, $1 \le |\gamma_0|$) is strictly
  increasing on $[0, 30]$ and eliminates all nonzero local minimizers; and counterexamples showing
  the spurious minimum at $u = 30$ persists when $|\gamma_0|$ or $q$ is too small.
- **Hang Glider optimal control problem (Sections 4–5)**:
  Four-dimensional state space $(p_x, p_y, v_x, v_y)^\top$, initial condition $\bar{x}_0$, terminal
  normalization $\tilde{\Omega}$ and terminal cost $E(x(t_f))$, continuous free-end-time OCP and
  exact equivalence with the unit-horizon time-scaled dynamics $\tilde{f}(x, u, t_f) = t_f f(x, u)$
  on $\tau \in [0, 1]$ (both continuously and for arbitrary $d$-stage Runge–Kutta shooting and
  embedded error estimation), explicit construction and verification of the 3-stage order-5 stiffly
  accurate Radau IIA tableau (`radau2A3Tableau`, $B(5)$, $C(3)$, order 3, unique order-3 zero-node
  embedded extension, FSAL reuse, and order-4 barrier), $N = 30$ weighted $\ell_2^2$ penalty
  trade-offs across tuning thresholds $e_{\mathrm{max}}$, posterior simulation error metric
  $E_{\mathrm{sim}}$ (`gliderSimError`: nonnegativity, definiteness, symmetry, triangle
  inequality), and a 30-step 4-dimensional dynamical witness for both Radau IIA and Heun–Euler
  multiple shooting.

  *Scope note*: In Section 4 of `arXiv:2503.12621v1`, the stiff point-mass aerodynamic state
  dynamics $f : \mathbb{R}^4 \times \mathbb{R} \to \mathbb{R}^4$ cited from Betts (2010) are not
  reprinted in the manuscript; accordingly, $f$ is kept as an explicit vector-field parameter in the
  general hang glider theorems and instantiated on an explicit coupled 4-dimensional dynamical witness
  in `exists_glider_nondegenerate_witness`. Numerical IPOPT/CasADi solver trajectories and iteration
  timings reported in the paper's figures are empirical computational benchmarks rather than formal
  theorems.

## Section-to-Module Mapping

| Paper Section (`arXiv:2503.12621v1`) | Lean Module | Key Formalized Contents |
|:--- |:--- |:--- |
| General embedded Runge–Kutta prerequisite | `PaperLib.NumericalAnalysis.TimeIntegration.EmbeddedRungeKutta` | `EmbeddedButcherTableau`, `errorEstimate`, `heunEulerTableau`, `ButcherTableau.extendWithZeroNode`, FSAL stage reuse, Vandermonde order-$s$ embedded weights, 4-stage Gauss–Legendre linear uniqueness and Padé $(4, 4)$ error estimate |
| General weighted $\ell_p^q$ penalty prerequisite | `PaperLib.Optimization.NonlinearProgramming.NormRegularization` | `Optimization.weightedLpPenalty`, basic algebraic properties, optimality-vs-penalty trade-off, $(p, q) \to (\infty, \infty)$ asymptotic box-constraint theorems |
| Sections 1–3 (General OCP, Eqs. (1)–(11), Section 3.1) | `Papers.arxiv_2503_12621.Formulation` | `ContinuousOCP`, `DirectShootingNLP`, `irkStageResidual`, `irkStepResidual`, `intervalErrorEstimate`, `errata_eq7b_missing_step_size_h`, `zeroNodeExtension_shooting_fsal_reuse`, `stackedErrorVector`, `singleTuningErrorBound`, `errorRegularizationCost`, `regularizedNLP_optimality_tradeoff`, asymptotic box limits, `exists_zero_errorEstimate_nonzero_primary_defect`, `exists_nondegenerate_regularized_shooting_witness` |
| Sections 1 & 3 Minimal Example (Figs. 1–3) | `Papers.arxiv_2503_12621.MinimalExample` | `minimalExampleExactTraj`, `minimalExampleContinuousCost_unique_min`, `minimalExample_gl8_stageOut_eq`, `minimalExampleGL8Cost_spurious_local_min`, `minimalExampleGL8Cost_isLocalMinOn_thirty`, `minimalExample_extended_gl8_errorEstimate_eq`, `minimalExampleRegCost_strictMonoOn`, `minimalExampleRegCost_no_spurious_local_min`, `minimalExampleRegCost_spurious_local_min_of_small_gamma`, `minimalExampleRegCost_spurious_local_min_of_small_q` |
| Sections 4–5 Hang Glider Example (Figs. 4–7) | `Papers.arxiv_2503_12621.HangGlider` | `GliderState`, `gliderInitialState`, `gliderTerminalCost`, `gliderObjective`, `GliderContinuousFeasible`, `gliderContinuousFeasible_iff_scaled_unit_horizon`, `gliderMultipleShootingFeasible_iff_scaled_unit_horizon`, `radau2A3Tableau`, `gliderRegPenalty`, `glider_regularization_tradeoff`, `gliderSimError`, `exists_glider_nondegenerate_witness` |
