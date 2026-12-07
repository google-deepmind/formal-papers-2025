# Revisiting Regret Benchmarks in Online Non-Stochastic Control (`arXiv:2504.16581`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record minor statement and proof discrepancies identified while formalizing Vijeth Hebbar and Cédric Langbort, *"Revisiting Regret Benchmarks in Online Non-Stochastic Control"* (`arXiv:2504.16581`, `root.tex`), together with the repaired formal statements and compiling counterexamples in `Papers/arxiv_2504_16581/SimulationsAndErrata.lean`.

### 1. Condition-Number Bound in Strong Stability

- **Source location**: `root.tex`, lines 288–289.
- **Note**: The displayed statement of Assumption 1 reads: *"There exist constants $\kappa > 0$ and $\gamma \in (0, 1]$, and matrices $H$ and $J$ such that $A = H J H^{-1}$ with $\|J\| \le 1 - \gamma$."* It omits the explicit condition-number bound $\|H\| \|H^{-1}\| \le \kappa$ (compare Cohen et al., ICML 2018), although the proofs in Appendix B (`root.tex`, lines 723 and 809–810) invoke $\|A^k\| \le \|H\| \|H^{-1}\| \|J\|^k \le \kappa (1 - \gamma)^k$ and $\|I - A\| \le 2\kappa$.
- **Counterexamples**: Without $\|H\| \|H^{-1}\| \le \kappa$, any Schur-stable matrix $A = H J H^{-1}$ with $\|J\| \le 1 - \gamma$ would satisfy the literal predicate for arbitrarily small $\kappa > 0$. `Papers.arxiv_2504_16581.erratum_ass1_lemma1_counterexample` (`SimulationsAndErrata.lean`) constructs a $1$-state system with $A = 0$, $B = 1$, $U = \{1\}$, $x_1 = 0$, $D = L = \gamma = 1$, and $\kappa = 1/4$ (witnessed by $H = I_1$ and $J = 0$) violating the bound $\mathcal{R}_u(1) - \mathcal{R}_x(1) \le \frac{2\kappa L D^2}{\gamma}$ of Lemma 1 (`\label{lem:equiv-regret}`, giving $1 > 1/2$), and `Papers.arxiv_2504_16581.erratum_ass1_thm1_counterexample` constructs a $12 \times 12$ nilpotent shift-register system with $\kappa = 1/100$ violating the regret bound of Theorem 1.
- **Amended formalization**: `Matrix.IsStrongStable A κ γ` (`PaperLib/Analysis/Matrix/StrongStability.lean`) includes `‖H‖ * ‖H⁻¹‖ ≤ κ`, under which Lemma 1 (`lemma1_regret_equivalence`), Theorem 1 (`thm1_undisturbed_regret_bound`), and Theorem 2 (`thm2_disturbed_regret_bound`) hold unconditionally.

### 2. Missing State-Bound Factor $D$ in Target-Drift Lemma

- **Source location**: `root.tex`, lines 748–751.
- **Note**: The displayed inequality in Lemma 2 reads $\|z^{t+\tau} - z^t\| \le \eta \tau L$, omitting the state-norm bound factor $D$ from Assumption 3 (`\|\nabla f(x)\| \le L D`). Both the proof of Lemma 2 (`root.tex`, lines 755 and 760) and the tracking-error bound in Theorem 1 (`root.tex`, line 802) use the dimensionally consistent factor $\eta \tau L D$.
- **Counterexample**: `Papers.arxiv_2504_16581.erratum_lemma2_counterexample` (`SimulationsAndErrata.lean`) constructs a $1$-state system with $D = 2$, $L = 1$, $\eta = 1/2$, and $\tau = 1$ where $\|z_1 - z_0\| = 1 > 1/2 = \eta \tau L$, while $\|z_1 - z_0\| \le \eta \tau L D = 1$ holds.
- **Amended formalization**: `Papers.arxiv_2504_16581.olc_target_diff_le` (`UndisturbedControl.lean`) establishes `‖z (t + τ) - z t‖ ≤ (τ : ℝ) * |η| * (L * D)`.

### 3. Intermediate Nominal Trajectory Norm and Regret Claims in Proof of Theorem 2

- **Source location**: `root.tex`, lines 828–836.
- **Note**: The theorem statement is true as stated:
  $$\mathcal{R}_u(T) \le \frac{2 L D^2}{\gamma}\left(\sqrt{T(1 + 4\kappa^2)} + 2\kappa\right).$$
  However, the appendix proof (`root.tex`, lines 831–836) asserts that the undisturbed nominal trajectory satisfies $\|\bar{x}_t\| < D$ (where $D$ is the uniform bound on the disturbed trajectory $x_t = \bar{x}_t + x_t^d$) and invokes Theorem 1 directly on $g_t(\bar{x}) = f_t(\bar{x} + x_t^d)$. When large inputs and disturbances partially cancel in $x_t = \bar{x}_t + x_t^d$, the nominal state $\bar{x}_t$ can have norm strictly larger than $D$, and the nominal steady-state regret $\mathcal{R}_x^g(T)$ can exceed the Theorem 1 bound with constant $D$.
- **Counterexample**: `Papers.arxiv_2504_16581.erratum_thm2_proof_counterexample` (`SimulationsAndErrata.lean`) exhibits a $1$-state system with $U = [99, 101]$, $w_t \equiv -100$, and $D = 1$ where $\|\bar{x}_1\| = 99 > 1 = D$ and the nominal steady-state regret is $101 > 2(\sqrt{5} + 1)$, while the disturbed constant-input regret bound of Theorem 2 holds.
- **Amended formalization**: `Papers.arxiv_2504_16581.thm2_disturbed_regret_bound` (`DisturbedControl.lean`) proves Theorem 2 directly via the superposition decomposition $x_t - x_t^{u^*} = (\bar{x}_t - x^*) + (x^* - \bar{x}_t^{u^*})$, using the bound $\|x_t\| \le D$ on the actual disturbed trajectory.

### 4. Minor Typographical Items in Appendix A

- **Source location**: `root.tex`, lines 677–686.
- **Note**: The gradient feedback pair is printed as $\big(\nabla_x f_t(x_t, u_t), \nabla_x f_t(x_t, u_t)\big)$ (repeating $\nabla_x$ in the second component instead of $\nabla_u f_t(x_t, u_t)$), and the initial iterate in $\mathcal{X}_u$ is printed as $(z_1, x_1) \in \mathcal{X}_u$ rather than $(z_1, u_1) \in \mathcal{X}_u$.
- **Amended formalization**: `Papers.arxiv_2504_16581.augGradient` (`InputDependent.lean`) pairs `augGradState` ($\nabla_x f_t$) with `augGradInput` ($\nabla_u f_t$), initializes at $p_0 \in \mathcal{X}_u$, and proves the $O(\kappa (L_u + L_x) D^2 \sqrt{T} / \gamma)$ regret bound in `appendixA_undisturbed_inputDependentRegret_bound`.

## Source & Attribution

- **Title**: *Revisiting Regret Benchmarks in Online Non-Stochastic Control*
- **Author(s)**: Vijeth Hebbar, Cédric Langbort
- **Copyright**: Copyright © 2025 Vijeth Hebbar, Cédric Langbort (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.16581 (`arXiv:2504.16581v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all mathematical definitions, assumptions, lemmas, propositions, theorems, algorithmic rollouts, and appendix extensions from Hebbar and Langbort (`arXiv:2504.16581`, `root.tex`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Empirical simulation plots in Section 5 (`Figures/Benchmark_comparison.png`, `Figures/regret-FI.png`, `Figures/regret-DAC.png`, which are omitted from the arXiv source bundle) are not reproduced as numerical curves; instead, the exact Section 5 state-transition matrix $A$, input matrix $B$, quadratic convex stage costs $f_t(x) = (x - c_t)^\top Q_t (x - c_t)$, strong stability parameters, and finite-horizon regret inequality are formalized analytically in `Papers.arxiv_2504_16581.SimulationsAndErrata`.

## Section-to-Module Mapping

| Source Section / Label | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §1–2 Setup, Strong Stability, BIBO Bounds, Regret Benchmarks | `Papers.arxiv_2504_16581.System` | `mulEuclidean`, `disturbedTraj`, `undisturbedTraj`, `disturbanceTraj`, `superposition_eq`, `nominalCost`, `steadyStateSet`, `steadyStateInput`, `biboBound`, `norm_disturbedTraj_le_biboBound`, `steadyStateRegret`, `constantInputRegret` |
| §2.2 Benchmark Equivalence | `Papers.arxiv_2504_16581.System` | `lemma1_const_input_sub_steadyState_le`, `steadyState_sub_const_input_le`, `lemma1_regret_equivalence` |
| §3.1 & Appendix B.2 Disturbance-Free OLC & Regret Bound | `Papers.arxiv_2504_16581.UndisturbedControl` | `neumann_series_complex`, `olcUndisturbedState`, `olcUndisturbedTarget`, `olcUndisturbedInput`, `IsOlcUndisturbedRun`, `olc_target_diff_le`, `olc_tracking_error_paper_norm_le`, `thm1_undisturbed_regret_bound_of_run`, `thm1_undisturbed_regret_bound`, `thm1_undisturbed_constant_input_regret_bound` |
| §3.2 & Appendix B.3 Disturbed OLC & Regret Bound | `Papers.arxiv_2504_16581.DisturbedControl` | `prop1_problem_equivalence_general`, `prop1_problem_equivalence`, `nominal_gradient_along_traj`, `olcDisturbedState`, `IsOlcDisturbedRun`, `thm2_disturbed_regret_bound_of_run`, `thm2_disturbed_regret_bound`, `thm2_disturbed_regret_bound_stronger` |
| §4 Connection to Agarwal et al. | `Papers.arxiv_2504_16581.DisturbedControl` | `dacInput`, `dacTraj`, `dacPolicySet`, `dacBenchmark`, `dacBenchmark_eq_nominal`, `fixedInputBenchmark`, `fixedInputBenchmark_eq_nominal`, `fixedInputBenchmark_sub_steadyState_nominal_le` |
| Appendix A Input-Dependent Stage Costs | `Papers.arxiv_2504_16581.DisturbedControl`, `Papers.arxiv_2504_16581.InputDependent` | `augmentedSteadyStateSet`, `inputDependentRegret`, `augmentedSteadyStateSetL2`, `augGradState`, `augGradInput`, `olcAugRollout`, `appendixA_undisturbed_inputDependentRegret_bound`, `nominalInputCost`, `appendixA_disturbed_inputDependent_equivalence` |
| §5 Simulation System & Source Discrepancy Counterexamples | `Papers.arxiv_2504_16581.SimulationsAndErrata` | `simMatrixA`, `simMatrixB`, `simMatrixA_l2_opNorm_le`, `simMatrixA_isStrongStable`, `simQuadCost`, `section5_joint_nonvacuity_witness`, `erratum_ass1_lemma1_counterexample`, `erratum_ass1_thm1_counterexample`, `erratum_lemma2_counterexample`, `erratum_thm2_proof_counterexample` |
| Reusable Matrix & Hilbert-Space Foundations | `PaperLib.Analysis.Matrix.StrongStability`, `PaperLib.Optimization.OnlineConvex.ProjectedOGD` | `Matrix.IsStrongStable`, `Matrix.IsStrongStable.l2_opNorm_pow_le`, `Matrix.IsStrongStable.tsum_pow_eq_inv_one_sub`, `Matrix.tsum_pow_eq_inv_one_sub_of_spectralRadius_lt_one`, `Optimization.ogdTraj`, `Optimization.norm_ogdTraj_add_sub_le`, `Optimization.ogd_linear_regret_const_bound_le` |
