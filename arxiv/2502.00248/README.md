# Provably-Stable Neural Network-Based Control of Nonlinear Systems (`arXiv:2502.00248`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in Anran Li, John P. Swensen, and Mehdi
Hosseinzadeh, *Provably-Stable Neural Network-Based Control of Nonlinear Systems* (`arXiv:2502.00248`).

## Formalization Notes

All references below refer to the compiled LaTeX source `main.tex`
of `arXiv:2502.00248` (published in *Engineering Applications of Artificial Intelligence*, Vol. 138,
2024, 109252).

1. **Equilibrium-offset condition in recursive feasibility (`main.tex:311-318`, Theorem 1)**:
   - *Source statement*: Theorem 1 states that if the one-step-ahead predictive control
     optimization problem (Problem (3), `main.tex:262-273`) is feasible at $t = 0$, then under
     Assumption 1 (`main.tex:199-201`, stabilizability of $(A^\dagger, B^\dagger)$ on
     $\mathcal{X}$) it remains feasible for all $t > 0$.
   - *Discrepancy*: Because Eq. (3b) (`main.tex:269`) uses the homogeneous linearized prediction
     $x^+ = A_t x(t) + B_t u$ (without the affine offset $f(x(t)) - A_t x(t)$) while Eq. (3d)
     (`main.tex:271`) measures the Lyapunov function $V(x, r, P) = \Vert x - \bar{x}_r \Vert_P$
     relative to $\bar{x}_r$, shifting a stabilizing feedback law $u = u_0 - K_t (x(t) - \bar{x}_r)$
     around $\bar{x}_r$ requires the equilibrium offset compatibility condition
     $(I - A_t) \bar{x}_r \in \mathrm{range}(B_t)$ (equivalently,
     $\exists u_0 \in \mathbb{R}^p,\; A_t \bar{x}_r + B_t u_0 = \bar{x}_r$). When $\bar{x}_r \neq 0$
     and $(I - A_t) \bar{x}_r \notin \mathrm{range}(B_t)$, feasibility at $t = 0$ does not imply
     feasibility at $t = 1$.
   - *Counterexample and repair*: `counterexample_theorem_feasibility` in
     `Papers/arxiv_2502_00248/OneStepPredictive.lean` constructs the 1-dimensional affine system
     $x(t+1) = \tfrac{1}{2} x(t) + 1$ ($f(x) = \tfrac{1}{2} x + 1$, $g(x) = 0$, $h(x, u) = x$) on
     $\mathcal{X} = \mathbb{R}$ with $r = 2$, $\bar{x}_r = 2$, $\bar{u}_r = 0$, $\theta = 1$, and
     initial state $x(0) = -2$. All standing assumptions (Assumptions 1–3 with $\delta = 1$,
     $\mu_f = \tfrac{1}{2}$, $\mu_g = 0$) and steady-state admissibility hold, and the problem is
     feasible at $t = 0$ (e.g., $u(0) = 0$, $P(0) = 16$), yet after one step $x(1) = 0$ and
     $x^+ = \tfrac{1}{2} \cdot 0 + 0 \cdot u = 0$, so
     $V(x^+, 2, P) - V(0, 2, P) = 0 > -2 = -\theta \lvert 0 - 2 \rvert$ for every $P \succ 0$.
     The amended statements `exists_oneStepFeasible_of_isStabilizable_of_offset` and
     `recursive_feasibility` include the offset condition
     $\exists u_0,\; A_t \bar{x}_r + B_t u_0 = \bar{x}_r$, which holds automatically when
     $\bar{x}_r = 0$ (`recursive_feasibility_zero_equilibrium`) or when the system is linear
     (`recursive_feasibility_linear`).

2. **Cross-step feasibility and uniform spectral bounds in Theorem 2 (`main.tex:325-409`) and Theorem 3 (`main.tex:524-635`)**:
   - *Source statement*: In the proof of Theorem 2 (`main.tex:371-374`, Eq. (10)),
     optimality of $(u^\ast(t+1), P^\ast(t+1))$ at state $x(t+1)$ is applied to compare
     $J(u^\ast(t+1), P^\ast(t+1) \mid x(t+1), r) \le J(u^\ast(t+1), P^\ast(t) \mid x(t+1), r)$,
     and lines `408` and `619` invoke uniform spectral bounds
     $\bar{\lambda}_P = \sup_{t \ge 0} \lambda_{\max}(P^\ast(t))$ and
     $\underline{\lambda}_P = \inf_{t \ge 0} \lambda_{\min}(P^\ast(t)) > 0$.
   - *Discrepancy*: Because the optimal weighting matrix $P^\ast(t)$ varies with $t$, the mixed
     pair $(u^\ast(t+1), P^\ast(t))$ satisfies Eq. (3d) at $x(t+1)$ only
     when $P^\ast(t)$ also certifies the one-step decay inequality for $u^\ast(t+1)$ at $x(t+1)$.
     Without this cross-step feasibility condition (or a time-invariant $P^\ast$), Eq. (13)
     (`main.tex:388-390`) and Eq. (15) (`main.tex:402-404`) can fail even when
     $(u^\ast(t), P^\ast(t))$ is optimal at every step. Furthermore, because $V(x, r, P^\ast(t))$
     ranges between $\sqrt{\underline{\lambda}_P}\Vert x - \bar{x}_r \Vert$ and
     $\sqrt{\bar{\lambda}_P}\Vert x - \bar{x}_r \Vert$, the explicit Euclidean ultimate bounds
     carry the condition-number factor $\sqrt{\bar{\lambda}_P / \underline{\lambda}_P}$
     (established in `oneStep_ultimate_bound_explicit` and `nnControl_ultimate_bound_explicit`
     via the unperturbed Lyapunov sequence $V(x(t), r, P^\ast(t))$, without requiring
     $\bar{\Delta P} < \underline{\lambda}_P$ or an upper bound on $\theta$).
   - *Counterexample and repair*: `counterexample_optimality_cross_step` and
     `counterexample_theorem_mainController_unbounded` in
     `Papers/arxiv_2502_00248/CrossStepSharpness.lean` establish both parts of this discrepancy:
     first, the 1-dimensional bilinear system
     $x(t+1) = x(t) + (\tfrac{1}{8} + \tfrac{7}{8} x(t)) u(t)$ on $\mathcal{X} = [0, 1]$ with
     $r = \bar{x}_r = \bar{u}_r = 0$, $\delta = 0$, $Q_x = 0$, $Q_u = 16$, $\theta = 1$, and
     $x(0) = 1$, where $(u^\ast(0), P^\ast(0)) = (-\tfrac{1}{2}, 4)$ and
     $(u^\ast(1), P^\ast(1)) = (-\tfrac{1}{3}, \tfrac{64}{9})$ are the unique global minimizers at
     $t = 0$ and $t = 1$, yet $(u^\ast(1), P^\ast(0))$ is infeasible at $t = 1$ and
     $\Delta V(0) = \tfrac{4}{3} - 2 = -\tfrac{2}{3} > -1 = 3\sqrt{\bar{\lambda}_P}\delta -
     \theta \lvert x(0) - \bar{x}_r \rvert$; second, the smooth rational 1-dimensional system
     $x(t+1) = x(t) + \frac{x(t)^2}{1+x(t)^2} + \frac{1}{(1+x(t)^2)^2} u(t)$ on
     $\mathcal{X} = \mathbb{R}$ with $Q_x = 0$, $Q_u = 1$, $r = \bar{x}_r = \bar{u}_r = 0$,
     $\theta = 1$, and $x(0) = 10$, which satisfies all standing assumptions ($\delta = 1$,
     $\mu_f = \mu_g = 2$, global pointwise stabilizability, and steady-state admissibility) and
     admits a globally optimal sequence $(u^\ast(t), P^\ast(t))$ at every $t \ge 0$ whose
     closed-loop trajectory diverges as $x(t) \ge 10 + t/4 \to +\infty$ when uniform spectral
     bounds and cross-step feasibility are absent. Theorems `oneStep_stability_and_convergence`
     (requiring only $\bar{\lambda}_P < \infty$ and cross-step feasibility, without
     $\underline{\lambda}_P > 0$), `oneStep_linear_asymptotic_convergence` (requiring only
     cross-step feasibility), `oneStep_stability_and_convergence_const_P`,
     `oneStep_ultimate_bound_explicit`, `nnControl_stability_and_convergence`, and
     `nnControl_ultimate_bound_explicit` state the exact cross-step feasibility and spectral-bound
     conditions explicitly.

## Source & Attribution

- **Title**: *Provably-Stable Neural Network-Based Control of Nonlinear Systems*
- **Author(s)**: Anran Li, John P. Swensen, Mehdi Hosseinzadeh
- **Copyright**: Copyright © 2025 Anran Li, John P. Swensen, Mehdi Hosseinzadeh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.00248 (`arXiv:2502.00248v1`); DOI: https://doi.org/10.1016/j.engappai.2024.109252; Engineering Applications of Artificial Intelligence, volume 138, 109252 (2024).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: All formalizable mathematical definitions, assumptions, lemmas, remarks,
  and theorems in Sections 2, 3, 4, 5, and 6 of `main.tex` are
  formalized, including the discrete-time affine nonlinear control system (Eq. (1)),
  standing stabilizability and Lipschitz assumptions (Assumptions 1–3), steady-state admissible
  references and admissible reference set $\mathcal{R}$ (Eq. (2)), weighted
  quadratic seminorm and Lyapunov properties (Footnotes 2–6), linear exponential stability and
  one-step LQR equivalence (Remarks 1–2), repaired recursive feasibility (Theorem 1), closed-loop
  stability, explicit ultimate tracking-error bounds, asymptotic threshold tuning, and linear
  asymptotic stability for the one-step-ahead predictive controller (Theorem 2 and Remarks 4–5),
  the offline grid training dataset $\mathbb{D}_{\mathrm{training}}$ and canonical feedforward
  `NeuralNetwork.ANN` controller realizations (Section 4), closed-loop stability, boundedness on
  compact operating regions, explicit tracking-error threshold $\vartheta$, and ideal-NN recovery
  under bounded neural-network approximation errors (Theorem 3 and Remarks 7–8), positive
  invariance, maximality, and neighborhood-falsification shrinkage of the region of attraction
  $\Phi(r)$ (Eq. (29)), and the discretized inverted pendulum system (Eq. (32))
  with a concrete 6-hidden-layer `NeuralNetwork.ANN` closed-loop equilibrium witness. Qualitative
  prose discussions (Remarks 3 and 6) and numerical simulations, neural-network training runs, and
  hardware drone experiments in Sections 6.1–6.3 and 7 do not state formal mathematical theorems.
- **Formalization notes**: Two statement discrepancies in Theorem 1 and
  the cross-step optimality and spectral-boundedness assumptions of Theorem 2 and Theorem 3 are documented
  with compiling Lean counterexamples in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §1 Notation & §2 Problem Statement (Eqs. (1)–(2)) | `Papers/arxiv_2502_00248/Defs.lean` | `AffineNonlinearSystem`, `IsLinearizationStabilizable`, `HasLinearizationErrorBound`, `HasLipschitzDynamics`, `IsSteadyStateAdmissible`, `steadyStateAdmissibleSet`, `quadNorm`, `lyapunovFun` |
| §3.1 Control Structure & Footnotes 2–6 | `Papers/arxiv_2502_00248/NormBounds.lean` | `quadNorm_add_le_of_posDef`, `quadNorm_add_matrix_le`, `quadNorm_le_sqrt_opNorm_mul_euclidNorm`, `lambdaMin`, `lambdaMax`, `sqrt_lambdaMin_mul_euclidNorm_le_quadNorm`, `quadNorm_le_sqrt_lambdaMax_mul_euclidNorm`, `discrete_lyapunov_ultimate_bound` |
| §3.1–3.2 Remarks 1–2 & Theorem 1 | `Papers/arxiv_2502_00248/OneStepPredictive.lean` | `linear_exponential_stability`, `linear_system_exponential_stability`, `oneStepCost_eq_lqrFiniteCost`, `isMinOn_oneStepCost_iff_lqrFiniteCost`, `exists_oneStepFeasible_at_equilibrium_iff`, `recursive_feasibility`, `recursive_feasibility_zero_equilibrium`, `recursive_feasibility_linear`, `counterexample_theorem_feasibility` |
| §3.2 Theorem 2 & Remarks 4–5 | `Papers/arxiv_2502_00248/OneStepStability.lean` | `oneStepErrorThreshold`, `oneStep_deltaV_step`, `oneStep_stability_and_convergence`, `oneStep_stability_and_convergence_const_P`, `oneStep_ultimate_bound_explicit`, `oneStepErrorThreshold_tendsto_zero`, `oneStep_linear_asymptotic_convergence`, `oneStep_linear_asymptotic_stability` |
| §3.2 & §5.1 Sharpness Counterexamples | `Papers/arxiv_2502_00248/CrossStepSharpness.lean` | `counterexample_optimality_cross_step`, `counterexample_theorem_mainController_unbounded` |
| §4 Training, §5.1 Theorem 3 & Remarks 7–8 | `Papers/arxiv_2502_00248/NNControl.lean` | `TrainingSample`, `trainingGridDataset`, `ncard_trainingGridDataset`, `annControlInput`, `annLyapunovMatrix`, `bddAbove_annControlInput_of_isCompact`, `annClosedLoopStep`, `nnMinTheta`, `nnErrorThreshold`, `nnControl_deltaV_step`, `nnControl_stability_and_convergence`, `nnControl_ultimate_bound_explicit`, `annControl_stability_and_convergence`, `nnErrorThreshold_ideal` |
| §5.2 Region of Attraction (Eq. (29)) | `Papers/arxiv_2502_00248/RegionOfAttraction.lean` | `regionOfAttraction_subset`, `equilibrium_mem_regionOfAttraction`, `isPositiveInvariantSet_regionOfAttraction`, `isGreatest_regionOfAttraction`, `not_mem_regionOfAttraction_of_exit`, `exists_isOpen_disjoint_regionOfAttraction_of_exit`, `regionOfAttraction_falsification_shrink`, `continuous_annClosedLoopStep`, `annControl_stability_on_regionOfAttraction` |
| §6 Simulation Benchmark (Eq. (32)) | `Papers/arxiv_2502_00248/Examples.lean` | `invertedPendulumSystem`, `jacobianAt_invertedPendulumSystem`, `isLinearizationStabilizable_invertedPendulumSystem`, `hasLinearizationErrorBound_invertedPendulumSystem`, `hasLipschitzDynamics_invertedPendulumSystem`, `invertedPendulumSystem_joint_standing_assumptions`, `invertedPendulumSystem_recursive_feasibility_origin`, `pendulumBenchmarkANN`, `pendulumBenchmarkANN_origin_in_regionOfAttraction` |
