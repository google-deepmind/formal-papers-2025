# Distributionally Robust Model Predictive Control with Mixture of Gaussian Processes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Jingyi Wu and Chao Ning, *Distributionally Robust Model Predictive Control with Mixture of Gaussian Processes* (`arXiv:2502.05448v1`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified in the compiled LaTeX source (`main.tex`, `arXiv:2502.05448v1`) during formalization, together with formal Lean 4 counterexamples and amended statements.

### 1. Reversed Inequality Sign in the Telescoping Step of Theorem 3's Proof

- **Source location**: `main.tex` (`arXiv:2502.05448v1`), Section V ("Theoretical Properties"), proof of Theorem 3, line 493.
- **Note**:
  In Equation (20) (`main.tex` lines 484–491), the proof establishes the Riccati-based cost descent inequality
  $$J_{t+1}^* \le J_{t+1} = \sum_{k=1}^{N-1} \left(\|s_{k|t}^*\|_Q^2 + \|v_{k|t}^*\|_R^2\right) + \|s_{N|t}^*\|_Q^2 + \|K s_{N|t}^*\|_R^2 + \|(A + BK) s_{N|t}^*\|_P^2 \le J_t^*.$$
  Subtracting the stage cost $\|s_{0|t}^*\|_Q^2 + \|v_{0|t}^*\|_R^2$ from $J_t^*$ yields
  $$J_{t+1}^* + \|s_{0|t}^*\|_Q^2 + \|v_{0|t}^*\|_R^2 \le J_t^*, \qquad \text{or equivalently} \qquad J_{t+1}^* - J_t^* \le -\left(\|s_{0|t}^*\|_Q^2 + \|v_{0|t}^*\|_R^2\right).$$
  On line 493, the right-hand side is written with the opposite sign orientation as
  $$J_{t+1}^* - J_t^* \le \|s_{0|t}^*\|_Q^2 + \|v_{0|t}^*\|_R^2,$$
  and summing from $t = 0$ is stated as
  $$J_0^* - J_\infty^* \le \sum_{t=0}^\infty \left(\|s_{0|t}^*\|_Q^2 + \|v_{0|t}^*\|_R^2\right).$$
  With the inequality oriented in that direction, the stage-cost series $\sum_{t=0}^\infty (\|s_{0|t}^*\|_Q^2 + \|v_{0|t}^*\|_R^2)$ is bounded *below* rather than *above* by $J_0^* - J_\infty^*$, which does not imply convergence of $\|s_{0|t}^*\|_Q^2$ and $\|v_{0|t}^*\|_R^2$ to zero. Moreover, even for optimal closed-loop trajectories satisfying all standing and local assumptions of Theorem 3, the stated inequality $J_0^* - J_\infty^* \le \sum_{t=0}^\infty (\|s_{0|t}^*\|_Q^2 + \|v_{0|t}^*\|_R^2)$ does not hold in general.
- **Formal Lean Counterexample**:
  `Papers.arxiv_2502_05448.telescopingCounterexample_refutes_paper_inequality` in `Papers/arxiv_2502_05448/CaseStudies.lean` constructs an explicit controllable and stabilizable 1D LTI system ($A = [1], B = [1], Q = [1], R = [2], P = [2], K = [-1/2], N = 2$) with compact boxes containing the origin in their interiors ($\mathbb{X} = [-4, 4], \mathbb{U} = [-4, 4], \mathbb{W} = [-1/2, 1/2]$), non-degenerate 2-mode MoGP uncertainty ($\varepsilon = 1/2$), initial state $x_0 = [2]$, and bounded disturbance realization $w_0 = [-1/2], w_{t \ge 1} = [0]$. The theorem proves that for *every* optimal receding-horizon policy, $J_0^* = 2$ and $J_t^* = 0$ for all $t \ge 1$ (so $J_\infty^* = \lim_{t \to \infty} J_t^* = 0$ and $J_0^* - J_\infty^* = 2$), whereas $\sum_{t=0}^\infty (\|s_{0|t}^*\|_Q^2 + \|v_{0|t}^*\|_R^2) = 3/2 < 2$, giving a counterexample to $J_0^* - J_\infty^* \le \sum_{t=0}^\infty (\|s_{0|t}^*\|_Q^2 + \|v_{0|t}^*\|_R^2)$.
- **Amended Statement & Proof**:
  In `Papers/arxiv_2502_05448/MPCStability.lean`, `optimal_mpcCost_succ_le` proves the sharp one-step descent inequality $J_{t+1}^* + \|s_{0|t}^*\|_Q^2 + \|v_{0|t}^*\|_R^2 \le J_t^*$, `sum_stageCost_le_optimal_mpcCost_sub` proves the corrected partial-sum bound
  $$\sum_{t=0}^{T-1} \left(\|s_{0|t}^*\|_Q^2 + \|v_{0|t}^*\|_R^2\right) \le J_0^* - J_T^* \le J_0^*,$$
  and `summable_optimal_stageCost` deduces summability of the stage costs, completing the proof of Theorem 3 (`closed_loop_stability`).

## Source & Attribution

- **Title**: *Distributionally Robust Model Predictive Control with Mixture of Gaussian Processes*
- **Author(s)**: Jingyi Wu, Chao Ning
- **Copyright**: Copyright © 2025 Jingyi Wu, Chao Ning (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.05448 (`arXiv:2502.05448v1`); arXiv eess.SY (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

This formalization covers all mathematical definitions, propositions, and theorems in Sections II–V of `arXiv:2502.05448v1`—together with the control-theoretic models, controllability and Riccati properties, sharp minimal Robust Positively Invariant (mRPI) set bounds, and joint non-vacuity witnesses for the Section VI case studies—under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without `sorry` or extra axioms:

1. **Problem Formulation & Constraint Sets (Section II)**:
   Discrete-time LTI dynamics $x_{k+1} = A x_k + B u_k + w(x_k)$ with bounded state-dependent disturbance $w(x_k) \in \mathbb{W} = [\tilde{w}_1, \tilde{w}_2]$, compact box state constraints $\mathbb{X} = [\tilde{x}_1, \tilde{x}_2]$ and polyhedral input constraints $\mathbb{U} = \{u \mid H_u u \le h_u\}$ containing the origin in their interiors, chance constraints $\Pr(x_k \in \mathbb{X}) \ge 1 - \varepsilon$, and Distributionally Robust Conditional Value-at-Risk ($\mathrm{DR\text{-}CVaR}$) constraints.
2. **Infinite Mixture of Gaussian Processes (Section III)**:
   MoGP observation likelihood, input-dependent Dirichlet process gating network with kernel-weighted leave-one-out effective cluster counts $n_{-i,j}$ and exact Chinese Restaurant Process recovery under constant kernels, local Gaussian process posterior mean $\mu_j(z^*)$ and variance $\Sigma_j(z^*)$ (with exact bridges to ordinary Kriging and Schur complement bounds), and the predictive Gaussian mixture distribution $\sum_{j=1}^M \gamma_{a,j}(z^*) \mathcal{N}(\mu_{a,j}(z^*), \Sigma_{a,j}(z^*))$.
3. **State-Dependent Ambiguity Sets & Tractable SOCP Reformulation (Sections IV.A & IV.C, Theorem 1)**:
   Local moment ambiguity sets $\mathcal{W}_{\tau,j}(\mathbb{W}, x^*)$, weighted Minkowski mixture ambiguity sets $\mathcal{W}_\tau(x^*)$, shifted one-step state ambiguity sets $Q_\tau(x_{1|t})$, second-order cone (SOC) characterization of quadratic nonnegativity on compact intervals, single-mode moment duality, and **Theorem 1** (`satisfiesDRCVaRConstraint_iff_socpTighteningMargin` and stacked box form `forall_satisfiesDRCVaRConstraint_iff_mem_boxSet`), proving exact equivalence between the $\mathrm{DR\text{-}CVaR}$ constraints on $x_{1|t}$ and the finite-dimensional second-order cone program (SOCP) tightening margins $\eta_{i,t}^{(\tau)}$.
4. **Tube MPC, mRPI Set, Recursive Feasibility & Closed-Loop Stability (Sections IV.B & V, Theorems 2 & 3)**:
   Ancillary feedback control law $u_k = K(x_k - s_k) + v_k$, nominal/error decoupling, Pontryagin set difference $S \ominus E$, exact infinite Minkowski series $\mathcal{Z} = \bigoplus_{k=0}^\infty (A + BK)^k \mathbb{W}$ with proofs of summability, robust positive invariance, minimality among closed RPI sets, convexity, and compactness, positive-invariant terminal set $\mathcal{X}_f$, Weierstrass attainment of optimal plans (`exists_optimal_modrMPC`), **Theorem 2** recursive feasibility (`recursive_feasibility` and `recursive_feasibility_closedLoop`), unique positive-definite stabilizing discrete-time algebraic Riccati equation (DARE) solvability (`existsUnique_posDef_isStabilizingDARE_of_posDef`), and **Theorem 3** closed-loop asymptotic stability (`closed_loop_stability`), establishing $\lim_{t \to \infty} s_{0|t}^* = 0$, $\lim_{t \to \infty} v_{0|t}^* = 0$, $x_t - s_{0|t}^* \in \mathcal{Z}$, and $\lim_{t \to \infty} \mathrm{dist}(x_t, \mathcal{Z}) = 0$.
5. **Case Studies & Proof-Step Verification (Section VI & Section V)**:
   Formal verification of Kalman controllability and unique DARE solvability for the Section VI.A 2D double-integrator system, explicit stabilizing DARE solution, sharp coordinatewise mRPI bounds, and joint non-vacuity of Theorems 1–3 on the Section VI.B 4D planar quadrotor system (`quadrotor_joint_theorems_witness`), and a formal counterexample (`telescopingCounterexample_refutes_paper_inequality`) to the reversed telescoping inequality in the proof of Theorem 3 (`main.tex` line 493; see `## Formalization Notes`). Note that the empirical Monte Carlo average-cost tables and trajectory plots reported in Section VI.A–B are numerical simulation experiments outside the scope of the formal theorem statements.

## Module & Source Mapping

| Source Location (`main.tex`, `arXiv:2502.05448v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section II | `AmbiguitySet.lean`, `TubeMPC.lean` | `boxSet`, `polyhedralSet`, `boxSet_eq_polyhedralSet`, `SatisfiesDRCVaRConstraint`, `chanceConstraint_of_satisfiesDRCVaRConstraint`, `actualStep`, `tubeControl` |
| Section III | `MoGP.lean` | `mogpObservationLikelihood`, `dpEffectiveCount`, `dpOccupiedClusterProb`, `dpNewClusterProb`, `gpPredictiveMean`, `gpPredictiveVar`, `mogpPredictiveMeasure` |
| Section IV.A | `AmbiguitySet.lean` | `localAmbiguitySet`, `mixtureAmbiguitySet`, `shiftedStateAmbiguitySet`, `satisfiesDRCVaRConstraint_iff_cvarShiftObj` |
| Section IV.B | `TubeMPC.lean`, `MPCStability.lean` | `nominalStep`, `errorStep`, `pontryaginDiff`, `mRPISet`, `isRobustPositiveInvariantSet_mRPISet`, `mRPISet_subset_of_isClosed_rpi`, `isCompact_mRPISet`, `terminalSet`, `IsMPCFeasible` |
| Section IV.C, Theorem 1 | `MomentDuality.lean`, `SOCPReformulation.lean`, `MPCStability.lean` | `IsSOCQuadraticNonneg`, `exists_isSOCQuadraticNonneg_iff_forall_mem_Icc`, `LocalMomentDualFeasible`, `IsSOCPFeasible`, `socpTighteningMargin`, `satisfiesDRCVaRConstraint_iff_socpTighteningMargin`, `forall_satisfiesDRCVaRConstraint_iff_mem_boxSet`, `IsMoDRMPCFeasible`, `isMPCFeasible_iff_isMoDRMPCFeasible`, `exists_optimal_modrMPC` |
| Section V, Theorem 2 | `MPCStability.lean` | `shiftedMPCPlan`, `recursive_feasibility`, `closedLoopTraj`, `recursive_feasibility_closedLoop` |
| Section V, Theorem 3 | `MPCStability.lean` | `existsUnique_posDef_isStabilizingDARE_of_posDef`, `lyapunov_decrease_of_isStabilizingDARE`, `optimal_mpcCost_succ_le`, `sum_stageCost_le_optimal_mpcCost_sub`, `summable_optimal_stageCost`, `closed_loop_stability` |
| Section VI.A–B & Section V line 493 | `CaseStudies.lean` | `numerical_isControllable`, `numerical_existsUnique_dare`, `quadrotor_isStabilizingDARE`, `mem_mRPISet_quadrotor_bounds`, `quadrotorPlan_isMoDRMPCFeasible`, `quadrotor_joint_theorems_witness`, `telescopingCounterexample_refutes_paper_inequality` |

## Verification

To build and verify the entire formalization:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2502_05448'
```
