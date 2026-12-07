# Multi-Vehicle Guidance for Formation Flight on Libration Point Orbits

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yuri Shimane, Purnanand Elango, and Avishai Weiss, *"Multi-Vehicle Guidance for Formation Flight on Libration Point Orbits"* (`arXiv:2509.14730v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

# Statement Discrepancies and Formalization Notes (`arXiv:2509.14730v1`)

This document records minor notational and index discrepancies identified in the compiled LaTeX source (`main.tex`, `arXiv:2509.14730v1`) during formalization, along with the mathematically consistent definitions formalized in `Papers/arxiv_2509_14730/`.

## Source & Attribution

- **Title**: *Multi-Vehicle Guidance for Formation Flight on Libration Point Orbits*
- **Author(s)**: Yuri Shimane, Purnanand Elango, Avishai Weiss
- **Copyright**: Copyright © 2025 Yuri Shimane, Purnanand Elango, Avishai Weiss (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.14730 (`arXiv:2509.14730v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Structure

All definitions and theorems are isolated inside `namespace Papers.arxiv_2509_14730` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical Monte Carlo simulation plots in Section 6 are experimental Julia/Clarabel numerical outputs and are not part of the deductive formalization; all analytical definitions, reformulations, derivative/Jacobian identities, feasibility theorems, error-model properties, and verified formalization notes disproofs in Sections 2–6 are formalized across five modules:

1. **`Papers.arxiv_2509_14730.Dynamics`** (`Papers/arxiv_2509_14730/Dynamics.lean`, Section 2.1):
   - Six-dimensional translational state space `SpacecraftState` and Euclidean coordinate equivalences (`spacecraftStateLpEquiv`, `spacecraftStateEquiv`).
   - Inverse-cube dipole map `invCubeVec`, Fréchet derivative `dipoleGradientCLM`, symmetry, radial/orthogonal eigenspaces, and unconditional trace-freeness `trace_dipoleGradientMatrix`.
   - $N$-body high-fidelity ephemeris model (HFEM) central-body gravity, third-body tidal perturbations, cannonball solar radiation pressure (`centralGravityAccel`, `thirdBodyAccel`, `cannonballSRPAccel`, `HfemParams.hfemField`), impulsive velocity-change propagation and Fundamental Theorem of Calculus equivalence (`impulsivePropagate_eq_iff_hasDerivWithinAt_Icc`), symmetric trace-free gravity-gradient and $6 \times 6$ block Jacobian (`HfemParams.hasFDerivAt_hfemField`, `HfemParams.trace_hfemJacobianMatrix`), canonical distance/velocity/time rescaling (`hasDerivAt_canonicalRescale`), decoupled $M$-vehicle dynamics (`multiHfemField`, `hasFDerivAt_multiHfemField`, `trace_multiHfemJacobianMatrix`), and concrete Earth–Moon–Sun lunar NRHO instantiations (`earthMoonSunParams`, `lunarFormationInitialState`).

2. **`Papers.arxiv_2509_14730.GuidanceProblem`** (`Papers/arxiv_2509_14730/GuidanceProblem.lean`, Sections 2.2, 3, and 6):
   - Osculating orbital mechanics (`specificAngularMomentum`, `radialVelocity`, `osculatingTrueAnomaly`), Lagrange's angular-momentum identity, principal range $(-\pi, \pi]$, and periapsis/apoapsis/circular-orbit specializations.
   - Ellipsoidal terminal targeting constraint `InTargetEllipsoid`, ordered and unordered spacecraft pair sets (`distinctPairs`, `unorderedPairs` of cardinality $M(M-1)$ and $\binom{M}{2}$), and cumulative $\Delta v$ cost `totalControlCost`.
   - Multiple-shooting MVGP feasibility predicates for unconstrained separation (`IsUnconstrainedSepFeasible`, Case (a)), nodal separation (`IsNodalSepFeasible`, Case (b)), continuous-time separation (`IsContinuousSepFeasible`, Case (c)), and hierarchical prioritized guidance (`IsHierarchicalFeasible`), together with the feasibility hierarchy `(c) ⇒ (b) ⇒ (a)`, `sInf` optimal fuel-cost monotonicity inequalities, an unconditional zero-hypothesis circular two-body Kepler two-vehicle formation witness (`exists_unconditional_circularKepler_twoVehicle_mvgp_feasible`), and a conditional Earth–Moon–Sun ephemeris instantiation (`exists_twoVehicle_earthMoonSun_strictMono_mvgp_feasible`).

3. **`Papers.arxiv_2509_14730.ConstraintTightening`** (`Papers/arxiv_2509_14730/ConstraintTightening.lean`, Section 4.1):
   - Normalized horizon coordinate `normalizedHorizonTime` ($\tau(t)$) and hyperbolic gradual tightening offset `tighteningOffset` ($\zeta(\delta r, t, \kappa)$), boundary evaluations ($\zeta = 0$ at $t_{0|j}$), strict monotonicity in $t$, monotonicity in $\kappa$, and asymptotic convergence $\zeta(\delta r, t, \kappa) \to \delta r$ as $\kappa \to \infty$.
   - One-step closed-loop recursive feasibility guarantee (`recursive_feasibility_one_step`, `recursive_feasibility_one_step_of_prop_nav_error`) under bounded propagation and navigation perturbations, exact rational evaluation on the Table 1 lunar NRHO benchmark, and Section 4.1 formalization notes disproofs (`literal_stateEstimate_ne_propagated_of_zero_nav_error`, `benchmarkNominalTrajectory_literal_stateEstimate_ne`, `multiVehicleState_dim_ne_six`).

4. **`Papers.arxiv_2509_14730.IsoperimetricReformulation`** (`Papers/arxiv_2509_14730/IsoperimetricReformulation.lean`, Section 4.2):
   - Global continuous differentiability (`hasDerivAt_posPartPow`) of the positive-part power penalty `posPartPow α s = (max s 0) ^ α` for $\alpha > 1$ (including at the switching threshold $s = 0$).
   - Fundamental continuous-time isoperimetric equivalence theorem (`isoperimetric_iff_forall_le_zero`) and multi-interval shooting-grid partition theorem (`isoperimetric_iff_forall_le_zero_grid`).
   - Augmented $(6M + 2\binom{M}{2})$-dimensional state-slack HFEM dynamics (`AugmentedState`, `augmentedHfemField`), single-interval and multi-node shooting-grid periodic slack boundary equivalences (`slack_periodic_iff_continuous_sep`, `augmentedHfem_grid_periodic_iff_continuous_sep`, `augmentedHfem_grid_periodic_iff_continuous_sep_single`) with an unconditional circular Kepler witness (`exists_augmentedHfem_grid_periodic_witness`), LICQ relaxation integral bound (`licq_relaxation_integral_bound`), exact block-triangular Fréchet derivative (`augmentedJacobianCLM`, `hasFDerivAt_augmentedHfemField`), and the augmented-dimension discrepancy disproof (`augmentedState_dim_ne_single_slack_dim`).

5. **`Papers.arxiv_2509_14730.AugmentedLagrangianSCP`** (`Papers/arxiv_2509_14730/AugmentedLagrangianSCP.lean`, Sections 4.3 and 5):
   - Time-varying linear variational initial value problem `IsStateTransitionMatrix` ($\dot{\boldsymbol{\Phi}}(t, t_k) = \boldsymbol{A}(t)\boldsymbol{\Phi}(t, t_k)$, $\boldsymbol{\Phi}(t_k, t_k) = \boldsymbol{I}$), bridged to the canonical time-varying propagator `Matrix.stateTransitionMatrix` (`isStateTransitionMatrix_stateTransitionMatrix`) and its autonomous matrix-exponential specialization `expStateTransitionMatrix` (`expStateTransitionMatrix_eq_stateTransitionMatrix`, `expStateTransitionMatrix_mul_comp`).
   - Affine shooting linearization (`linearizationDefect`, `SatisfiesLinearizedDynamics`), reference defect consistency, unique virtual-control elimination of artificial infeasibility for arbitrary trajectories and trust-region states (`existsUnique_virtualControl_completion`, `existsUnique_virtualControl_completion_inTrustRegion`, `exists_virtualControl_completion`), and global convexity, tight quadratic lower bound, and disproof of global non-negativity of the Augmented Lagrangian penalty (`convexOn_augmentedPenalty`, `augmentedPenalty_ge_neg_quad`, `augmentedPenalty_eq_neg_quad_at_minimizer`, `exists_augmentedPenalty_neg`, `augmentedPenalty_benchmark_neg_witness`), together with a disproof of zero-defect consistency when the reference impulse is omitted (`satisfiesLinearizedDynamics_reference_ne_zero_of_omitted_impulse`).
   - Two-vehicle nominal initial separation offset of $1.5\,\Delta r_{\min}$ (`norm_initialOffset_sub`) and Gates' maneuver execution error model bridged to `Matrix.rodrigues` (`rodriguesMatrix_eq_rodrigues_of_norm_one`) and `TauCeti.crossProductMatrix`, with full proof that Rodrigues' rotation matrix $\boldsymbol{T}(\delta\phi)$ belongs to $\mathrm{SO}(3)$ (`rodriguesMatrix_mem_specialOrthogonalGroup`) and preserves Euclidean norm (`norm_gatesExecutedManeuver`).

## Building

```bash
lake build
```

## 1. Closed-Loop State-Estimate Epoch Index and Dimension (Section 4.1, Lines 467–469)

- **Compiled source (`main.tex`, lines 467–469, `arXiv:2509.14730v1`)**:
  $$\hat{\boldsymbol{X}}(t_{j+1}) = \boldsymbol{X}(t_j) + \delta\boldsymbol{X}_{\mathrm{nav}}, \quad \delta\boldsymbol{X}_{\mathrm{nav}} \in \mathbb{R}^6$$
- **Note**: Equation (22) (line 460) defines the propagated true state $\boldsymbol{X}(t_{j+1}) \in \mathbb{R}^{6M}$ at epoch $t_{j+1}$, and Equation (43) (line 844) defines the navigation state estimate at epoch $t_j$ as $\hat{\boldsymbol{x}}_i(t_j) = \boldsymbol{x}_i(t_j) + [\delta\boldsymbol{r}_{\mathrm{nav}}^T, \delta\boldsymbol{v}_{\mathrm{nav}}^T]^T$. Writing $\boldsymbol{X}(t_j)$ on the right-hand side of line 467 refers to the previous epoch rather than the propagated state $\boldsymbol{X}(t_{j+1})$: along any non-equilibrium trajectory with $\boldsymbol{X}(t_{j+1}) \ne \boldsymbol{X}(t_j)$ and zero navigation error $\delta\boldsymbol{X}_{\mathrm{nav}} = \boldsymbol{0}$, $\boldsymbol{X}(t_j) + \boldsymbol{0} = \boldsymbol{X}(t_j) \ne \boldsymbol{X}(t_{j+1})$. Moreover, for $M \ge 2$ spacecraft, $\boldsymbol{X}(t) \in \mathbb{R}^{6M}$ has dimension $6M \ne 6$, so $\delta\boldsymbol{X}_{\mathrm{nav}}$ belongs to $\mathbb{R}^{6M}$ rather than $\mathbb{R}^6$.
- **Disproof & Formalization**: Proved under standard Lean axioms in `Papers.arxiv_2509_14730.ConstraintTightening.literal_stateEstimate_ne_propagated_of_zero_nav_error`, `Papers.arxiv_2509_14730.ConstraintTightening.benchmarkNominalTrajectory_literal_stateEstimate_ne`, and `Papers.arxiv_2509_14730.ConstraintTightening.multiVehicleState_dim_ne_six`. The repaired one-step navigation estimate around $\boldsymbol{X}(t_{j+1})$ in `MultiVehicleState M` is formalized in `Papers.arxiv_2509_14730.ConstraintTightening.recursive_feasibility_one_step_of_prop_nav_error`.

## 2. Augmented State and Zero-Block Dimensions (Sections 4.2 and 4.3, Lines 618–631, 690, 745, 751, 769, 784, 808)

- **Compiled source (`main.tex`, lines 554–555 vs. lines 618–631, 690, 745, 751, 769, 784, 808, `arXiv:2509.14730v1`)**:
  Line 554 defines $q = \binom{M}{2}$ unordered spacecraft pairs per path constraint, and line 555 defines the augmented state $\boldsymbol{X}^g(t) \in \mathbb{R}^{6M + 2q}$ combining $\boldsymbol{X}(t) \in \mathbb{R}^{6M}$, $q$ minimum-separation slacks $y^{(i,j)}_{\Delta r_{\min}}(t)$, and $q$ maximum-separation slacks $y^{(i,j)}_{\Delta r_{\max}}(t)$. Subsequent block-matrix displays label the slack-column zero blocks as $\boldsymbol{0}_{6M \times q}$, $\boldsymbol{0}_{q \times q}$, $\boldsymbol{0}_{1 \times q}$, and $\boldsymbol{0}_{q \times 3M}$ (lines 618–631, 690, 751, 784) and write the augmented state, identity matrix, virtual controls, and Lagrange multipliers in dimension $6M + q$ (lines 745, 769, 808).
- **Note**: Whenever $M \ge 2$, $q = \binom{M}{2} \ge 1$, so $6M + 2q \ne 6M + q$ (for $M = 2$, $q = 1$, giving $6M + 2q = 14 \ne 13 = 6M + q$).
- **Disproof & Formalization**: Proved under standard Lean axioms in `Papers.arxiv_2509_14730.IsoperimetricReformulation.augmentedState_dim_ne_single_slack_dim` and `Papers.arxiv_2509_14730.IsoperimetricReformulation.augmentedState_dim_two_vehicles`. `Papers.arxiv_2509_14730.IsoperimetricReformulation.AugmentedState` and `augmentedJacobianCLM` preserve the $6M + 2q$ product structure of line 555.

## 3. Vehicle Jacobian Row-Block Upper Index (Section 4.2, Lines 643, 653)

- **Compiled source (`main.tex`, lines 643, 653, `arXiv:2509.14730v1`)**:
  Writes $[G_{0|j} \;\cdots\; G_M]$ and $[-G_{0|j} \;\cdots\; -G_M]$ for the row blocks of $\partial |g^{(i,j)}_{\Delta r}|_+^\alpha / \partial \boldsymbol{X}$.
- **Note**: The vehicle index set is $\mathcal{I} = \{0, \ldots, M-1\}$ (line 257), which has $M$ elements indexed $0, \ldots, M-1$ rather than $M + 1$ elements up to $M$ (and $G_l$ is evaluated at continuous time $t$ rather than node index $0|j$).
- **Formalization**: `Papers.arxiv_2509_14730.IsoperimetricReformulation.pairSeparationGradCLM` acts over `i, j : Fin M` ($0 \le i, j \le M - 1$).

## 4. Missing Impulsive Control Term in Reference Propagation (Section 4.3, Lines 789–791)

- **Compiled source (`main.tex`, lines 789–791, `arXiv:2509.14730v1`)**:
  $$\bar{\boldsymbol{X}}^{\mathrm{aug},(i)}_{k+1,k} = \bar{\boldsymbol{X}}^{\mathrm{aug},(i)}_{k|j} + \int_{t_{k|j}}^{t_{k+1|j}} \boldsymbol{F}^{\mathrm{g}}(\boldsymbol{X}^{\mathrm{g}}, t)\,\mathrm{d}t$$
- **Note**: The nonlinear augmented shooting dynamics (lines 688–692) propagate from the post-impulse state $\boldsymbol{X}^{\mathrm{g}}_{k|j} + [\boldsymbol{E}^T, \boldsymbol{0}^T]^T \boldsymbol{U}_{k|j}$, and the linearization defect $\boldsymbol{c}_{k|j}^{(i)}$ (lines 775–786) subtracts $\boldsymbol{\Phi}^{(i)}(t_{k+1|j}, t_{k|j})(\bar{\boldsymbol{X}}^{\mathrm{aug},(i)}_{k|j} + [\boldsymbol{E}^T, \boldsymbol{0}^T]^T \bar{\boldsymbol{U}}^{(i)}_{k|j})$. Omitting the impulsive term $[\boldsymbol{E}^T, \boldsymbol{0}^T]^T \bar{\boldsymbol{U}}^{(i)}_{k|j}$ from $\bar{\boldsymbol{X}}^{\mathrm{aug},(i)}_{k+1,k}$ causes any nonlinearly feasible reference trajectory with nonzero impulse $\boldsymbol{B}\bar{\boldsymbol{u}}_k \ne \boldsymbol{0}$ to fail the linearized shooting equation at zero virtual control $\boldsymbol{\xi}_k = \boldsymbol{0}$.
- **Disproof & Formalization**: Proved under standard Lean axioms in `Papers.arxiv_2509_14730.AugmentedLagrangianSCP.satisfiesLinearizedDynamics_reference_ne_zero_of_omitted_impulse`. With the full post-impulse propagated state `xBarProp`, zero-virtual-control consistency holds in `Papers.arxiv_2509_14730.AugmentedLagrangianSCP.satisfiesLinearizedDynamics_reference_zero`.

## 5. Non-Negativity Claim and Summation Range for the Augmented Lagrangian Penalty (Section 4.3, Lines 802–808)

- **Compiled source (`main.tex`, lines 802–808, `arXiv:2509.14730v1`)**:
  Asserts $P(\cdot) \ge 0$ for
  $$P(\boldsymbol{\xi}_0, \ldots, \boldsymbol{\xi}_{N-1}, \boldsymbol{\lambda}_0^{(i)}, \ldots, \boldsymbol{\lambda}_{N-1}^{(i)}, w^{(i)}) = \sum_{k=1}^{N-1} {\boldsymbol{\lambda}_k^{(i)}}^T \boldsymbol{\xi}_k + \frac{w^{(i)}}{2} \sum_{k=1}^{N-1} \boldsymbol{\xi}_k^T \boldsymbol{\xi}_k$$
  with $\boldsymbol{\lambda}_k^{(i)} \in \mathbb{R}^{6M+q}$ and $w^{(i)} \ge 0$.
- **Note**:
  1. The claim $P(\cdot) \ge 0$ is false for every $K \ge 1$, $n \ge 1$, and $w \ge 0$ whenever $\boldsymbol{\lambda} \ne \boldsymbol{0}$: for $w > 0$, choosing $\boldsymbol{\xi}_k = -w^{-1}\boldsymbol{\lambda}_k$ attains the strict negative minimum $P = -\frac{1}{2w} \sum_k \|\boldsymbol{\lambda}_k\|_2^2 < 0$ (and for $w = 0$ the linear term is unbounded below).
  2. The shooting intervals and virtual controls $\boldsymbol{\xi}_k$ are indexed over $k \in \mathcal{K} \setminus \{N - 1\} = \{0, \ldots, N - 2\}$ (line 759), which comprises $N - 1$ intervals starting at $k = 0$ rather than $k = 1$.
- **Disproof & Formalization**: The falsity of $P(\cdot) \ge 0$ is proved under standard Lean axioms in `Papers.arxiv_2509_14730.AugmentedLagrangianSCP.exists_augmentedPenalty_neg` and concretely at the Table 1 weight $w^{(0)} = 10^2$ in `Papers.arxiv_2509_14730.AugmentedLagrangianSCP.augmentedPenalty_benchmark_neg_witness`. The sharp global lower bound $P(\boldsymbol{\xi}, \boldsymbol{\lambda}, w) \ge -\frac{1}{2w}\sum_k \|\boldsymbol{\lambda}_k\|_2^2$ and its exact attainment are proved in `augmentedPenalty_ge_neg_quad` and `augmentedPenalty_eq_neg_quad_at_minimizer`, with consistent indexing over `Fin (N - 1)`.

## 6. Navigation Velocity Error Label in Table 2 (Section 6, Line 914)

- **Compiled source (`main.tex`, line 914, `arXiv:2509.14730v1`)**:
  Lists `"Navigation position error 3-\sigma_{r,\mathrm{nav}}, cm/s | 1.0"` on the row following `"Navigation position error 3-\sigma_{r,\mathrm{nav}}, km | 0.1"`.
- **Note**: By Equation (43) (line 853) and the units $\mathrm{cm/s}$, the second row corresponds to the navigation velocity error $3\text{-}\sigma_{v,\mathrm{nav}}$.
