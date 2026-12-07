# Cooperative Missile Guidance Design Using Distributed Nonlinear Dynamic Inversion (`arXiv:2509.18022v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical model, Distributed Nonlinear Dynamic
Inversion (DNDI) consensus tracking protocol, planar missile engagement dynamics, and cooperative
salvo guidance design from Sabyasachi Mondal, Bhaskar Biswas, and Venkatraman Renganathan,
*Cooperative missile guidance design using Distributed Nonlinear Dynamic Inversion*
(`arXiv:2509.18022v1`).

## Formalization Notes

Two transcription discrepancies in Section 5 of `arXiv:2509.18022v1` (the $+ u_{i_1}$ sign printed
in `\eqref{dyn5}` versus $- u_{i_1}$ in `\eqref{ss2}`, and the duplicated control terms inside the
displayed drift vector $f(X_i)$) are documented with compiling counterexamples on physically valid
engagement trajectories and sharp amended statements in [Formalization Notes](#formalization-notes).

All notes below refer to the compiled LaTeX source `main.tex` of
Sabyasachi Mondal, Bhaskar Biswas, and Venkatraman Renganathan, *Cooperative missile guidance
design using Distributed Nonlinear Dynamic Inversion*, `arXiv:2509.18022v1` (2025-09-22).

### 1. Range-Acceleration Control Sign in Equation `(19)` (`\eqref{dyn5}`, Section 5, line 435)

- **Source location**: `main.tex`, Section 5, line 435
  (Equation `(19)`), together with lines 430–438 (`\eqref{dyn1}`–`\eqref{dyn2}` and
  the rotated acceleration definition) and line 456 (Equation `(23)`, `\eqref{ss2}`).
- **Note**: Differentiating the polar range rate equation
  $\dot{r}_i = -V_i \cos \phi_i$ (`\eqref{dyn1}`, where $\phi_i = \gamma_i - \lambda_i$) along the
  missile equations of motion $\dot{V}_i = a_{t_i}$ (`\eqref{dyn3}`) and
  $\dot{\gamma}_i = a_{n_i} / V_i$ (`\eqref{dyn4}`) with
  $u_{i_1} = \cos \phi_i \, a_{t_i} - \sin \phi_i \, a_{n_i}$ yields
  $$\ddot{r}_i = -\dot{V}_i \cos \phi_i + V_i \sin \phi_i \, (\dot{\gamma}_i - \dot{\lambda}_i) = r_i \dot{\lambda}_i^2 - u_{i_1}.$$
  Equation `\eqref{dyn5}` on line 435 prints $+ u_{i_1}$ instead of $- u_{i_1}$, whereas the
  immediately following state-space equation `\eqref{ss2}` on line 456
  ($\dot{x}_{i_2} = x_{i_1} x_{i_4}^2 - u_{i_1}$), the input matrix $g(X_i)$ on line 473, and the
  time-to-go derivative `\eqref{tgod}` on line 491 all use the consistent sign $- u_{i_1}$.
- **Counterexample on physically valid engagement trajectories**:
  `Papers.arxiv_2509_18022.counterexample_literal_dyn5`
  (`Papers/arxiv_2509_18022/EngagementDynamics.lean`) exhibits a smooth approaching trajectory on
  $[0, 10]$ toward the paper's stationary target $(0, 2000)$ with $V(t) = 100 + t > 0$,
  $\gamma(t) = \lambda(t) = \pi / 2$, $a_t(t) = 1$, $a_n(t) = 0$,
  $r(t) = 2000 - 100 t - t^2 / 2 > 0$, $\dot{r}(t) = -(100 + t) < 0$, and $t_{go}(t) > 0$,
  satisfying all planar missile and polar engagement hypotheses while $\ddot{r}(t) = -1 =
  r \dot{\lambda}^2 - u_1 \neq 1 = r \dot{\lambda}^2 + u_1$.
- **Formalized statement**:
  `Papers.arxiv_2509_18022.hasDerivAt_rangeRate_and_losRate_engagement`
  (`Papers/arxiv_2509_18022/EngagementDynamics.lean`) proves the exact second-order range and
  line-of-sight dynamics $\ddot{r} = r \dot{\lambda}^2 - u_1$ and
  $\ddot{\lambda} = -(2 \dot{r} \dot{\lambda}) / r - u_2 / r$.

### 2. Duplicated Control Terms in the Displayed Drift Vector $f(X_i)$ (Equation `(26)`, Section 5, lines 460–477)

- **Source location**: `main.tex`, Section 5, lines 460–477
  (Equations `(26)`–`(27)`, immediately following `\eqref{ss1}`–`\eqref{ss4}`).
- **Note**: Line 460 writes `\eqref{ss1}`–`\eqref{ss4}` in control-affine form
  $\dot{X}_i = f(X_i) + g(X_i) U_i$ with $g(X_i)_{2,1} = -1$ and $g(X_i)_{4,2} = -1 / x_{i_1}$
  (lines 471–476), while lines 462–467 also retain $- u_{i_1}$ and $- u_{i_2} / x_{i_1}$ inside
  the displayed drift column vector $f(X_i)$. Forming $f_{\mathrm{printed}}(X_i) + g(X_i) U_i$
  therefore counts the control inputs twice ($- 2 u_{i_1}$ and $- 2 u_{i_2} / x_{i_1}$),
  disagreeing with `\eqref{ss2}`, `\eqref{ss4}`, and `\eqref{tgod}` whenever $x_{i_1} \neq 0$ and
  $U_i \neq 0$.
- **Counterexamples**:
  `Papers.arxiv_2509_18022.engagementDriftLiteral_add_input_ne` proves that for every state
  with $x_{i_1} \neq 0$ and every nonzero control $U_i \neq 0$,
  `engagementDriftLiteral X U + engagementInputMatrix X *ᵥ U ≠ engagementDrift X + engagementInputMatrix X *ᵥ U`,
  and `Papers.arxiv_2509_18022.counterexample_literal_drift`
  (`Papers/arxiv_2509_18022/EngagementDynamics.lean`) instantiates this at the concrete approaching
  state $X = (2000, -100, \pi / 2, 0)$ ($x_1 > 0$, $x_2 < 0$, $t_{go} = 20 > 0$) and control
  $U = (1, 0)$, where the literal sum gives $-2$ instead of $-1$ in the second component.
- **Amended definition and theorem**:
  `Papers.arxiv_2509_18022.engagementDrift` defines the state-only drift vector
  $[x_{i_2},\; x_{i_1} x_{i_4}^2,\; x_{i_4},\; -2 x_{i_2} x_{i_4} / x_{i_1}]^T$, and
  `Papers.arxiv_2509_18022.engagement_stateSpace_eq` verifies that
  `engagementDrift X + engagementInputMatrix X *ᵥ U` reproduces `\eqref{ss1}`–`\eqref{ss4}` and
  `\eqref{tgod}`.

### Minor Typographical Notes (Handled Quietly in Formalization)

- In `\eqref{err_dyn1}` (Section 4, line 418), $\bar{a} \dot{\mathbf{Y}}$ omits the agent subscript
  $i$ present in lines 404, 412, 413, and 421 ($\bar{a}_i \dot{\mathbf{Y}}$).
- In the rotated control display (Section 5, line 450), the normal acceleration entry is printed as
  $u_{n_i}$ rather than $a_{n_i}$ (defined on line 438).
- The LaTeX label `\label{y}` appears on both line 341 (leader output) and line 479 (missile
  output).

## Source & Attribution

- **Title**: *Cooperative missile guidance design using Distributed Nonlinear Dynamic Inversion*
- **Authors**: Sabyasachi Mondal, Bhaskar Biswas, and Venkatraman Renganathan (Cranfield
  University, UK)
- **Source**: https://arxiv.org/abs/2509.18022 (`arXiv:2509.18022v1`, submitted 2025-09-22,
  `math.OC`)
- **Copyright**: Copyright © 2025 Sabyasachi Mondal, Bhaskar Biswas, and Venkatraman Renganathan
  (retained under the source paper license)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 of `CC BY 4.0`, the original work is
  provided "as-is" and without warranties of any kind (see
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2509_18022.lean` and
  `Papers/arxiv_2509_18022/*.lean` together with `README.md` constitute an
  AI-generated formalization adapted from `arXiv:2509.18022v1` by translating its mathematical
  definitions, derivations, and guidance laws into machine-checked Lean 4 definitions and proofs.
  No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope & Module Structure

All declarations live strictly inside `namespace Papers.arxiv_2509_18022` and are exported via
the umbrella module [`Papers/arxiv_2509_18022.lean`](Papers/arxiv_2509_18022/)
(`'Papers.arxiv_2509_18022'`).

- **Simulation section disclosure**: Section 6 (`main.tex`, lines 702–728) describes numerical
  simulation plots (`figs/traj.eps`, `figs/tgo.eps`, `figs/r.eps`, `figs/lamdot.eps`, which are not
  included in the arXiv source archive) for a salvo engagement against a stationary target at
  `(0, 2000)`. Rather than reproducing external numerical plots, [`GuidanceDesign.lean`](Papers/arxiv_2509_18022/GuidanceDesign.lean)
  and [`SalvoWitnesses.lean`](Papers/arxiv_2509_18022/SalvoWitnesses.lean) prove the analytical collision-course salvo
  interception theorems (for general negative time-to-go slope `δ < 0` and nominal slope `δ = -1`)
  alongside explicit multi-missile closed-loop trajectories targeting `(0, 2000)` over a sparse
  connected graph with nonzero initial time-to-go disagreement.

| Module | Compiled source sections (`main.tex`) | Key Lean declarations (`Papers.arxiv_2509_18022.*`) |
|:--- |:--- |:--- |
| [`WeightedGraph.lean`](Papers/arxiv_2509_18022/WeightedGraph.lean) | Section 2.1–2.2 (lines 175–192) | `AchievesConsensusTracking`, `IsUndirectedWeightedAdj`, `supportGraph`, `weightedDegree`, `weightedDegMatrix`, `weightedLaplacian`, `pinnedLaplacian`, `posDef_pinnedLaplacian`, `isUnit_pinnedLaplacian`, `posDef_pinnedLaplacian_kronecker_one` |
| [`ConsensusTracking.lean`](Papers/arxiv_2509_18022/ConsensusTracking.lean) | Section 4 (lines 377–425) | `outputDrift`, `outputInputMatrix`, `hasDerivAt_controlAffine_output`, `scalarConsensusError`, `kroneckerScalarId`, `kroneckerRowId`, `consensusTrackingError`, `hasDerivAt_consensusTrackingError`, `dndiControl`, `dndiControl_iff_error_algebraic`, `hasDerivAt_consensusTrackingError_of_dndiControl`, `networkDndiOutputDeriv`, `networkDndiControl`, `existsUnique_network_dndiControl` |
| [`ConsensusConvergence.lean`](Papers/arxiv_2509_18022/ConsensusConvergence.lean) | Section 2.1 & Section 4 (`\eqref{ly4}`, `\eqref{cont_cons_di}`) | `eq_exp_neg_smul_mulVec_of_hasDerivAt_on_Icc`, `eq_exp_neg_smul_mulVec_of_hasDerivAt`, `dotProduct_self_le_exp_of_hasDerivAt_on_Icc`, `exists_pos_coercive_of_posDef`, `achievesConsensusTracking_of_tendsto_consensusTrackingError`, `achievesConsensusTracking_of_isHurwitzStable`, `achievesConsensusTracking_of_coercive`, `achievesConsensusTracking_of_posDef`, `three_agent_global_dndi_consensus_witness` |
| [`EngagementDynamics.lean`](Papers/arxiv_2509_18022/EngagementDynamics.lean) | Section 3 (`\eqref{dyn3}`–`\eqref{kin2}`) & Section 5 (`\eqref{dyn1}`–`\eqref{ss4}`, lines 427–477) | `IsMissileTrajectoryAt`, `IsPolarEngagementAt`, `polar_engagement_kinematics`, `cartesian_kinematics_of_polar_engagement`, `engagementControlRot`, `hasDerivAt_rangeRate_and_losRate_engagement`, `counterexample_literal_dyn5`, `engagementDrift`, `engagementInputMatrix`, `engagement_stateSpace_eq`, `engagementDriftLiteral_add_input_ne`, `counterexample_literal_drift` |
| [`OutputGeometry.lean`](Papers/arxiv_2509_18022/OutputGeometry.lean) | Section 3 (`\eqref{yi}`) & Section 5 (`\eqref{y}`, `\eqref{tgo}`, `\eqref{tgod}`, lines 478–492) | `engagementTimeToGo`, `engagementOutput`, `engagementOutputJacobian`, `hasFDerivAt_engagementOutput`, `engagementOutputDrift`, `engagementOutputInputMatrix`, `isUnit_engagementOutputInputMatrix`, `inv_engagementOutputInputMatrix`, `hasDerivAt_engagementOutput`, `hasDerivAt_engagementTimeToGo` |
| [`GuidanceDesign.lean`](Papers/arxiv_2509_18022/GuidanceDesign.lean) | Section 3 (`\eqref{y}` & objectives, lines 340–352), Section 5 (lines 493–500), & Section 6 (lines 702–728) | `initialMeanTimeToGo`, `virtualLeaderOutputGeneral`, `virtualLeaderOutput`, `nominalInterceptTime`, `missileDndiRotatedControl`, `missileDndiBodyAccel`, `existsUnique_fleet_missileDndiControl`, `hasDerivAt_missile_consensusTrackingError`, `missile_salvo_synchronization_bounds_on_Icc`, `salvo_interception_of_affine_timeToGo_and_zero_losRate`, `salvo_interception_of_nominal_timeToGo_and_zero_losRate` |
| [`SalvoWitnesses.lean`](Papers/arxiv_2509_18022/SalvoWitnesses.lean) | Section 6 (lines 702–728) | `three_missile_closedLoop_salvo_witness`, `three_missile_salvo_interception_witness`, `three_missile_affine_slope_salvo_interception_witness` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2509_18022'
```
