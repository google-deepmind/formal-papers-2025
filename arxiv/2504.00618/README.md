# Deep Learning Model Predictive Control for Deep Brain Stimulation in Parkinson's Disease

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sebastian Steffen and Mark Cannon, *"Deep Learning Model Predictive Control for Deep Brain Stimulation in Parkinson's Disease"*, `arXiv:2504.00618v2`.

## Formalization Notes

Four statement discrepancies were identified while formalizing the compiled source manuscript `dcnn_dbs.tex` (`arXiv:2504.00618v2`, 2025-09-07). Each item below cites the exact compiled source location, states the mathematical discrepancy, points to a compiling Lean counterexample on genuine intended-domain objects, and notes the amended formulation.

### 1. Cost summation indexing range in Eq. (8) (`eqn:dcnn_cost`)

- **Source location**: `dcnn_dbs.tex`, lines 192–196 (`eqn:dcnn_cost`) vs lines 166–168, 210, and 218 (`arXiv:2504.00618v2`).
- **Note**: Section III.B defines the `N`-step nominal vectors $\vec{y}^{\,0}_k = [y^0_{k+1}, \dots, y^0_{k+N}]$ and $\vec{u}^{\,0}_k = [u^0_k, \dots, u^0_{k+N-1}]$, and Section III.C quantifies all optimization constraints over $i \in \{0, \dots, N - 1\}$. However, Eq. (8) writes $\sum_{i=0}^{N} \max_{s_{k+i} \in \mathbb{S}_{k+i}} \bigl(Q[y^0_{k+i} + s_{k+i} - \beta_0]^2_{\geq 0} + R u_{k+i}^2\bigr)$, which contains $N + 1$ summands and references an $(N+1)$-st index ($u_{k+N}$ / $s_{k+N}$) outside the $N$-element decision vectors and constraint set. In the same way, `dcnn_dbs.tex:210` writes the output constraint as $y^0_{k+i} + \mathbb{S}_{k+i} \subseteq \mathbb{Y}$ for $i \in \{0, \dots, N - 1\}$, shifting the output index by $-1$ relative to $\vec{y}^{\,0}_k = [y^0_{k+1}, \dots, y^0_{k+N}]$.
- **Counterexample and formalization**:
  - `Dynamics.dcnnCost_printed_vs_repaired_mismatch` ([TubeMpc.lean](Papers/arxiv_2504_00618/TubeMpc.lean)): proves that any $(N + 1)$-term sum over `Fin (N + 1)` strictly differs from the $N$-step sum `Dynamics.dcnnCost` whenever the extra stage cost term `dcnnWorstStageCost Q R β₀ yExtra sMinExtra sMaxExtra uExtra` is nonzero.
  - The repaired objective `Dynamics.dcnnCost` sums over `i : Fin N`, matching the dimension of $\vec{u}_k$, $\vec{\mathbb{S}}_k$, and the constraint range `i ∈ {0, ..., N - 1}`, while `Dynamics.IsDcnnTmpcFeasible` aligns the `N` predicted future output bounds `yMin ≤ y0 i + sMin i ∧ y0 i + sMax i ≤ yMax` cleanly over `i : Fin N`.

### 2. Algorithm 1 stopping-criterion sign (`alg:dcnn_tmpc`)

- **Source location**: `dcnn_dbs.tex`, Algorithm 1 (`alg:dcnn_tmpc`), lines 229–235 (`arXiv:2504.00618v2`).
- **Note**: Line 1 (`line 229`) initializes $j \gets 1$, $\Delta J \gets 10^6$, and $J_0 \gets 10^6$; line 2 (`line 231`) loops `while j <= maxiters and Delta J > Delta J_{min}`; and line 5 (`line 235`) updates $\Delta J \gets J_j - J_{j-1}$. On the first iteration ($j = 1$), any realistic MPC optimal cost satisfies $J_1 < J_0 = 10^6$, giving $\Delta J = J_1 - 10^6 < 0$. Whenever $\Delta J_{\min} \geq 0$, the loop guard $\Delta J > \Delta J_{\min}$ immediately evaluates to `false` at $j = 2$ and exits after a single iteration, even when subsequent iterations yield large further cost reductions.
- **Counterexample and formalization**:
  - `Dynamics.alg1Printed_premature_exit` ([TubeMpc.lean](Papers/arxiv_2504_00618/TubeMpc.lean)): proves that for every `maxIters`, threshold `0 ≤ dJMin`, and first-step cost `J₁ < 10^6`, `¬ alg1PrintedContinue 2 maxIters (alg1PrintedDeltaJ J₁ alg1InitCost) dJMin`.
  - `Dynamics.alg1RepairedDeltaJ` reverses the sign to `JPrev - JCurr`, measuring positive cost decrease; `Dynamics.alg1Repaired_continues_of_descent` verifies continuation whenever `dJMin < JPrev - JCurr` and `j ≤ maxIters`.

### 3. Constant lag inside the ARI autoregressive sum in Eq. (14) (`eq:linear_beta`)

- **Source location**: `dcnn_dbs.tex`, Eq. (14) (`eq:linear_beta`), line 319 (`arXiv:2504.00618v2`).
- **Note**: Eq. (14) is printed as $\Delta \xi_{\beta, k} = \sum_{i=1}^{n_\beta} \theta_i \Delta \xi_{\beta, k-1}$, where the lag index inside the summand is fixed at `k - 1` rather than varying with `i`. For any $n_\beta \geq 2$, the sum collapses to $\bigl(\sum_{i=1}^{n_\beta} \theta_i\bigr)\Delta \xi_{\beta, k-1}$, rendering individual parameters $(\theta_1, \dots, \theta_{n_\beta})$ non-identifiable from any data sequence and contradicting the state-space companion matrix $A_\beta(\theta)$ in Eq. (15).
- **Counterexample and formalization**:
  - `Dynamics.ariPrinted_unidentifiable_counterexample` and `Dynamics.ariPrinted_unidentifiable_fin2` ([StimulationAndBaselines.lean](Papers/arxiv_2504_00618/StimulationAndBaselines.lean)): construct distinct parameter vectors $\theta_1 \neq \theta_2$ for every $n_\beta \geq 2$ whose `ariPrintedIncrement` values agree identically for all past increment trajectories.
  - `Dynamics.ariRepairedIncrement` uses the lag `k - i` (`pastInc i`), is injective on linearly independent histories (`Dynamics.ariRepairedIncrement_inj_right`), and matches row transitions of `Dynamics.ariStateMatrix` (`Dynamics.ariStateMatrix_mulVec_cons`).

### 4. Output matrix sign reversal in Eq. (15) (`eqn:ss`)

- **Source location**: `dcnn_dbs.tex`, Eq. (15) (`eqn:ss`), lines 332–334 (`arXiv:2504.00618v2`), together with lines 246–260 and 317.
- **Note**: Section IV defines the log-transformed biomarker output as $\xi_k = \ln(y_k) = \xi_{\beta, k} - \xi_{\eta, k}$ (`line 317`), where the second state component of $x_c(t)$ in Eq. (11) is $\eta(t) = [0 \;\; 1]\,x_c(t) = \xi_{\eta, k}$ (Eqs. (11), (15): positive gains $g > 0$ and nonnegative ZOH entries give $\xi_{\eta} \ge 0$ for stimulation $u > 0$, attenuating $y_k = y_{\beta, k} e^{-\eta_k}$). However, Eq. (15) (`lines 332–334`) prints the output vector as $C = [0 \;\; 1 \;\; {-1} \;\; \mathbf{0}_{1 \times n_\beta}]$, which computes $\xi_{\eta, k} - \xi_{\beta, k} = -\xi_k$. This sign reversal flips the effect of DBS stimulation so that positive stimulation increases rather than decreases the modeled biomarker output.
- **Counterexample and formalization**:
  - `Dynamics.linearMpc_printedC_sign_reversal_counterexample` ([StimulationAndBaselines.lean](Papers/arxiv_2504_00618/StimulationAndBaselines.lean)): exhibits a positive ZOH stimulation trajectory (`0 < u₀`, `0 < g`, `0 < τ₁`, `0 < τ₂`) where the one-step output of `linearMpcPrintedC` strictly increases under stimulation and equals `-Real.log (betaResponse ...)`, contradicting attenuation (`betaResponse < yBeta`).
  - `Dynamics.linearMpcRepairedC` uses `[0, -1, 1, 0_{1×n_β}]`, and `Dynamics.dotProduct_linearMpcRepairedC_log_betaResponse` proves exact agreement with `Real.log (betaResponse yBeta (stimReadout xη))`.

## Source & Attribution

- **Title**: Deep Learning Model Predictive Control for Deep Brain Stimulation in Parkinson's Disease
- **Authors**: Sebastian Steffen, Mark Cannon
- **Copyright**: Copyright © 2025 Sebastian Steffen and Mark Cannon (retained by the authors under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2504.00618v2](https://arxiv.org/abs/2504.00618v2) (`arXiv:2504.00618v2`, 2025-09-07; `dcnn_dbs.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The underlying preprint and this formalization are provided as-is without warranties of any kind (see Section 5 of the [CC BY 4.0 legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modification / Adaptation Notice**: The Lean 4 source files in `Papers/arxiv-2504.00618.lean` and `Papers/arxiv-2504.00618/` together with `README.md` are an AI-generated Lean 4 formalization adapted from the original preprint, translating its definitions, theorems, and mathematical arguments into machine-checked form and recording four formalization notes in `## Formalization Notes`. No endorsement by or affiliation with the original authors is implied.

## Scope

- **Formalized mathematical content**: All mathematical models, equations, and analytical claims from Sections II, III, and IV of `arXiv:2504.00618v2` are formalized, including continuous-time CLDBS dynamics and `C^2` difference-of-convex / ICNN approximation, forward-mode ReLU FICNN subgradient and Fréchet Jacobian calculus, difference-of-ICNN tube linearization bounds, convexity and compactness of the Tube MPC feasible set, optimal solution existence and control uniqueness (`R > 0`), Algorithm 1 inner-loop recursive feasibility and monotone cost descent, the synthetic beta-band response and exact ZOH second-order stimulation dynamics, bounded random-walk parameter constraints, on-off and saturated PI baselines, and existence/uniqueness of the linear MPC optimizer.
- **Out-of-scope empirical components**: Patient LFP recordings, Butterworth/wavelet signal processing, TensorFlow/Keras training trajectories, and numerical `cvxpy`/MOSEK benchmark runs from Sections IV-A–IV-C (`Figs. 1–6`) are empirical computational experiments outside deductive formalization scope.

## Section-to-Module Mapping

| Source Section / Label (`dcnn_dbs.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. II (`eq:cont_time_system`, `eqn:cost_fn`, `eqn:positive_cost`) | [ProblemFormulation.lean](Papers/arxiv_2504_00618/ProblemFormulation.lean) | `Dynamics.stimInputProduct`, `Dynamics.IsContSystemSol`, `Dynamics.IsContAdmissibleControl`, `Dynamics.abs_sub_le_of_isContAdmissibleControl`, `Dynamics.exists_dc_decomp_pi_of_contDiffOn_isCompact`, `Dynamics.icnnPairOfRidgeNet`, `Dynamics.exists_icnnPair_approx_of_contDiffOn_isCompact`, `Dynamics.excessActivity`, `Dynamics.contCostIndex` |
| Sec. III.A (`eq:nn_dynamics`) | [Defs.lean](Papers/arxiv_2504_00618/Defs.lean) | `Dynamics.IcnnPair`, `Dynamics.IcnnPair.IsConvex`, `Dynamics.IcnnPair.evalPos`, `Dynamics.IcnnPair.evalNeg`, `Dynamics.IcnnPair.eval`, `Dynamics.IcnnPair.IsSmoothAt`, `Dynamics.pastState`, `Dynamics.historyWindow`, `Dynamics.horizonSlice`, `Dynamics.predictorInput`, `Dynamics.multiStepPredict` |
| Sec. III.B (ICNN partial Jacobians) | [IcnnCalculus.lean](Papers/arxiv_2504_00618/IcnnCalculus.lean) | `Optimization.reluSlope`, `Optimization.relu_subgrad_le`, `Optimization.Ficnn.reluHiddenJac`, `Optimization.Ficnn.reluOutJac`, `Optimization.Ficnn.evalScalar_subgrad_le`, `Optimization.Ficnn.hasFDerivAt_evalScalar_relu`, `Dynamics.IcnnPair.posControlGrad`, `Dynamics.IcnnPair.negControlGrad`, `Dynamics.IcnnPair.evalPos_control_subgrad_le`, `Dynamics.IcnnPair.evalNeg_control_subgrad_le`, `Dynamics.IcnnPair.hasFDerivAt_eval_control` |
| Sec. III.B–C (`eq:upper_bound`, `eq:lower_bound`, `eqn:dcnn_cost`, `eq:optimal_u`, `alg:dcnn_tmpc`) | [TubeMpc.lean](Papers/arxiv_2504_00618/TubeMpc.lean) | `Dynamics.tubeUpperRhs`, `Dynamics.tubeLowerRhs`, `Dynamics.IsTubeBounds`, `Dynamics.mem_tube_of_isTubeBounds`, `Dynamics.convex_isTubeBounds`, `Dynamics.dcnnWorstStageCost`, `Dynamics.dcnnWorstStageCost_eq_at_sMax`, `Dynamics.dcnnCost`, `Dynamics.IsDcnnTmpcFeasible`, `Dynamics.isCompact_dcnnTmpcFeasible`, `Dynamics.exists_dcnnTmpc_optimal`, `Dynamics.unique_u_of_isMinOn_dcnnTmpc`, `Dynamics.dcnnNomUpdate`, `Dynamics.alg1_update_feasible`, `Dynamics.alg1_update_cost_le` |
| Sec. IV (`eq:beta_response`, `eqn:stim_dynamics`, `ssec:stim_train`, `eqn:onoff`, `eqn:pid`, `eq:linear_beta`, `eqn:ss`, Eq. (16)) | [StimulationAndBaselines.lean](Papers/arxiv_2504_00618/StimulationAndBaselines.lean) | `Dynamics.betaResponse`, `Dynamics.stimDriftMat`, `Dynamics.stimInputVec`, `Dynamics.stimReadout`, `Dynamics.IsBoundedParamWalk`, `Dynamics.stimZohA`, `Dynamics.stimZohB`, `Dynamics.hasDerivAt_stimZohTrajectory`, `Dynamics.onOffStep`, `Dynamics.piSaturatedStep`, `Dynamics.ariPrintedIncrement`, `Dynamics.ariRepairedIncrement`, `Dynamics.ariStateMatrix`, `Dynamics.linearMpcA`, `Dynamics.linearMpcB`, `Dynamics.linearMpcRepairedC`, `Dynamics.IsRateBoxAdmissible`, `Dynamics.linearMpcCost`, `Dynamics.existsUnique_linearMpc_optimal` |
| Umbrella re-export | [`Papers.arxiv_2504_00618`](Papers/arxiv_2504_00618/) | Re-exports all five modules cleanly |

## Concrete Non-Degenerate Intended-Domain Witnesses

Every main mathematical hypothesis bundle is constructively inhabited on concrete non-degenerate instances with verified nontriviality and numerical guarantees:

- `Dynamics.exists_icnnPair_convex_nontrivial` and `Dynamics.exists_multiStep_icnnPair_family_fin2` ([Defs.lean](Papers/arxiv_2504_00618/Defs.lean)): non-affine 2-step `IcnnPair` family satisfying `IsConvex` and distinguishing inputs.
- `Dynamics.exists_icnnPair_smooth_and_kink_subgrad_witness` ([IcnnCalculus.lean](Papers/arxiv_2504_00618/IcnnCalculus.lean)): witness exhibiting both exact `HasFDerivAt` at a smooth operating point `(1, 1)` (with nonzero `posControlGrad` and `negControlGrad`) and validity of the global convex subgradient bound at a ReLU kink `(1, 1 / 2)` where `¬ IsSmoothAt`.
- `Dynamics.exists_cont_system_and_dc_icnn_witness` ([ProblemFormulation.lean](Papers/arxiv_2504_00618/ProblemFormulation.lean)): nontrivial continuous-time stimulation trajectory solving a genuine quadratic/exponential `IsContSystemSol` under `IsContAdmissibleControl`, paired with an explicit `C^2` DC decomposition and uniform `IcnnPair` approximation.
- `Dynamics.exists_dcnnTmpc_fin2_witness` ([TubeMpc.lean](Papers/arxiv_2504_00618/TubeMpc.lean)): 2-step convex Tube MPC problem satisfying `IsTubeBounds`, `IsDcnnTmpcFeasible`, existence (`exists_dcnnTmpc_optimal`) and uniqueness (`unique_u_of_isMinOn_dcnnTmpc`) of a strictly nonzero optimal DBS stimulation sequence `xStar.1 ≠ 0`, robust output containment across all `w ∈ ∏ i, [wMin i, wMax i]`, and Algorithm 1 recursive feasibility and cost descent.
- `Dynamics.exists_nonconst_boundedParamWalk_avgTau1` and `Dynamics.exists_nontrivial_linearMpc_feasible_pair` ([StimulationAndBaselines.lean](Papers/arxiv_2504_00618/StimulationAndBaselines.lean)): nonconstant bounded patient parameter walk and strictly positive-rate-constrained 2-step linear MPC optimization problem with unique optimizer.

## Statement Notes & Discrepancies

Four typographical / indexing discrepancies in the printed equations of `arXiv:2504.00618v2` (`dcnn_dbs.tex`) are documented alongside compiling Lean counterexamples and amended formulations in `## Formalization Notes`.
