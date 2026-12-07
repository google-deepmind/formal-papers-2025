# Distributionally Robust Optimization for Aerial Multi-access Edge Computing via Cooperation of UAVs and HAPs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2506.01972v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record the mathematical discrepancies, implicit domain guards, and minor typographical adjustments in the compiled text of `arXiv:2506.01972v1` (`final.tex` and `appendix.tex`) under its standing assumptions, together with formalized counterexamples and adjusted formulations inside `namespace Papers.arxiv_2506_01972`.

1. **Section III-C (`final.tex`, line 234): Omitted assignment factor in per-UAV total energy**
   - **Compiled claim**: Equation (22) at line 234 writes the remaining energy consumption of UAV $n$ as
     $$E_n^{\mathrm{total}} = \sum_{m=1}^{M} E_{m,n}^h + \sum_{m=1}^{M} E_m^{cu}, \quad \forall n \in \mathcal{N},$$
     where $E_m^{cu} = \sum_{k=1}^{N}(\delta_m^k - \lambda_m^k)\varepsilon_k c_m L_m f_m^2$ (Eq. (16), line 203). In contrast, the penalty term $h_{n,2}(\boldsymbol{\lambda})$ in Section IV-D (line 438) writes the second sum with the assignment indicator $(\delta_m^n - \lambda_m^n)$ included: $\sum_{m=1}^M (\delta_m^n - \lambda_m^n) E_m^{cu}$.
   - **Issue**: Without the projection factor $(\delta_m^n - \lambda_m^n)$ on $E_m^{cu}$, every UAV $n$ is charged for tasks computed locally on other UAVs, and summing $E_n^{\mathrm{total}}$ across $n \in \{1, \dots, N\}$ overcounts the total UAV computation energy by a factor of $N$ (`sum_uavTotalEnergy_eq` in `Papers/arxiv_2506_01972/SystemModel.lean`).
   - **Counterexample & repair (`Papers/arxiv_2506_01972/SystemModel.lean`)**:
     - Counterexample: `exists_uavTotalEnergy_ne_uavProjectedEnergy` gives an $M = 2, N = 2$ instance satisfying binary connection/offloading integrality, single-UAV assignment, flow conservation, and strictly positive physical parameters where `uavTotalEnergy ... 1 ≠ uavProjectedEnergy ... 1` and $\sum_n E_n^{\mathrm{projected}} < \sum_n E_n^{\mathrm{total}}$.
     - Repair: `uavProjectedEnergy` includes the projection factor $(\delta_m^n - \lambda_m^n)$ matching $h_{n,2}(\boldsymbol{\lambda})$ at line 438 and restores exact UAV energy conservation (`sum_uavProjectedEnergy_eq`).

2. **Section IV-B (`final.tex`, lines 327–328): Unconditional equivalence stated between worst-case CVaR and DRCC**
   - **Compiled claim**: Lines 327–328 (Eq. (29)) state the bidirectional equivalence
     $$\sup_{\mathbb{P} \in \mathcal{P}} \mathbb{P}\text{-}\mathrm{CVaR}_\alpha(\phi(\xi)) \le 0 \iff \inf_{\mathbb{P} \in \mathcal{P}} \mathbb{P}\{\phi(\xi) \le 0\} \ge \alpha$$
     prior to specializing the loss function $\phi$ to the affine form $\phi(\xi) = \Theta \xi + \theta^0$ in Lemma 1.
   - **Issue**: Only the forward conservative implication ($\Rightarrow$) holds for general integrable loss functions $\phi$ (`drcc_of_worstCaseCvar_nonpos`). Because CVaR measures the conditional expectation of positive tail losses beyond the $(1-\alpha)$-quantile while the chance constraint only tests the event $\{\phi(\xi) \le 0\}$, a nonlinear loss can satisfy $\inf_{\mathbb{P} \in \mathcal{P}} \mathbb{P}\{\phi(\xi) \le 0\} \ge \alpha$ with strictly positive worst-case CVaR.
   - **Counterexample & repair (`Papers/arxiv_2506_01972/DrccCvar.lean`, `Papers/arxiv_2506_01972/CvarSocp.lean`)**:
     - Counterexample: `exists_drcc_true_worstCaseCvar_pos_nonlinear` constructs $\mu = 0$, $\sigma = 1$, $\alpha = 1/2$, and convex loss $\phi(\xi) = \max(\xi - 2, 0)$ where Cantelli's inequality ensures $\mathbb{P}\{\phi(\xi) \le 0\} \ge 4/5 \ge 1/2$ for all $\mathbb{P} \in \mathcal{P}(0, 1)$, whereas the two-point distribution `bernoulliMeasure (5/2) (-2/5) (4/29) ∈ momentAmbiguitySet 0 1` achieves $\mathrm{CVaR}_{1/2}(\phi(\xi)) \ge 4/29 > 0$.
     - Repair: `drcc_of_worstCaseCvar_nonpos` proves the unconditional forward implication ($\Rightarrow$), and `worstCaseCvar_affine_nonpos_iff_drcc` proves the exact equivalence ($\Leftrightarrow$) when $\phi(\xi) = \Theta \xi + \theta^0$ is affine over `momentAmbiguitySet μ σ` and $0 < \alpha < 1$.

3. **Explicit domain guards, strict-slack attainment, and minor typographical adjustments**
   - **Safety factor domain in Lemma 1 (`final.tex`, lines 333–348; `Papers/arxiv_2506_01972/CvarSocp.lean`)**: Lemma 1 states the SOCP reformulation using the safety factor $\alpha$ from line 320 without repeating $0 < \alpha < 1$ inside the lemma statement; `lemma1_worstCaseCvar_eq_cvarSocpInf`, `cvarSocpInf_eq_closedForm`, `worstCaseCvar_eq_closedForm`, and `worstCaseCvar_affine_nonpos_iff_drcc` explicitly require `0 < α` and `α < 1` so $(1 - \alpha)^{-1}$ and $\sqrt{\alpha / (1 - \alpha)}$ remain on their non-totalized domains.
   - **Physical-validity guards in delay constraints (`final.tex`, Eq. (24a), line 247; `Papers/arxiv_2506_01972/SystemModel.lean`, `Papers/arxiv_2506_01972/TaylorMisocp.lean`, `Papers/arxiv_2506_01972/PrimalDecomp.lean`)**: `IsTaskDelayEvent` explicitly guards $0 < 1 + p_u(\bar{g}_m^u + \Delta_m)/(n_0 B_u)$, $0 < r_m^u$, $\lambda_m^n \neq 0 \implies 0 < r_n^h$, and $0 < f_m$ to prevent division-by-zero and non-positive logarithm totalization artifacts (`not_isTaskChanceFeasible_of_freq_nonpos`), while `pos_freq_of_isMisocpDelayFeasible` recovers $0 < f_m$ from `IsMisocpDelayFeasible` when $0 \le \alpha_m < 1$, $0 \le f_m$, and $0 < c_m L_m$. Likewise, `p2OptimalValue_eq_sInf_p3OptimalValue` restricts the inner infimum to offloading matrices admitting a **P3**-feasible allocation to avoid totalized `sInf ∅ = 0` values.
   - **Strict SOCP slack vs. non-strict infimum (`final.tex`, Eq. (36), lines 383–394; `Papers/arxiv_2506_01972/CvarSocp.lean`, `Papers/arxiv_2506_01972/BwoaPenalty.lean`)**: Because Lemma 1 enforces the strict linear inequality $0 < e - \theta^0 + \beta + q - \Theta \mu - z$, witnessing a feasible tuple with `cvarSocpObj ≤ 0` (`IsMisocpDelayFeasible`) is equivalent to strictly negative closed-form worst-case CVaR (`exists_socpFeasible_nonpos_iff_closedForm_lt_zero`), whereas the non-strict penalty constraint `violSocpLinear ≤ 0` (`h_{m,7} ≤ 0`) allows the boundary `violSocpLinear = 0` (`exists_bwoaPenaltySum_eq_zero_not_isP4Feasible`).
   - **Appendix A and Section IV-D / Table I typographical cleanups (`appendix.tex`, lines 79, 88; `final.tex`, lines 438–439, 561; `Papers/arxiv_2506_01972/CvarSocp.lean`, `Papers/arxiv_2506_01972/BwoaPenalty.lean`, `Papers/arxiv_2506_01972/Table1Witness.lean`)**:
     - Appendix A (`appendix.tex`, lines 79 and 88) misprints $\Theta$ in place of $\theta^0$ (consistent with lines 53, 59, 64, 69, 94, and 103 and `final.tex` lines 338 and 386); `CvarSocp.lean` uses `θ0`.
     - Section IV-D (`final.tex`, line 438) prints $\lambda_m^n E_m^h$ in $h_{n,2}(\boldsymbol{\lambda})$ for $\lambda_m^n E_{m,n}^h$ (where $\lambda_m^n$ is redundant on binary $\lambda_m^n \in \{0,1\}$), and line 439 writes $h_3(\boldsymbol{\lambda}) = \sum_{n=1}^N \sum_{m=1}^M \lambda_m^n E_m^{ch} - E_h^{\max}$, which agrees with `violHapEnergy = hapTotalEnergy - E_max_h` (matching constraint (24d) of **P4**) on binary flow-conserved matrices under single-UAV assignment (`violUavEnergy_eq_literal_h2`, `violHapEnergy_eq_literal_h3`).
     - Table I (`final.tex`, line 561) prints $g_m^h = 42\text{ dB}$ as a subscript typo for the UAV-to-HAP antenna gain $g_n^h$ defined in Eq. (12) (`final.tex`, line 183); `Table1Witness.lean` uses `g_nh`.

## Source & Attribution

- **Title**: *Distributionally Robust Optimization for Aerial Multi-access Edge Computing via Cooperation of UAVs and HAPs*
- **Author(s)**: Ziye Jia, Can Cui, Chao Dong, Qihui Wu, Zhuang Ling, Dusit Niyato, Zhu Han
- **Copyright**: Copyright © 2025 Ziye Jia, Can Cui, Chao Dong, Qihui Wu, Zhuang Ling, Dusit Niyato, Zhu Han (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.01972 (`arXiv:2506.01972v1`); DOI: https://doi.org/10.1109/TMC.2025.3571023; arXiv cs.DC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

This directory formalizes the mathematical model, distributionally robust chance-constrained (DRCC)
and Conditional Value-at-Risk (CVaR) second-order cone programming (SOCP) duality (**Lemma 1**),
first-order Taylor delay linearization, mixed-integer SOCP (MISOCP) primal decomposition, and
algorithmic optimization structures of `arXiv:2506.01972v1` inside
`namespace Papers.arxiv_2506_01972` under standard Lean axioms. Empirical simulation plots in
Section V (Figs. 2–10) are numerical evaluations rather than mathematical theorems; the Table I
physical parameter configuration is verified by a multi-user, non-Dirac joint inhabitation witness.
Discrepancies, explicit domain guards, and minor typographical adjustments relative to the compiled
manuscript are documented with formalized counterexamples and adjusted formulations in
`## Formalization Notes`.

1. **Aerial MEC Geometry, Indicators, and Channels (`Papers/arxiv_2506_01972/ChannelModel.lean`, Sections III-A–III-B)**:
   - 3D Euclidean geometry for $M$ ground users (GUs), $N$ unmanned aerial vehicles (UAVs) at fixed
     altitudes $z_n$, and a high altitude platform (HAP) at $\varpi_h \in \mathbb{R}^3$
     (`guUavDist`, `uavHapDist`).
   - Binary connection and offloading matrices $\boldsymbol{\delta}, \boldsymbol{\lambda} \in \{0, 1\}^{M \times N}$
     (`IsBinaryMatrix`, `IsSingleUavAssigned`, `IsFlowConserved`, `IsHapCapacityFeasible`) and
     orthogonality identities (`sub_mul_sub_eq_zero_of_ne`).
   - Ideal and uncertain G2U channel gains, mean-variance moment ambiguity set $\mathcal{P}_m$
     (`momentAmbiguitySet`), G2U and U2H Shannon rates, transmission latencies, and U2H energy
     (`idealG2UGain`, `actualG2UGain`, `g2uRate`, `g2uDelay`, `freeSpaceLoss`, `u2hRate`,
     `u2hDelay`, `u2hEnergy`).
2. **Computation Model, Energy Conservation, and Problem P0 (`Papers/arxiv_2506_01972/SystemModel.lean`, Sections III-C–III-D)**:
   - UAV and HAP computation latencies and cubic CPU-frequency energy models (`compDelay`,
     `uavTaskCompEnergy`, `hapTaskCompEnergy`, `IsUavFreqFeasible`, `IsHapFreqFeasible`).
   - Literal vs. projected per-UAV total energy (`uavTotalEnergy`, `uavProjectedEnergy`), exact
     energy conservation (`sum_uavProjectedEnergy_eq`), and multi-UAV counterexample
     `exists_uavTotalEnergy_ne_uavProjectedEnergy` resolving the Section III-C line 234 omission.
   - Guarded task delay chance constraint (`IsTaskDelayEvent`, `IsTaskChanceFeasible`) and Problem
     **P0** (`IsP0Feasible`).
3. **Problem P1, DRCC, and CVaR Tail Guarantee (`Papers/arxiv_2506_01972/DrccCvar.lean`, Section IV-B1)**:
   - Problem **P1** (`IsP1Feasible`), distributionally robust chance constraint
     (`IsTaskDrccFeasible`), and bridges to `ChanceConstrained.IsDRJCCFeasible`
     (`isDRJCCFeasible_of_isTaskDrccFeasible`, `isTaskDrccFeasible_iff_isDRJCCFeasible_of_pos`).
   - Conditional Value-at-Risk via `ProbabilityTheory.rvExpectedShortfall` and
     `ProbabilityTheory.rockafellarUryasevObj`, unconditional tail-probability bound Eq. (28) via
     `ProbabilityTheory.tailQuantile` (`prob_le_rvExpectedShortfall_ge`), conservative DRCC
     implication (`drcc_of_worstCaseCvar_nonpos`), and nonlinear converse counterexample
     `exists_drcc_true_worstCaseCvar_pos_nonlinear` for Section IV-B lines 327–328.
4. **Moment-Lagrangian SOCP Duality — Lemma 1 (`Papers/arxiv_2506_01972/CvarSocp.lean`, Section IV-B1)**:
   - Dual quadratic domination over `momentAmbiguitySet`, hyperbolic-to-SOCP equivalence via
     `ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3))` and `ProperCone.rotatedSecondOrderCone`,
     and Cantelli's two-point extremal distribution (`bernoulliMeasure`).
   - Exact closed-form evaluation and **Lemma 1** (`lemma1_worstCaseCvar_eq_cvarSocpInf`,
     `cvarSocpInf_eq_closedForm`, `worstCaseCvar_eq_closedForm`), strict inhabitation
     equivalence (`exists_socpFeasible_nonpos_iff_closedForm_lt_zero`), and the sharp affine
     CVaR–DRCC equivalence (`worstCaseCvar_affine_nonpos_iff_drcc`).
5. **Taylor Delay Linearization and MISOCP P2 (`Papers/arxiv_2506_01972/TaylorMisocp.lean`, Section IV-B2)**:
   - First-order Taylor expansion $\widetilde{T}_m^{\mathrm{total}}(\Delta_m)$ around $\Delta_m = 0$
     verified by `HasDerivAt` (`approxTaskDelay`, `hasDerivAt_simplifiedTaskDelay_zero`).
   - Linearized loss parameters $\Theta_m, \theta_m^0$ (`lossTheta`, `lossThetaZero`), delay-to-affine
     equivalence (`approxTaskDelay_le_iff_affine_nonpos`), MISOCP delay feasibility
     (`IsMisocpDelayFeasible`, `linearizedDelayDrcc_of_isMisocpDelayFeasible`), and **P2**
     (`IsP2Feasible`).
6. **Primal Decomposition P3/P4 and SOCP Convexity (`Papers/arxiv_2506_01972/PrimalDecomp.lean`, Section IV-C)**:
   - Structural offloading and continuous/integer subproblems (`IsOffloadingStructureFeasible`,
     `IsP3Feasible`, `IsP4Feasible`, `isP2Feasible_iff_isP3Feasible_and_isP4Feasible`).
   - Guarded optimal-value decomposition (`p2OptimalValue_eq_sInf_p3OptimalValue`), alternating
     descent (`alternating_p3_p4_energy_nonincreasing`), and joint SOCP convexity of the **P3**
     feasible set and energy objective (`convex_setOf_isP3Feasible`,
     `convexOn_totalSystemEnergy_p3`).
7. **Weighted K-Means Multi-UAV Deployment (`Papers/arxiv_2506_01972/WkdDeployment.lean`, Section IV-A)**:
   - Task importance weights $\iota_m$ (`wkdTaskWeight`), weighted cluster centers $v_n$
     (`wkdCentroid`, `wkdSafeCentroid`), coordinatewise bias-variance optimality
     (`wkdCentroid_minimizes_weightedSqDist`), and deployment box invariance
     (`wkdSafeCentroid_mem_deployBox`).
   - Generalized Voronoi/Lloyd iteration (`wkdLloydStep` via `ProbabilityTheory.lloydGenStep`,
     `ProbabilityTheory.IsClusterPartition`), monotone energy descent
     (`antitone_wkdObjective_iterate`), finite stabilization to a generalized CVT
     (`exists_isGenCVTStopped_wkdLloydStep`), and binary connection matrix `wkdConnectionMatrix`.
8. **Penalty Reformulation P5 and BWOA (`Papers/arxiv_2506_01972/BwoaPenalty.lean`, Section IV-D)**:
   - Step function $H(x)$, seven constraint violations (`violUavEnergy_eq_literal_h2`,
     `violHapEnergy_eq_literal_h3`), quadratic penalty sum (`bwoaPenaltySum`), and fitness
     (`bwoaFitness`) bridged to `Optimization.penalizedObj` and `Optimization.penaltyFeasibleSet`.
   - Zero-penalty equivalence (`bwoaPenaltySum_eq_zero_iff`), sharp **P4**–**P5** bridge with
     boundary separation (`exists_bwoaPenaltySum_eq_zero_not_isP4Feasible`), penalty dominance
     (`bwoaFitness_lt_of_violation`), and bitwise + elementwise + population Algorithm 2 BWOA
     operators (`bwoaElementwiseAgentStep`, `bwoaAgentStep`, `bwoaPopulationStep`,
     `bwoaElitistStep`, `bwoaElitistStep_fitness_le`, `isBinaryMatrix_bwoaElitistStep`).
9. **Table I Non-Vacuity Witness (`Papers/arxiv_2506_01972/Table1Witness.lean`, Section V)**:
   - Concrete $M = 2$ GUs, $N = 2$ UAVs, non-zero HAP offloading ($\lambda_1^1 = 1$), exact Table I
     constants ($n_0 = 10^{-102/5}$, $L_l = 10^{-23/10}$, $g_n^h = 10^{21/5}$, $L_m \in \{50, 60\}\text{ Mbits}$),
     and strictly positive non-Dirac uncertainty $\sigma_m = 0.1\bar{g}_m^u > 0$ jointly witnessing
     WKD fixed point, **P0**, **P1** (with universal `IsTaskDrccFeasible`), **P2**, **P3**,
     **P4**, and **P5** (`exists_table1_aerial_mec_joint_feasible`).

## Section-to-Module Mapping

| Paper Section | Content | Lean Module |
|---|---|---|
| Sections III-A–III-B | 3D aerial geometry, binary matrices, G2U/U2H channels, ambiguity set $\mathcal{P}_m$ | `Papers/arxiv_2506_01972/ChannelModel.lean` |
| Sections III-C–III-D | Computation model, literal vs. projected UAV energy, Problem **P0** | `Papers/arxiv_2506_01972/SystemModel.lean` |
| Section IV-B1 | Problem **P1**, DRCC, CVaR tail bound Eq. (28), nonlinear counterexample | `Papers/arxiv_2506_01972/DrccCvar.lean` |
| Section IV-B1 | Moment-Lagrangian SOCP duality (**Lemma 1**), Cantelli extremal, affine equivalence | `Papers/arxiv_2506_01972/CvarSocp.lean` |
| Section IV-B2 | First-order Taylor delay linearization, MISOCP **P2**, totalization guard | `Papers/arxiv_2506_01972/TaylorMisocp.lean` |
| Section IV-C | Primal decomposition into **P3**/**P4**, guarded infimum identity, joint SOCP convexity | `Papers/arxiv_2506_01972/PrimalDecomp.lean` |
| Section IV-A | WKD deployment (Algorithm 1), `lloydGenStep` descent & finite CVT stabilization | `Papers/arxiv_2506_01972/WkdDeployment.lean` |
| Section IV-D | Exterior penalty **P5**, sharp **P4**–**P5** bridge, population Algorithm 2 BWOA | `Papers/arxiv_2506_01972/BwoaPenalty.lean` |
| Section V (Table I) | $M = 2, N = 2$, non-Dirac $\sigma_m > 0$ joint non-vacuity witness across WKD and **P0**–**P5** | `Papers/arxiv_2506_01972/Table1Witness.lean` |
