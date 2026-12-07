# Improving Travel Time Reliability with Variable Speed Limits (`arXiv:2505.08059`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Alexander Hammerl, Ravi Seshadri, Thomas Kjær Rasmussen, Otto Anker Nielsen
- **Title**: *Improving Travel Time Reliability with Variable Speed Limits*
- **Source**: `arXiv:2505.08059v2` (dated `2025-09-15`), compiled source `elsarticle-template-harv.tex`
- **Lean Entrypoint**: [`Papers.arxiv_2505_08059`](Papers/arxiv_2505_08059/) (namespace `Papers.arxiv_2505_08059`)

## Formalization Notes

The following fifteen statement discrepancies were identified in the compiled LaTeX source `elsarticle-template-harv.tex` (`arXiv:2505.08059`, `2025-09-15`) of Alexander Hammerl, Ravi Seshadri, Thomas Kjær Rasmussen, and Otto Anker Nielsen, *Improving Travel Time Reliability with Variable Speed Limits*. Each item below has both a compiling Lean counterexample on genuine domain carriers and an amended theorem under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in namespace `Papers.arxiv_2505_08059`.

### Section 2 & Section 3.1 (`KinematicWave.lean`)

1. **Bottleneck capacity-drop regime guard (Eq. (7))**:
   - *Discrepancy*: The uncongested branch compares upstream demand $d(l^-, t)$ against $s(0^+, t)$, whereas the complementary congested branch compares against downstream bottleneck supply $s(l^+, t)$ ($d(l^-, t) > s(l^+, t)$). Comparing against $s(0^+, t)$ in the first branch leaves an inconsistent gap whenever $s(l^+, t) < d(l^-, t) \le s(0^+, t)$.
   - *Formalization*: `capacityDropFlux` compares upstream demand `dUp` directly against downstream supply `sDown`; `capacityDropFlux_unedited_gap_witness` constructs an explicit witness showing the discrepancy between the two printed conditions.

2. **Lax–Hopf variational cumulative count display (Section 3.1, line 194)**:
   - *Discrepancy*: The displayed formula writes $N(0, t_0) + f^*(l / (t_0 - t)) \cdot (l / (t - t_0))$ instead of Daganzo's variational expression $N(0, t_0) + (t - t_0) \cdot f^*(l / (t - t_0))$. For $t_0 < t$, the argument $l / (t_0 - t)$ has the opposite sign and the multiplier $l / (t - t_0)$ has dimensions of speed rather than elapsed time.
   - *Formalization*: `i880Diagram_not_unedited_laxHopf_display` proves on the calibrated Interstate 880N parameters ($l = 9.3$, $N_0(\tau) = 5000\,\tau$, $t = 1$, $t_0 = 1 - 9.3 / 112$) that the printed integrand differs from $N_0(t - 9.3 / 112)$ by $420 \cdot 112^2$, while `FundamentalDiagram.laxHopfCount` and `triangularDiagram_laxHopfCount_eq_of_freeFlow` establish the repaired variational formula.

### Section 3.2 (`StochasticDemand/*.lean`)

3. **Derivative of the scalar reliability objective (Proposition 3.2, Eq. (17))**:
   - *Discrepancy*: Differentiating $\mathrm{Var}[\tilde{T}^{(r)}] = r^2 P(r) + M_2(r) - \mu(r)^2$ with $M_2(r) = \int_r^b x^2 \varphi(x)\,dx$ yields $M_2'(r) = -r^2 \varphi(r)$, which cancels $+r^2 \varphi(r)$ from $(r^2 P(r))'$. Consequently, $\mathrm{Var}'(r) = 2(r - \mu(r)) P(r)$ and $J'(r) = \alpha P(r) + (1 - \alpha) \frac{(r - \mu(r)) P(r)}{\mathrm{Std}[\tilde{T}^{(r)}] }$, without the extra $+\frac{1}{2} r^2 \varphi(r)$ term printed in Eq. (17).
   - *Formalization*: `hasDerivAt_scalarReliabilityCost` establishes the exact derivative, and `not_hasDerivAt_scalarReliabilityCost_unedited_uniform` refutes the printed expression on $\mathrm{Uniform}([0, 1])$ at $\alpha = 1/2$, $r = 1/2$.

4. **Regime condition for an interior root of $J'(r) = 0$ (Corollary 3.3 and Eq. (18))**:
   - *Discrepancy*: In Corollary 3.3 (whose threshold control law is displayed in Eq. (18)), an interior root $r^* \in (a, b)$ of $J'(r) = 0$ exists if and only if $0 < \alpha < \alpha_{\mathrm{crit}}$ (where $\alpha_{\mathrm{crit}}$ is defined in Eq. (29)). For $\alpha \ge \alpha_{\mathrm{crit}}$, $J'(r) > 0$ on $(a, b)$ and the unconstrained lower bound $T(x) = T_{\min}(x)$ is globally optimal.
   - *Formalization*: `existsUnique_deriv_scalarReliabilityCost_eq_zero_Ioo` and `travelReliabilityCost_max_optimal_of_lt_criticalAlpha` prove interior root uniqueness and optimality for $0 < \alpha < \alpha_{\mathrm{crit}}$, `travelReliabilityCost_id_optimal_of_criticalAlpha_le` proves lower-bound optimality for $\alpha_{\mathrm{crit}} \le \alpha < 1$, and `not_exists_deriv_scalarReliabilityCost_eq_zero_Ioo_uniform` shows on $\mathrm{Uniform}([0, 1])$ at $\alpha = 3/4 > \alpha_{\mathrm{crit}}$ that no root exists on $(0, 1)$.

5. **Minimizing $J(r)$ over discrete support by breakpoint evaluation alone (lines 403–408)**:
   - *Discrepancy*: For a finite support $\{x_1, \dots, x_n\}$, $J(r)$ is piecewise smooth on intervals $(T_{\min}(x_k), T_{\min}(x_{k+1}))$, so its global minimum need not occur at one of the breakpoints $T_{\min}(x_i)$; interior stationary points satisfying the KKT threshold equation Eq. (15) must also be evaluated.
   - *Formalization*: `not_discreteBreakpointMin_eq_globalMin` proves on uniform weights over $\{0, 1, 2\}$ with $\alpha = 1/2$ that the interior threshold $r = 1/2$ achieves strictly lower cost than all three breakpoints $0, 1, 2$, while `discreteOptimal_threshold_structure` characterizes the exact KKT threshold solution.

### Section 3.3 & Section 3.4 (`VslMpc.lean`)

6. **Suboptimality of the binary fallback rule over $[u^{\min}, u^{\max}]$ (lines 494–501)**:
   - *Discrepancy*: When $\tilde{D}_{k+1}(u^{\max}) > D_{k+1}^{\max}$, setting $u_k^\star = u^{\min}$ solves the two-point problem over $\{u^{\min}, u^{\max}\}$ (`binaryMpcControl_optimal_binarySet`), rather than maximizing $u$ over the full interval $[u^{\min}, u^{\max}]$ subject to $\tilde{D}_{k+1}(u) \le D_{k+1}^{\max}$.
   - *Formalization*: `not_binaryMpcControl_optimal_interval` constructs a feasible instance where intermediate controls $u \in (u^{\min}, u^{\max})$ satisfy the delay budget with $u > u^{\min}$ while $\tilde{D}_{k+1}(u^{\max}) > D_{k+1}^{\max}$.

7. **Discontinuity of the calibrated deterministic upstream demand (Eq. (25))**:
   - *Discrepancy*: Although continuity at the breakpoint $t_p = 1.5$ is imposed on line 532, the printed SLSQP segments evaluate to $447.23 \cdot 1.5 + 5795.46 = 6466.305$ from the left and $-620.37 \cdot 1.5 + 7708.81 = 6778.255$ from the right.
   - *Formalization*: `not_continuousAt_detUpstreamFlow` proves the jump discontinuity at $t_p = 1.5$, and `repairedTriangularDemand` / `continuous_repairedTriangularDemand` provide the continuous piecewise-linear interpolation.

8. **Endpoint and breakpoint inconsistencies in the stochastic upstream demand (Eq. (26))**:
   - *Discrepancy*: At the calibrated mean peak $q_p = 6620$, the printed formula evaluates to $6396.38 \ne 6620$ at $x = 1.5$, jumps discontinuously across $x = 1.5$, and fails to match the stated terminal value $5227.33$ at $x = 3$.
   - *Formalization*: `not_stochUpstreamFlowPrinted_consistent` verifies all three inconsistencies at $q_p = 6620$, while `repairedTriangularDemand` restores exact interpolation of $(0, a)$, $(t_{\mathrm{peak}}, q_p)$, and $(t_{\mathrm{end}}, b)$.

9. **Non-monotonicity of predicted one-step delay under the calibrated speed–flow relation (Section 3.3 & Eq. (27))**:
   - *Discrepancy*: Under the calibrated speed–flow relation Eq. (27), for $d_k > u_k$ the link travel time $\tau_k(u_k, d_k) \propto 1 / u_k$ cancels the factor $u_k / 3600$ in $\tilde{D}_{k+1}(u_k)$, making $\tilde{D}_{k+1}$ affine with slope $-T_0 / 3600 < 0$ prior to queue formation rather than monotone increasing in $u_k$.
   - *Formalization*: `predictedNextDelay_calibrated_eq` and `not_monotoneOn_predictedNextDelay_calibrated` prove on the calibrated I-880N parameters ($L = 0$, $D = 0$, $C = 6240$, $\Delta t = 1$, $T_0 = 5$, $\ell = 9.3$, $d = 6500$) that $\tilde{D}_{k+1}$ has constant slope $-5 / 3600$ on $[5800, 6240]$ and is strictly antitone there.

### Section 3.5 (`TriangularDelay/Geometry.lean`)

10. **Post-peak dissipation slack $s_1 = t_1 - 2$ and peak queue location (line 578)**:
    - *Discrepancy*: Solving $Q(2 + s_1) = 0$ on the $[0, 2] \cup [2, 5]$ profile gives $s_1^{\mathrm{true}} = H/\beta + \sqrt{2 L_2 / \beta}$, whereas the text prints $2\sqrt{L_2 / (q_p - b)} = \sqrt{4 L_2 / (3\beta)}$. Furthermore, the maximum queue length $L_2$ is reached at $t_{\mathrm{peak}} = 2 + H/\beta > 2$ rather than at $t = 2$, where $Q(2) = H^2 / (2\alpha) < L_2$.
    - *Formalization*: `triDissipationSlackPrinted_lt_true` and `triVirtualQueue_dissipationPrinted_pos` prove for every $a < C < q_p$ and $b < q_p$ that $s_1^{\mathrm{printed}} < s_1^{\mathrm{true}}$ and $Q(2 + s_1^{\mathrm{printed}}) > 0$, while `triVirtualQueue_peak_eq_triMaxQueueLen` and `triQueueAtTwo_lt_triMaxQueueLen` establish the true peak location and value.

11. **Complete queue dissipation cutoff $q_p \le 10152$ by $t = 5$ (line 578)**:
    - *Discrepancy*: On the $[0, 2] \cup [2, 5]$ profile with $a = 5571.84$, $b = 4606.96$, $C = 6240$, complete dissipation by $t = 5$ ($s_1^{\mathrm{true}} \le 3$) fails for $q_p \ge 7389$, including values $q_p \le 10152$.
    - *Formalization*: `triDissipationSlackTrue_le_three_iff` characterizes $s_1^{\mathrm{true}} \le 3$ by an exact quadratic inequality in $q_p$, and `not_triQueue_dissipated_by_five_of_le_10152` proves at $q_p = 8000 \le 10152$ that $Q(5) > 0$ and $s_1^{\mathrm{true}} > 3$.

12. **Linear coefficient in the integrated queuing delay $\mathcal{T}_{\mathrm{queue}}$ (lines 580–585)**:
    - *Discrepancy*: Integrating $Q(t)$ over $[t_0, 2 + s_1]$ yields $\frac{\alpha}{6}(2 - t_0)^3 + Q(2) s_1 + \frac{H}{2} s_1^2 - \frac{\beta}{6} s_1^3$ with linear coefficient $Q(2) = H^2 / (2\alpha)$ rather than $L_2$.
    - *Formalization*: `integral_triVirtualQueue_eq_triQueueDelayTrue` proves the exact integral identity, and `triQueueDelayTrue_lt_triQueueDelayPrinted` shows that the printed polynomial strictly overestimates the integral for every $s_1 > 0$.

13. **Cumulative arrival denominator in Eq. (28)**:
    - *Discrepancy*: For the $[0, 2] \cup [2, 5]$ arrival profile, $\int_0^4 q(0, t)\,dt = \frac{7}{3} q_p + a + \frac{2}{3} b$ and $\int_0^5 q(0, t)\,dt = a + \frac{5}{2} q_p + \frac{3}{2} b$, whereas the printed denominator $2 q_p + a + b$ equals the 4-hour integral of a symmetric $[0, 2] \cup [2, 4]$ triangular profile.
    - *Formalization*: `triCumArrivals_four_eq`, `triCumArrivals_five_eq`, `integral_triArrivalRateFourHour_four_eq`, `not_triCumArrivals_four_eq_printed`, and `triAvgTravelTime_lt_four_lt_printedDenom` establish the exact integrals and strict ordering across all three normalizations.

### Section 4.1.2 (`CappedOrnsteinUhlenbeck.lean`)

14. **Limit of $\mathbb{E}[C_{t_0+s}]$ at $c_0 = c_{\max}$ or as $s \to \infty$ (lines 739–740)**:
    - *Discrepancy*: At $c_0 = c_{\max}$ ($a = 0$), Eq. (38) evaluates to $c_{\max} - \sqrt{v_s / (2\pi)}$ rather than $c_{\max}$ whenever $\sigma > 0$ and $s > 0$, and as $s \to \infty$, $\mathbb{E}[C_{t_0+s}] \to c_{\max} - \delta$ (consistent with the long-run drift $c_{\max} - \delta$ subsequently used in Eqs. (39) and (45)).
    - *Formalization*: `integral_id_cappedOULaw_self`, `tendsto_integral_id_cappedOULaw_atTop`, and `not_tendsto_integral_cappedOULaw_cmax_calibrated` prove the exact evaluation at $c_0 = c_{\max}$ and convergence to $c_{\max} - \delta$.

15. **Single-integral representation of $\mathrm{Var}[M(u)]$ (Eq. (42))**:
    - *Discrepancy*: Applying the change of variables $r = e^{-\kappa\tau}$ to $2\int_0^u (u - \tau) h(e^{-\kappa\tau})\,\mathrm{d}\tau$ yields $\frac{\sigma^2}{\kappa^2}\int_{e^{-\kappa u}}^1 \frac{h(r)}{r}\left(u + \frac{\ln r}{\kappa}\right)\,\mathrm{d}r$, which grows asymptotically as $K \frac{\sigma^2}{\kappa^2} u$ (Eq. (43)). By contrast, the printed integral Eq. (42) is bounded above by $K \sigma^2 / \kappa^2$ for all $u \ge 0$.
    - *Formalization*: `doubleIntegral_clippedGaussianCovKernel_eq_log_integral` and `tendsto_doubleIntegral_clippedGaussianCovKernel_div` establish the exact single-integral reduction and linear asymptotic variance growth, while `unedited_var_SY_exact_le` and `not_unedited_var_SY_exact_calibrated` verify the uniform upper bound on the printed display.

## Source & Attribution

- **Title**: *Improving Travel Time Reliability with Variable Speed Limits*
- **Author(s)**: Alexander Hammerl, Ravi Seshadri, Thomas Kjær Rasmussen, Otto Anker Nielsen
- **Copyright**: Copyright © 2025 Alexander Hammerl, Ravi Seshadri, Thomas Kjær Rasmussen, Otto Anker Nielsen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.08059 (`arXiv:2505.08059`, `2025-09-15`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers the analytical definitions, mathematical models, optimality theorems, structural threshold characterizations, closed-form moment identities, asymptotic laws, and calibrated Interstate 880N corridor verifications across Sections 2, 3.1–3.5, and 4.1–4.2 of `arXiv:2505.08059` (`2025-09-15`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and no external axiomatized pillars.

- **Kinematic wave theory and minimum travel time (§2, §3.1, §3.4)**: Integral and differential Lighthill–Whitham–Richards (LWR) conservation laws, Rankine–Hugoniot shock speeds, concave fundamental diagrams and Godunov demand–supply decompositions, triangular fundamental diagrams and calibrated Interstate 880N parameters ($v_f = 112$, $w = 22.4$, $k_j = 420$, $k_c = 70$, $q_{\max} = 7840$), Jin's phenomenological bottleneck capacity drop, Daganzo's Legendre–Fenchel passing rate and Lax–Hopf variational vehicle count, Newell $D/D/1$ bottleneck queues, and the horizontal–vertical cumulative-count travel-time area identity.
- **Stochastic demand reliability optimization (§3.2, §3.5)**: General measure-theoretic mean–standard-deviation travel-time reliability objective, finite-scenario quadratic/second-order-cone program, convexity, KKT necessity and sufficiency, global minimizer existence, Proposition 3.1 threshold structure under monotone lower bounds, Proposition 3.2 continuous scalar reduction, critical risk weight $\alpha_{\mathrm{crit}}$, Corollary 3.3 unique interior threshold below $\alpha_{\mathrm{crit}}$, infinite-dimensional $L^2$ variational optimality of threshold policies, triangular-demand queuing geometry on $[0, 2] \cup [2, 5]$, $C^1$ regularity of $T_{\mathrm{avg}}(q_p)$, and the pushforward change-of-variable density theorem.
- **VSL Model Predictive Control and stochastic bottleneck capacity (§3.3–3.4, §4.1–4.2)**: $L^1$ tracking objective, upstream point-queue conservation law, discrete-time delay-budget dynamics, binary feasibility reduction, triangular speed-limit inversion, capped Ornstein–Uhlenbeck capacity expectations and clipped bivariate Gaussian covariance asymptotics, Wald inverse-Gaussian queue-delay moments, total link travel time $T = \max\{\tau_c, \tau_q\}$, proportional queue-feedback metering, kinematic FIFO convexity in inverse-speed coordinates, uniform gain-grid minimization, and a joint non-vacuity synthesis on the calibrated Interstate 880N corridor.
- **Boundary of formalization**: External numerical solver executions and raw loop-detector preprocessing routines (SLSQP regression, Savitzky–Golay smoothing, and numerical ODE/SDE simulation trajectories in Section 3.4, Table 1 of Section 3.5, and Section 4.2) are represented via their closed-form mathematical definitions and calibrated parameter instances rather than external numerical solver logs; and the functional central limit theorem step motivating Wald's inverse-Gaussian hitting-time approximation (Section 4.1.2, lines 783–796) is formalized through exact truncated-Gaussian and bivariate Hermite covariance asymptotics together with the inverse-Gaussian hitting-time law `queueDelayIGLaw` rather than constructing continuous-time Brownian sample paths.

## Section-to-Module Mapping

| Manuscript Section | Module | Key Declarations (`Papers.arxiv_2505_08059.*`) |
|:--- |:--- |:--- |
| §2, §3.1, §3.4 (LWR conservation, fundamental diagram, capacity drop, Lax–Hopf, Newell queue) | [`KinematicWave.lean`](Papers/arxiv_2505_08059/KinematicWave.lean) | `cumulativeFlow`, `cumulativeDensity`, `hasDerivAt_integral_density_eq_flow_sub`, `deriv_cumulativeDensity_add_deriv_cumulativeFlow_eq_zero`, `quasilinear_lwr_pde_of_flux_eq`, `FundamentalDiagram.IsAdmissible.min_demand_supply`, `i880Diagram`, `capacityDropFlux_congested_lt_metered`, `FundamentalDiagram.passingRate`, `FundamentalDiagram.laxHopfCount`, `bottleneckQueueCount`, `integral_cumulative_sub_eq_integral_inv_sub` |
| §3.2 (Discrete reliability program, KKT conditions, Proposition 3.1) | [`StochasticDemand/Discrete.lean`](Papers/arxiv_2505_08059/StochasticDemand/Discrete.lean) | `travelReliabilityCost`, `travelReliabilityCost_convex`, `discreteReliabilityCost`, `convexOn_discreteReliabilityCost`, `discreteOptimal_kkt_conditions`, `discreteOptimal_of_kkt`, `exists_discreteReliabilityCost_minimizer`, `discreteOptimal_threshold_structure`, `convexOn_discreteThreshold_Icc` |
| §3.2, §3.5 (Continuous scalar reduction, Proposition 3.2, $\alpha_{\mathrm{crit}}$, Corollary 3.3) | [`StochasticDemand/Continuous.lean`](Papers/arxiv_2505_08059/StochasticDemand/Continuous.lean) | `scalarReliabilityCost`, `densityProbMeasure`, `hasDerivAt_scalarReliabilityCost`, `criticalAlpha`, `existsUnique_deriv_scalarReliabilityCost_eq_zero_Ioo` |
| §3.2, §3.5 ($L^2$ variational optimality across subcritical and supercritical regimes) | [`StochasticDemand/Variational.lean`](Papers/arxiv_2505_08059/StochasticDemand/Variational.lean), [`StochasticDemand.lean`](Papers/arxiv_2505_08059/StochasticDemand.lean) | `travelReliabilityCost_max_densityProbMeasure`, `travelReliabilityCost_ge_max_threshold`, `existsUnique_travelReliabilityCost_max_optimal_of_lt_criticalAlpha`, `travelReliabilityCost_id_optimal_of_criticalAlpha_le` |
| §3.3, §3.4 (VSL MPC tracking, point queue, delay budget, speed inversion, I-880N calibration) | [`VslMpc.lean`](Papers/arxiv_2505_08059/VslMpc.lean) | `vslTrackingObjective`, `convexOn_vslTrackingObjective`, `pointQueue_integral_balance`, `vslQueueSeq`, `vslDelaySeq`, `delayBudgetAt_antitone_exponent`, `binaryMpcControl_optimal_binarySet`, `triangularDiagram_vslSpeed_eq`, `vslLowDemand_eq`, `repairedTriangularDemand`, `calibratedVslSpeed`, `calibratedVslTravelTime` |
| §3.5 (Triangular demand queuing geometry, dissipation, and integrated delay) | [`TriangularDelay/Geometry.lean`](Papers/arxiv_2505_08059/TriangularDelay/Geometry.lean) | `triArrivalRate`, `triCumArrivals`, `triVirtualQueue`, `triVirtualQueue_onset_to_two`, `triVirtualQueue_two_add_eq_complete_square`, `triVirtualQueue_peak_eq_triMaxQueueLen`, `triVirtualQueue_dissipationTrue_eq_zero`, `integral_triVirtualQueue_eq_triQueueDelayTrue`, `triDissipationSlackTrue_le_three_iff` |
| §3.5 (Monotonicity, continuity, $C^1$ regularity, and positive derivative of $T_{\mathrm{avg}}$) | [`TriangularDelay/Regularity.lean`](Papers/arxiv_2505_08059/TriangularDelay/Regularity.lean) | `strictMonoOn_triAvgTravelTime`, `monotone_triAvgTravelTime`, `contDiffOn_triAvgTravelTime`, `continuous_triAvgTravelTime`, `deriv_triAvgTravelTime_pos` |
| §3.5 (Change-of-variable pushforward density and $\alpha_{\mathrm{crit}}$ bridge) | [`TriangularDelay/Pushforward.lean`](Papers/arxiv_2505_08059/TriangularDelay/Pushforward.lean), [`TriangularDelay.lean`](Papers/arxiv_2505_08059/TriangularDelay.lean) | `pushforwardDensity`, `isProbabilityMeasure_pushforwardDensity`, `map_densityProbMeasure_eq_densityProbMeasure`, `pushforward_lt_criticalAlpha_optimal`, `pushforward_criticalAlpha_le_optimal`, `triAvgTravelTime_pushforward_density_and_criticalAlpha` |
| §4.1.2 (Capped Ornstein–Uhlenbeck moments, covariance kernel, and Wald hitting-time moments) | [`CappedOrnsteinUhlenbeck.lean`](Papers/arxiv_2505_08059/CappedOrnsteinUhlenbeck.lean) | `cappedOULaw`, `integral_id_cappedOULaw`, `tendsto_integral_id_cappedOULaw_atTop`, `clippedGaussianCovKernel`, `covariance_fst_snd_stationaryCappedOUPairLaw`, `clippedGaussianCovKernel_le_one_sub_two_div_pi_mul`, `cappedOUVarianceConstant`, `doubleIntegral_clippedGaussianCovKernel_eq_log_integral`, `tendsto_doubleIntegral_clippedGaussianCovKernel_div`, `queueDelayIGLaw`, `integral_id_queueDelayIGLaw`, `variance_id_queueDelayIGLaw` |
| §4, §4.1.1, §4.2 (Continuous/discrete SMPC, kinematic FIFO, gain grid, and I-880N synthesis) | [`StochasticCapacityMpc.lean`](Papers/arxiv_2505_08059/StochasticCapacityMpc.lean) | `continuousCapacityReliabilityCost_convex`, `totalLinkTravelTime`, `variance_totalLinkTravelTime_le`, `totalLinkTravelTimeLaw`, `feedbackMeteringRate_antitone_gain`, `clampedPostedSpeed_bounds`, `isKinematicFifoStep_iff_arrival_le`, `convex_paceFifoSet`, `discreteHorizonSmpcCost_convex`, `exists_optimal_gain_mem_uniformGainGrid`, `calibrated_i880_corridor_joint_synthesis` |
