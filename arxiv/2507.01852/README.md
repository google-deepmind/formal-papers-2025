# Predictive Energy Management for Mitigating Load Altering Attacks for Islanded Microgrids Using Battery Energy Storage Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Satish Vedula, Koto Omiloli, Ayobami Olajube, and Olugbenga Anubi, *"Predictive Energy Management for Mitigating Load Altering Attacks for Islanded Microgrids Using Battery Energy Storage Systems"* (`arXiv:2507.01852v1`, submitted 2025-07-02).

## Formalization Notes

The notes below record statement discrepancies and modeling clarifications encountered while formalizing the compiled source `main.tex` (`arXiv:2507.01852v1`, submitted 2025-07-02), together with their Lean 4 counterexamples and amended statements.

---

### 1. Section 3.1: Prime-Mover PI Speed Controller (line 126)

- **Source statement** (`main.tex` line 126):
  $$T_m = T_e + k_P (\omega_m(t) - \omega_{m_r}) + k_I \int_0^\infty (\omega_m(\nu) - \omega_{m_r})\,d\nu.$$
- **Note**: The proportional and integral terms carry positive signs (positive feedback against damping $d > 0$ in $\tau\dot{\omega}_m = -d\omega_m + T_m - T_e$) and use an improper integral over $[0, \infty)$ rather than a causal running integral over $[0, t]$.
- **Lean witnesses**:
  - `primeMover_literalPI_diverges_witness` and `primeMover_ieee9_literalPI_diverges` ([`Papers/arxiv_2507_01852/GeneratorPrimeMover.lean`](Papers/arxiv_2507_01852/GeneratorPrimeMover.lean)) exhibit exponentially diverging closed-loop trajectories $\omega_m(t) = \exp(((k_P - d)/\tau)t) \to \infty$ whenever $k_P > d$, $k_I = 0$, and $\omega_{m_r} = 0$.
  - `primeMover_literalPI_no_integrable_error_sol` proves that whenever $k_P > d$ and $\omega_{m_r} \neq 0$, no trajectory with Lebesgue-integrable error $\omega_m - \omega_{m_r}$ on $[0, \infty)$ satisfies the literal PI closed loop.
- **Formalized resolution**: Causal negative-feedback PI control `causalPIInput` with running integral state `intErr'(t) = ω_m(t) - ω_{m_r}` (`IsCausalPIClosedLoop`), proved Hurwitz stable (`causalPI_matrix_isHurwitzStable`) with global existence (`causalPI_exists_sol`) and exponential convergence `ω_m(t) → ω_{m_r}` (`causalPI_exp_decay_and_tendsto`) for all $k_P \ge 0$, $k_I > 0$.

---

### 2. Section 3.1: Open-Loop Filtered Error Dynamics (line 151, Eq. (3))

- **Source statement** (`main.tex` line 151, Eq. (3)): writes the second term on the right-hand side of $cl\dot{\boldsymbol{\eta}}$ as $+\omega_e J \mathbf{i}$ instead of $+l\omega_e J \mathbf{i}$.
- **Note**: Differentiating $c\dot{\tilde{\mathbf{v}}}_c = \mathbf{i} - \mathbf{i}_r + \omega_e c J \mathbf{v}_c$ and multiplying by $l$ produces $l\dot{\mathbf{i}} + l\omega_e c J \dot{\mathbf{v}}_c$, whose rotational $\mathbf{i}$-term combines with $-(rI - l\omega_e J)\mathbf{i}$ to give $+2l\omega_e J \mathbf{i}$ (which matches the regressor column $2\omega_e J\mathbf{i}$ on line 158 and $\boldsymbol{\theta} = [r, l, lc]^\top$ on line 159).
- **Lean witnesses**:
  - `openLoop_L151_erratum_counterexample` and `openLoop_ieee9_L151_erratum` ([`Papers/arxiv_2507_01852/GeneratorControl.lean`](Papers/arxiv_2507_01852/GeneratorControl.lean)) prove that `literalSourceOpenLoopRHS` differs from $Y\boldsymbol{\theta} + \mathbf{v} - \mathbf{v}_c$ whenever $l \neq 1$, $\omega_e \neq 0$, and $\mathbf{i} \neq 0$.
  - `hasDerivWithinAt_filteredError_openLoop` proves the exact open-loop identity $cl\dot{\boldsymbol{\eta}} = Y\boldsymbol{\theta} + \mathbf{v} - \mathbf{v}_c$.

---

### 3. Section 3.1: Lyapunov Derivative Step (line 184)

- **Source statement** (`main.tex` line 184): writes $\dot{V} = \boldsymbol{\eta}^\top cl\dot{\boldsymbol{\eta}} - \frac{1}{2}\tilde{\boldsymbol{\theta}}^\top \dot{\hat{\boldsymbol{\theta}}} + \tilde{\mathbf{v}}_c^\top \dot{\tilde{\mathbf{v}}}_c$.
- **Note**: Because $V$ has coefficient $\frac{1}{2\gamma}$ on $\tilde{\boldsymbol{\theta}}^\top \tilde{\boldsymbol{\theta}}$ (line 180), differentiating yields $-\frac{1}{\gamma}\tilde{\boldsymbol{\theta}}^\top \dot{\hat{\boldsymbol{\theta}}}$ (which the paper itself uses four lines later on line 188).
- **Lean witnesses**: `lyapunov_L184_erratum` ([`Papers/arxiv_2507_01852/GeneratorControl.lean`](Papers/arxiv_2507_01852/GeneratorControl.lean)) shows that using $-1/2$ fails to yield $-k\|\boldsymbol{\eta}\|^2 - \alpha\|\tilde{\mathbf{v}}_c\|^2$ whenever $\gamma \neq 2$ and $\langle \boldsymbol{\eta}, Y\tilde{\boldsymbol{\theta}} \rangle \neq 0$, while `genLyapunovFDeriv_genClosedLoopVF` proves the exact derivative identity.

---

### 4. Section 3.1: Equilibrium Stability Scope in Proposition 1 (lines 174–176)

- **Source statement** (`main.tex` lines 174–176): Proposition 1 states that Eq. (5) and Eq. (7) globally asymptotically stabilize the origin of the closed-loop system.
- **Note**: Because $Y(\mathbf{i}, \mathbf{v}_c) : \mathbb{R}^3 \to \mathbb{R}^2$ has rank at most $2$, $\ker Y(\mathbf{i}_0, \mathbf{v}_{c_r})$ always has dimension at least $1$. Consequently, every point $(0, 0, \tilde{\boldsymbol{\theta}}_0)$ with $\tilde{\boldsymbol{\theta}}_0 \in \ker Y(\mathbf{i}_0, \mathbf{v}_{c_r})$ is a stationary equilibrium of the closed-loop state $(\boldsymbol{\eta}, \tilde{\mathbf{v}}_c, \tilde{\boldsymbol{\theta}})$, so the full origin is not globally asymptotically stable (parameter error $\tilde{\boldsymbol{\theta}}$ need not converge to $0$ without persistence of excitation).
- **Lean witnesses**:
  - `prop1_not_asymptotically_stable_origin` and `prop1_ieee9_stationary_nonconvergence` ([`Papers/arxiv_2507_01852/GeneratorControl.lean`](Papers/arxiv_2507_01852/GeneratorControl.lean)) construct nonzero equilibrium trajectories $(0, 0, \tilde{\boldsymbol{\theta}}_0)$ for every choice of parameters and gains.
  - `prop1_origin_lyapunov_stable` proves uniform Lyapunov stability of the full-state origin $(\boldsymbol{\eta}, \tilde{\mathbf{v}}_c, \tilde{\boldsymbol{\theta}}) = 0$, and `prop1_global_existence_boundedness_and_regulation` proves global existence/uniqueness, boundedness, $L^2$ integrability, uniform continuity, and asymptotic regulation $\boldsymbol{\eta}(t) \to 0$ and $\mathbf{v}_c(t) \to \mathbf{v}_{c_r}$.

---

### 5. Section 3.2: AC Power Load Disturbance Bound and Unused Scalar (lines 206, 214, 219–237)

- **Formalization notes** ([`Papers/arxiv_2507_01852/LoadSlidingMode.lean`](Papers/arxiv_2507_01852/LoadSlidingMode.lean)):
  - Line 214 introduces $\alpha > 0$ right before $\boldsymbol{\sigma} = \tilde{\mathbf{i}}_L$, without $\alpha$ appearing in Eq. (15) or Proposition 2; lines 219–225 implicitly treat the load current reference $\mathbf{i}_{L_r}$ as constant so that $\dot{\boldsymbol{\sigma}} = \dot{\mathbf{i}}_L$.
  - Line 206 assumes $\|f_L\| < \overline{L}$ and Proposition 2 assumes $\|\boldsymbol{\sigma}(0)\| \neq 0$ and $\rho > \overline{L}$. The formalization generalizes the disturbance bound to $\|f_L(t)\| \le \overline{L}$ (which with $\rho > \overline{L}$ preserves strict reaching slack $\rho - \overline{L} > 0$) and handles both $\boldsymbol{\sigma}(0) \neq 0$ and $\boldsymbol{\sigma}(0) = 0$ (`loadReachingTime_zero`, `loadReachingTime_log_arg_mem_Ioo`, `load_sliding_mode_stability`).

---

### 6. Section 3.3: Battery Terminal Voltage vs Current Sign Convention (lines 282 & 288)

- **Source statements** (`main.tex` lines 282, 284, 288):
  - Line 282 (Eq. (21)): $v_t = v_{\mathrm{oc}}(s) - v_r - v_p - v_b$ (discharging-positive $i_b$ with $v_r = r_b i_b$, consistent with line 284 $\dot{s} = -i_b / (3600 Q_b)$).
  - Line 288 (Eq. (24)): $i_b = (v_t - v_b - v_{\mathrm{oc}}(s) - v_p)/r_b$ (corresponding to charging-positive $v_t = v_{\mathrm{oc}}(s) + r_b i_b + v_p + v_b$).
- **Note**: Enforcing both equations simultaneously when $r_b \neq 0$ forces $v_t = v_{\mathrm{oc}}(s)$ and $r_b i_b = -(v_p + v_b)$, contradicting nominal grid/OCV terminal voltages.
- **Lean witnesses**:
  - `battery_sign_mismatch_forces_vt_eq_voc`, `battery_sign_mismatch_inconsistent_example` (at $v_t = 12, s = 0$), and `battery_sign_mismatch_inconsistent_realistic_example` (at OCV-range $v_t = 4, s = 0.5$) in [`Papers/arxiv_2507_01852/BatteryMicrogrid.lean`](Papers/arxiv_2507_01852/BatteryMicrogrid.lean).
  - Both sign conventions (`batteryDischargeCurrent` and `batteryCurrent`) are formalized with consistency equivalences, global Thevenin ODE solutions, and Lyapunov energy dissipation for the discharging-positive model (`batteryDischargeThevenin_energy_hasDerivAt_nonpos`).

---

### 7. Section 3.3: Remark on Battery Parameter Estimation Objective (line 292)

- **Source statement** (`main.tex` line 292): writes the minimization objective as $\sum_{i=1}^n (\hat{v}_i - v_i)$.
- **Note**: Omitting squaring (or absolute value) leaves a linear signed sum that is unbounded below and can cancel nonzero residuals of opposite signs.
- **Lean witnesses**: `batteryParamSignedObjective_vanishes_nonzero_example` and `batteryParamSignedObjective_unbounded_below` ([`Papers/arxiv_2507_01852/BatteryMicrogrid.lean`](Papers/arxiv_2507_01852/BatteryMicrogrid.lean)), paired with the least-squares objective `batteryParamLeastSquaresObjective` and `batteryParamLeastSquaresObjective_eq_zero_iff`.

---

### 8. Section 3.4 vs Sections 4–5: Power-Balance Sign Convention (lines 301, 327 vs lines 337, 389)

- **Source statements**: Line 301 (Eq. (25)) gives $c\dot{\mathbf{v}}_c = \mathbf{i} - \mathbf{i}_L + \omega_e c J \mathbf{v}_c$, whose steady-state active power balance is $\hat{p}_g - \hat{p}_L = 0$ with $\hat{p}_g = \frac{1}{2}\mathbf{v}_c^\top \mathbf{i}$ and $\hat{p}_L = \frac{1}{2}\mathbf{v}_c^\top \mathbf{i}_L$. Line 327 (Eq. (26)) writes $\hat{p}_g + \hat{p}_L + \hat{p}_b = 0$ (passive/signed convention), whereas Sections 4–5 (Eq. (27), line 337, and line 389) write $\sum_{i=1}^n \mathbf{p}_i = \sum_{j=1}^{n_L} \hat{p}_L \mathbf{1}$ with battery discharging positive and charging negative.
- **Formalized bridge**: `capEnergy_deriv_zero_iff_powerBalanced` ([`Papers/arxiv_2507_01852/BatteryMicrogrid.lean`](Papers/arxiv_2507_01852/BatteryMicrogrid.lean)) and `ieee9_powerBalance_sign_bridge` ([`Papers/arxiv_2507_01852/IEEE9Bus.lean`](Papers/arxiv_2507_01852/IEEE9Bus.lean)) relate the ODE sign convention and the MPC dispatch balance explicitly.

---

### 9. Section 4: MPC Indexing and Initial-Condition Notation (lines 337–345, Eq. (27))

- **Source statement** (`main.tex` lines 337–345, Eq. (27)):
  - Line 338 writes $\mathbf{s}_{k+1} = \mathbf{s}_k - \frac{T_s}{Q_b v_c}\mathbf{p}_i$ without selecting the battery source index among $i = 1, \dots, n$ or indexing step $k$ of the vector $\mathbf{p}_i \in \mathbb{R}^h$, and line 342 writes $\mathbf{s}_{ik}$ despite a single SoC trajectory $\mathbf{s}$.
  - Line 339 writes $\mathbf{p}_0 = \hat{\mathbf{p}}_i$ inside $\forall k = 1, \dots, h$, while line 345 defines $\hat{\mathbf{p}}_i = [\hat{p}_i, 0, \dots, 0]^\top \in \mathbb{R}^h$.
- **Lean witness & resolution**: `mpc_literal_eq_p0_vs_pInit_mismatch` ([`Papers/arxiv_2507_01852/PredictiveMPC.lean`](Papers/arxiv_2507_01852/PredictiveMPC.lean)) distinguishes the step-0 initial ramping condition $|p(i, 0) - \hat{p}_i| \le r_i$ (which allows time-varying optimal trajectories) from equating the full horizon vector to $[\hat{p}_i, 0, \dots, 0]^\top$. `MPCParams` uses an explicit battery index `batIdx : Fin n`, clean step indexing `k : Fin h`, and SoC trajectory indexing `Fin (h + 1)`.

---

### 10. Section 5: IEEE 9-Bus Synchronous Speed and Capacity Bounds (lines 364 & 389)

- **Synchronous speed** (`main.tex` line 364 vs line 119):
  - Section 3.1 gives $\omega_{m_r} = 4\pi \cdot 60 / z$, while Section 5 reports $f = 60\text{ Hz}$ "equivalent to the mechanical speed of $94.4\text{ rad/s}$" without listing the pole count $z$.
  - `ieee9SyncMechSpeed_ne_reported` ([`Papers/arxiv_2507_01852/IEEE9Bus.lean`](Papers/arxiv_2507_01852/IEEE9Bus.lean)) proves that no integer $z \in \mathbb{N}$ satisfies $4\pi \cdot 60 / z = 94.4$; for the nearest even pole count $z = 8$, `ieee9SyncMechSpeed_mem_Ioo` gives $30\pi \in (94.24, 94.25)\text{ rad/s}$, differing from $94.4$ by more than $0.15\text{ rad/s}$ mechanically (`ieee9SyncMechSpeed_sub_reported_gt`) and more than $0.6\text{ rad/s}$ electrically (`ieee9_reported_elecSpeed_sub_gt`).
- **Load currents vs MPC dispatch capacity** (`main.tex` lines 364 & 389):
  - Line 364 specifies a $12\text{ kV}$ grid voltage and load current references $[6, 0]^\top, [10, 0]^\top\text{ kA}$, which evaluate under $\hat{p}_L = \frac{1}{2}\mathbf{v}_c^\top \mathbf{i}_L$ to $36 + 60 = 96\text{ MW}$ (`ieee9_loadActivePower_sum`), whereas line 389 specifies rated capacities $(24, 22, 10)\text{ MW}$ with $95\%$ upper bounds, giving maximum dispatch $22.8 + 20.9 + 9.5 = 53.2\text{ MW}$ and feasible range $[-7.2, 53.2]\text{ MW}$ (`ieee9MPC_pLoadTotal_mem_Icc_of_feasible`).
  - `ieee9MPC_feasibleSet_eq_empty_at_96` proves that the rated MPC feasible set is empty at $p_{\mathrm{load}} = 96\text{ MW}$. (Section 5 also leaves generator ramp limits and SoC bounds/initial value unspecified numerically, so `ieee9MPCParams` keeps `(sInit, sMin, sMax, rGen1, rGen2)` as explicit parameters.)

## Source & Attribution

- **Title**: *Predictive Energy Management for Mitigating Load Altering Attacks for Islanded Microgrids Using Battery Energy Storage Systems*
- **Author(s)**: Satish Vedula, Koto Omiloli, Ayobami Olajube, and Olugbenga Anubi
- **Copyright**: Copyright © 2025 Satish Vedula, Koto Omiloli, Ayobami Olajube, and Olugbenga Anubi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.01852 (`arXiv:2507.01852v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization Attribution & License**: Google DeepMind; released under the Apache License 2.0 (`Apache-2.0`).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable mathematical definitions, dynamical models, control laws, propositions, optimization formulations, and benchmark analyses from the compiled LaTeX source (`main.tex`, Sections 2–5, lines 90–417, stopping at `\end{document}` on line 427 and excluding the `\iffalse...\fi` block at lines 380–387) are formalized in `Papers.arxiv_2507_01852` with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Where the preprint exhibits sign, indexing, stability-scope, or parameter-value discrepancies (notably the prime-mover PI law in Section 3.1, the missing factor `l` and `-1/γ` typo plus kernel non-convergence in Section 3.1 Proposition 1, the battery Ohm's law sign convention and estimation objective in Section 3.3, the MPC indexing in Section 4, and the IEEE 9-bus mechanical speed and load-capacity discrepancy in Section 5), the formalization proves exact counterexamples for the literal source expressions alongside repaired mathematical theorems; see `## Formalization Notes` for details. Hardware real-time simulation timings and empirical figure plots from Section 5 are experimental measurements rather than formal mathematical statements; the mathematical equations, parameter settings, RMSE monotonicity under 10%–50% load-altering attacks, and 50% LAA mitigation dispatch are all formalized.

## Module Architecture

| Paper Section | Lean Module | Main Mathematical Content & Declarations |
|:--- |:--- |:--- |
| Section 2 (Notations and Preliminaries) & finite-time helper | [`Papers/arxiv_2507_01852/Preliminaries.lean`](Papers/arxiv_2507_01852/Preliminaries.lean) | $\ell^1/\ell^2$ norm bounds (`norm_le_sum_abs`, `sum_abs_le_sqrt_mul_norm`), $2\times 2$ rotation `skewJ` / `skewJCLM`, finite-time reaching comparison (`sqrt_le_max_zero_exp_sub_div_of_local_ac_deriv_le`, `finiteTimeReachingTime`, `eq_zero_of_finiteTimeReaching`). |
| Section 3.1 (lines 110–147) | [`Papers/arxiv_2507_01852/GeneratorPrimeMover.lean`](Papers/arxiv_2507_01852/GeneratorPrimeMover.lean) | `GenParams`, `IsPosGenParams`, `GenCtrlGains`, speed/torque maps (`genElecSpeed`, `genSyncMechSpeed`, `elecTorque`, `approxElecTorque`), prime-mover PI speed regulator (`IsPrimeMoverDynamics`, `causalPIInput`, `IsCausalPIClosedLoop`, `causalPI_exp_decay_and_tendsto`), literal-PI divergence counterexamples, and Remark 1 derivative filter (`IsDerivFilterState`, `existsUnique_derivFilterState`, `norm_deriv_sub_derivFilterOutput_le`). |
| Section 3.1 (lines 115–199) | [`Papers/arxiv_2507_01852/GeneratorControl.lean`](Papers/arxiv_2507_01852/GeneratorControl.lean) | `IsGenElecDynamics`, `voltageError`, `filteredError`, `regressorY`, `regressorYAdj`, `hasDerivWithinAt_filteredError_openLoop`, closed-loop system `genClosedLoopVF`, `isGenClosedLoop_iff_elec_adaptive`, `genLyapunovFDeriv_genClosedLoopVF`, `prop1_global_existence_boundedness_and_regulation`, `prop1_origin_lyapunov_stable`, and kernel non-convergence witness `prop1_not_asymptotically_stable_origin`. |
| Section 3.2 (lines 201–276) | [`Papers/arxiv_2507_01852/LoadSlidingMode.lean`](Papers/arxiv_2507_01852/LoadSlidingMode.lean) | `LoadParams`, `IsPosLoadParams`, `loadDisturbance`, `loadSlidingManifold`, `loadSlidingFeedback`, `loadSlidingField`, global Filippov solution existence (`exists_loadSlidingSolFrom`), Proposition 2 Lyapunov stability & finite-time reaching (`loadReachingTime`, `loadLyapunov_le_exp_of_loadSlidingSol`, `load_sliding_mode_stability`, `exists_loadSlidingSolFrom_of_bound`), Remark 2 log-ratio bound (`loadReachingTime_log_arg_mem_Ioo`). |
| Sections 3.3–3.4 (lines 279–330) | [`Papers/arxiv_2507_01852/BatteryMicrogrid.lean`](Papers/arxiv_2507_01852/BatteryMicrogrid.lean) | `BatteryParams`, `IsPosBatteryParams`, `batteryVoc`, `batteryCurrent`, `batteryDischargeCurrent`, sign-convention theorems, global Thevenin ODE (`batteryTheveninGlobalSol`, `batteryDischargeTheveninGlobalSol`, closed-form relaxation, energy dissipation), parameter objectives (`batteryParamLeastSquaresObjective_eq_zero_iff`), coupled 7-state AC microgrid ODE (`MicrogridParams`, `MicrogridState`, `IsCoupledMicrogridSol`, `exists_isCoupledMicrogridSol_constOmega`, `hasDerivAt_microgrid_capEnergy`, `hasDerivAt_microgrid_genCapEnergy`), and LAA power-balance compensation (`IsPowerBalanced`, `laa_battery_power_compensation_iff`, `laa_battery_current_compensation_iff`). |
| Section 4 (lines 332–346) | [`Papers/arxiv_2507_01852/PredictiveMPC.lean`](Papers/arxiv_2507_01852/PredictiveMPC.lean) | General `(n, h)` economic-dispatch `MPCParams`, `IsPosMPCParams`, `mpcCost`, `IsMPCFeasible`, affine SoC elimination `mpcSoCFromPower`, `isConvexPolyhedron_mpcFeasibleSet`, `isCompactPolyhedron_mpcFeasibleSet`, `isPolytope_mpcFeasibleSet`, strict convex QP reduction (`mpcQPA`, `mpcQPb`, `mpcQPH`, `mpcQPg`, `isMPCPrimalOpt_iff_isQPPrimalOpt`), `existsUnique_isMPCPrimalOpt`, `isMPCPrimalOpt_iff_exists_isQPKKT`. |
| Section 5 (lines 347–417) | [`Papers/arxiv_2507_01852/IEEE9Bus.lean`](Papers/arxiv_2507_01852/IEEE9Bus.lean) | Benchmark parameters (`ieee9LoadParams`, `ieee9MPCParams`), synchronous speed discrepancy (`ieee9SyncMechSpeed_ne_reported`, `ieee9SyncMechSpeed_mem_Ioo`), load-power vs MPC capacity analysis (`ieee9MPC_pLoadTotal_mem_Icc_of_feasible`, `ieee9MPC_feasibleSet_eq_empty_at_96`), two-generator dispatch (`ieee9GenPairCost_eq_sq_add`, `ieee9GenPairCost_strict_min`), RMSE monotonicity under 10%–50% LAA (`laa_without_battery_rmse_strictMonoOn`), zero-error battery mitigation (`laa_with_battery_zero_tracking_error`), 50% LAA spike mitigation (`ieee9_laa_50_percent_mpc_witness`), and full-system non-vacuity witnesses (`ieee9_unified_benchmark_witness`, `ieee9_full_system_witness`). |
| Umbrella export | [`Papers/arxiv_2507_01852.lean`](Papers/arxiv_2507_01852/) | Re-exports all seven modules under `Papers.arxiv_2507_01852`. |

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system Papers.arxiv_2507_01852`
- `lake exe axioms --module Papers.arxiv_2507_01852`
