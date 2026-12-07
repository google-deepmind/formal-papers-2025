# Incorporating Authority Perception, Economic Status, and Behavioral Response in Infectious Disease Control (`arXiv:2512.23188`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (`v4.36.0`, `module` system) of the mathematical model, empirical survey calibration inequalities, mean-field Nash equilibrium characterization, short-time well-posedness and global-horizon subinterval patching, discrete Euler fixed-point algorithm, four-compartment SIRD extension, and explicit source-statement discrepancy counterexamples from `main_arxiv.tex`.

## Formalization Notes

Formal verification notes and constructive counterexamples (proved strictly under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) for statement discrepancies encountered in the compiled LaTeX source `main_arxiv.tex` (`arXiv:2512.23188`, dated 2025-12-29). All seven discrepancies below are repairable presentation/sign/scope issues (`ErrataCounterexamples.lean` refutes each literal printed claim on the paper's genuine carriers, while the remaining modules prove the sharp corrected statements and all downstream theorems).

---

### 1. Uncontrolled SIR Recovery Rate Typo (`main_arxiv.tex:481`)

- **Source location**: SI Section 1 (`From SIR to Mean Field Game State Transitions`), `main_arxiv.tex:481`.
- **Printed formula**:
  $$\frac{dR}{dt} = \gamma R$$
- **Intended mathematical form**: From the limiting probability ODE $\dot{p}_t(\mathsf{R}) = \gamma p_t(\mathsf{I})$ directly above (`main_arxiv.tex:472`) with $(S, I, R) = (N p_t(\mathsf{S}), N p_t(\mathsf{I}), N p_t(\mathsf{R}))$, the rescaled recovered compartment satisfies $\frac{dR}{dt} = \gamma I$.
- **Lean counterexample**: `Papers.arxiv_2512_23188.erratum_si_line481_dR_ne_gamma_R` constructs the unique uncontrolled SIR solution $p$ on $[0, 1]$ from `calibratedSIRParams.p0 .LF` $= (0.99, 0.01, 0)$ with $\beta = 0.4$, $\gamma = 0.143$, $N = 100$ and proves $R(0) = 0$, $I(0) = 1$, right derivative $\gamma I(0) = 0.143 \neq 0 = \gamma R(0)$, and $\neg\,\mathrm{HasDerivAt}(R, \gamma R(t), t)$ on an initial interval $(0, \delta)$.
- **Formalization**: `uncontrolledSIRDrift_R` and `hasDerivAt_rescaledSIR` in `EpidemicTypes.lean`.

---

### 2. Policy Upper-Bound Admissibility in Assumption `\label{assu:fbode}` (`main_arxiv.tex:502–505` vs. `138, 212`)

- **Source location**: SI Section 2, Assumption `\label{assu:fbode}` (`main_arxiv.tex:502–505`), compared with the Model section (`main_arxiv.tex:138, 212`) and Theorems `\label{the:fbode_sir}` / `\label{the:fbode_sird}` (`main_arxiv.tex:512–513, 925–926`).
- **Printed assumption**:
  $$\lambda^{k,e}: [0, T] \to [0, \bar{\lambda}] \text{ are continuous.}$$
- **Intended mathematical form**: The Model section specifies $\alpha_t^k \in [0, 1]$ and $\lambda_t^{k,e} \in [0, 1]$ (`main_arxiv.tex:138, 212`). Because Theorems `\label{the:fbode_sir}` and `\label{the:fbode_sird}` set $\hat{\alpha}_t^k(\mathsf{I}) = \lambda_t^{k,\mathsf{I}}$ and $\hat{\alpha}_t^k(\mathsf{R}) = \lambda_t^{k,\mathsf{R}}$ for authority followers, admissibility $\hat{\alpha}_t^k(e) \in [0, 1]$ requires $\bar{\lambda} \le 1$ (and nonnegativity $\lambda \ge 0$, satisfied by `IsBoundedContinuousPolicy lam T barLam` with `barLam ≤ 1`).
- **Lean counterexample**: `Papers.arxiv_2512_23188.erratum_si_assu_fbode_barLam_gt_one` shows that for any $T \ge 0$ and $\bar{\lambda} > 1$, the constant policy $\lambda \equiv \bar{\lambda}$ satisfies `IsBoundedContinuousPolicy lam T barLam`, fails `IsContinuousPolicy lam T`, and drives follower target socialization `desiredSocialization`, optimal infected/recovered controls (`optAlpha`, `sirdOptAlpha`), and unclipped susceptible controls (`unclippedAlphaS`, `sirdUnclippedAlphaS`) strictly outside $[0, 1]$.
- **Formalization**: `IsBoundedContinuousPolicy` and `IsBoundedContinuousPolicy.toContinuous` (`hbar : barLam ≤ 1`) in `EpidemicTypes.lean`, bridged through the `_of_boundedPolicy` theorem family across `HJBVerification.lean`, `ExistenceUniqueness.lean`, `SIRPatching.lean`, `DiscreteConvergence.lean`, `SIRDVerification.lean`, `SIRDExistence.lean`, `SIRDPatching.lean`, and `SIRDConvergence.lean`.

---

### 3. Unclipped Optimal Control Formulas (`main_arxiv.tex:511–514`, `main_arxiv.tex:924–927`)

- **Source location**: Main text (`main_arxiv.tex:289–310`), SI Section 2 (`\label{the:fbode_sir}`, `\eqref{eq:alphaS}` and `\eqref{eq:Nu}`, `main_arxiv.tex:511–514`), and SI Section 6 (`\label{the:fbode_sird}`, `\eqref{eq:alphaS_d}` and `\eqref{eq:Nu_d}`, `main_arxiv.tex:924–927`).
- **Printed formulas**:
  $$\hat{\alpha}_t^k(\mathsf{S}) = \lambda_t^{k,\mathsf{S}} + \frac{\beta^k Z_t^k (u_t^k(\mathsf{S}) - u_t^k(\mathsf{I}))}{2 c_\lambda^k}, \qquad \hat{\nu}_t^k = \frac{\kappa^k (u_t^k(\mathsf{S}) - u_t^k(\mathsf{R}))}{2 c_\nu^k}.$$
- **Intended mathematical form**: Because the admissible control domains are $[0, 1]$ for socialization and $[0, V]$ (bounded) or $[0, \infty)$ (unbounded) for vaccination (`main_arxiv.tex:138–139, 582, 606`), minimizing the convex quadratic Hamiltonian over the feasible box yields the projected controls (`optAlphaS`, `optNuBounded`, `optNuUnbounded` and SIRD counterparts), which coincide with the displayed interior first-order expressions only when those expressions lie inside the feasible interval.
- **Lean counterexamples**:
  - `Papers.arxiv_2512_23188.erratum_si_the_fbode_sir_alphaS_lt_zero`: under `calibratedSIRParams` and continuous policy $\lambda \equiv 0$, the unique bounded SIR FBODE equilibrium satisfies `unclippedAlphaS < 0` at $t = 0$ (hence $\notin [0, 1]$ and $\neq$ `optAlphaS`).
  - `Papers.arxiv_2512_23188.erratum_si_the_fbode_sir_nu_gt_V`: under zero-waning calibrated parameters and $\lambda \equiv 1$, for a positive threshold $V \in (0, 1]$, the unique bounded SIR FBODE equilibrium satisfies $V <$ `unclippedNu` at $t = 0$ (hence $\notin [0, V]$ and $\neq$ `optNuBounded`).
  - `Papers.arxiv_2512_23188.erratum_si_the_fbode_sird_alphaS_lt_zero` and `Papers.arxiv_2512_23188.erratum_si_the_fbode_sird_nu_gt_V`: analogous exit counterexamples for the positive-mortality SIRD FBODE system (`calibratedSIRDParams`, $\rho = 0.005$, $\mathcal{D} = 80$).
- **Formalization**: `sirFBODE_bounded_verification`, `sirFBODE_unbounded_verification`, `sirFBODE_interior_unclipped` (`HJBVerification.lean`) and `sirdFBODE_bounded_verification`, `sirdFBODE_unbounded_verification`, `sirdFBODE_interior_unclipped` (`SIRDVerification.lean`).

---

### 4. Backward HJB Differential Inequality and Grönwall Exponential Sign (`main_arxiv.tex:627–647`)

- **Source location**: SI Section 2, Proof of Theorem `\label{the:mfg_nash_existence_uniqueness_SIR}`, Step 1 (`main_arxiv.tex:627–647`).
- **Printed inequalities**:
  $$\frac{d}{dt}\|\Delta u_t\|^2 \le A_1 \|\Delta u_t\|^2 + A_2 \|\Delta p_t\|^2 \implies \|\Delta u_t\|^2 \le A_2 \int_t^T e^{A_1 (t - s)} \|\Delta p_s\|^2\,ds \le A_2 e^{A_1 T}\int_0^T \|\Delta p_s\|^2\,ds.$$
- **Intended mathematical form**: Since $\Delta u_T = 0$ is a terminal condition and $\Delta u$ satisfies a backward ODE, bounding $-\frac{d}{dt}\|\Delta u_t\|^2$ from above (equivalently, $\frac{d}{dt}\|\Delta u_t\|^2 \ge -A_1\|\Delta u_t\|^2 - A_2\|\Delta p_t\|^2$) and applying Grönwall backward from $T$ to $t$ yields the sound bound with exponential kernel $e^{A_1(s - t)} \le e^{A_1 T}$ on $t \le s \le T$. (In addition, line 637 has minor typographic slips writing $\Delta u_t^t(\mathsf{I})$ and $u_t^k(\mathsf{R})$ for $\Delta u_t^k(\mathsf{I})$ and $\Delta u_t^k(\mathsf{R})$.)
- **Lean counterexamples**:
  - `Papers.arxiv_2512_23188.erratum_si_line627_step1_forward_ineq_violated` (and calibrated instantiation `erratum_si_line627_calibrated`): for arbitrary $A_1, A_2, T > 0$ (and specifically `sirHJBDriftLip calibratedSIRParams 1`, `4 * maxBeta calibratedSIRParams * sirValueBound calibratedSIRParams 1 1`, `sirShortTimeBound calibratedSIRParams 1 / 2`), linear $f(t) = (2 A_2 e^{A_1 T} + 1)(T - t)$ with $g \equiv 1$ satisfies $f(T) = 0$ and $f'(t) \le A_1 f(t) + A_2 g(t)$ on $[0, T]$, yet $f(0)$ strictly exceeds both printed right-hand sides.
  - `Papers.arxiv_2512_23188.erratum_si_line647_wrong_exp_sign` (and calibrated instantiation `erratum_si_line647_calibrated`): even under the sharp backward equality $f'(t) = -(A_1 f(t) + A_2 g(t))$ with $f(T) = 0$ and $g \equiv 1$, the printed kernel $e^{A_1(0 - s)}$ strictly underestimates $f(0) = \frac{A_2}{A_1}(e^{A_1 T} - 1)$ whenever $A_1, A_2, T > 0$.
- **Formalization**: Time-reversed backward HJB Grönwall estimates `norm_backwardHJBSol_sub_le` (`SIRStability.lean`) and `norm_sirdBackwardHJBSol_sub_le` (`SIRDStability.lean`), completing the contraction proof of `existsUnique_boundedSIRFBODESolution` (`ExistenceUniqueness.lean`) and `existsUnique_boundedSIRDFBODESolution` (`SIRDExistence.lean`).

---

### 5. Survey Respondent Total Mismatch (`main_arxiv.tex:708` vs. Table `table:groups`)

- **Source location**: SI Section 4 (`Population Structure and Model Parameterization`), `main_arxiv.tex:708` and Table `table:groups` (`main_arxiv.tex:717–722`).
- **Printed statement**: Line 708 states *"Following these exclusions, 8,991 respondents remained for analysis."* However, the six respondent counts listed in Table `table:groups` are `802`, `953`, `822`, `901`, `1012`, and `954`, whose sum is `5444`—and every percentage in Table `table:groups` (`14.7%`, `17.5%`, `15.1%`, `16.6%`, `18.6%`, `17.5%`) is computed with denominator `5444`.
- **Lean verification**: `Papers.arxiv_2512_23188.erratum_si_line708_group_total_mismatch` proves `surveyTotalCount = 5444 ≠ 8991`, shows `5444 / 8991 < 0.61`, verifies that all six printed percentages agree with `(100 * count / 5444)` within `0.05%`, and shows `100 * 802 / 8991` differs from `14.7%` by more than `5%`.
- **Formalized calibration**: `surveyTotalCount_eq`, `sum_surveyGroupWeight_eq_one` in `SurveyCalibration.lean`.

---

### 6. SIRD Authority-Follower Objective Targets (`main_arxiv.tex:914–915`)

- **Source location**: SI Section 6 (`Model and Equilibrium Characterization`), `main_arxiv.tex:914–915`.
- **Printed formula**: The displayed equation immediately following *"cost functional for an individual who is authority follower $k\in\{\lf, \mf, \hf\}$"* prints the indifferent socialization targets $1$ and $\xi_{\mathsf{I}}$ instead of $\lambda_t^{k,\mathsf{S}}$, $\lambda_t^{k,\mathsf{I}}$, $\lambda_t^{k,\mathsf{R}}$. Notice that the surrounding prose (`main_arxiv.tex:911`, *"The individual objectives of the individuals in states $\sS, \sI$, and $\sR$ stays the same"*) and Theorem `\label{the:fbode_sird}` (`main_arxiv.tex:924–926, 939`) use $\lambda_t^{k,e}$ for authority followers.
- **Lean counterexample**: `Papers.arxiv_2512_23188.erratum_si_line914_follower_objective_targets` evaluates group `.LF` under `strictPolicy` ($\lambda = 0.6$), $\alpha \equiv 0.6$, $\nu \equiv 0$, $z \equiv 0$ starting from state `.S`, proving that `sirdExpectedCost` equals `0` whereas the printed expression with targets $1, \xi_{\mathsf{I}}$ equals `0.16 ≠ 0`.
- **Formalization**: `sirdRunningCost` and `sirdExpectedCost` in `SIRDModel.lean` use `runningCost P.base lam`.

---

### 7. SIRD Terminal Condition Quantifier Slip (`main_arxiv.tex:950`)

- **Source location**: SI Section 6, Theorem `\label{the:fbode_sird}` (`\eqref{eq:FBODE_sird}`), `main_arxiv.tex:950`.
- **Printed equation**:
  $$u_T^k(e) = 0, \quad \forall e \in \{\mathsf{S}, \mathsf{I}, \mathsf{R}\}, \quad u_T^k(e) = \mathcal{D}^k, \quad p_0^k(e) = p^k(e), \quad \forall e \in \{\mathsf{S}, \mathsf{I}, \mathsf{R}, \mathsf{D}\}.$$
- **Intended mathematical form**: The second condition omits $e = \mathsf{D}$ (`u_T^k(\mathsf{D}) = \mathcal{D}^k`); read literally with $\forall e \in \{\mathsf{S}, \mathsf{I}, \mathsf{R}, \mathsf{D}\}$, it contradicts $u_T^k(e) = 0$ on $\{\mathsf{S}, \mathsf{I}, \mathsf{R}\}$ whenever $\mathcal{D}^k \neq 0$ (e.g., $\mathcal{D}^k = 80$ in the baseline SIRD calibration).
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2512_23188.erratum_si_line950_terminal_condition_contradiction` proves non-existence of any terminal vector $u : \mathrm{SIRDState} \to \mathbb{R}$ satisfying both conditions simultaneously under `calibratedSIRDParams`, alongside consistency of `sirdTerminalValue calibratedSIRDParams k`.
- **Formalization**: `sirdTerminalValue` (`SIRDVerification.lean`), mapping `.D ↦ P.deathCost k` and `.S, .I, .R ↦ 0`.

## Source & Attribution

- **Title**: *Incorporating Authority Perception, Economic Status, and Behavioral Response in Infectious Disease Control*
- **Author(s)**: Huaning Liu, Junke Yang, Soren L. Larsen, Pamela P. Martinez, Gokce Dayanikli
- **Copyright**: Copyright © 2025 Huaning Liu, Junke Yang, Soren L. Larsen, Pamela P. Martinez, Gokce Dayanikli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.23188 (`arXiv:2512.23188v1`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Reused Carriers

- **Namespace & Reused Carriers**: All declarations live inside `namespace Papers.arxiv_2512_23188`, reusing canonical compartmental ODE, Markov rate-evolution, Carathéodory, box-constrained control, game-theory, matrix-norm, and two-sided Grönwall machinery from `Mathlib`, `TauCeti`, and `PaperLib` (`PaperLib.Analysis.ODE.Compartmental`, `PaperLib.Analysis.ODE.Caratheodory`, `PaperLib.Probability.MarkovProcess.RateEvolution`, `PaperLib.Optimization.GameTheory.Basic`, `PaperLib.Optimization.Control.BoxControl`, `TauCeti.Analysis.ODE.Gronwall.TwoSided`, `TauCeti.Analysis.Matrix.Normed`).
- **Scope**: Formalizes every mathematical assumption, theorem, remark construction, discrete fixed-point algorithm, SIRD theoretical and algorithmic extension (`\label{the:fbode_sird}`, subinterval patching, and SIRD Algorithm 1), and empirical survey calibration inequality in `main_arxiv.tex`. Empirical PDE/ODE solver plots (`plots_arxiv/SIR_plots`, `plots_arxiv/SIRD_plots`) and their numerical-simulation commentary are out of formal theorem scope, while seven statement discrepancies found in the compiled TeX are formalized with adjusted formulations and constructive standard-Lean-axioms counterexamples in `## Formalization Notes`.

## Module Inventory

| Module | Role & Main Declarations |
|:--- |:--- |
| [Papers/arxiv_2512_23188.lean](Papers/arxiv_2512_23188/) | Top-level `module` entry exporting all 19 sub-modules |
| [EpidemicTypes.lean](Papers/arxiv_2512_23188/EpidemicTypes.lean) | `SIRState`, `IncomeTier`, `AuthorityPerception`, `PopulationGroup`, `EpidemicParams`, `IsAdmissibleParams`, `IsContinuousPolicy`, `IsBoundedContinuousPolicy`, `IsBoundedContinuousPolicy.toContinuous`, `desiredSocialization`, `runningCost`, `uncontrolledSIRGenerator`, `existsUnique_uncontrolledSIRSol`, `hasDerivAt_rescaledSIR` |
| [SurveyCalibration.lean](Papers/arxiv_2512_23188/SurveyCalibration.lean) | Survey counts (`surveyTotalCount = 5444`), Table `table:costVac`/`table:behav`/`table:behsick` inequalities (`behavSickYesCount_pos`, `behavChangeYes_pooled_comparison`), `calibratedContactMatrix`, `calibratedSIRParams`, `permissivePolicy`, `adaptivePolicy`, `strictPolicy`, six sensitivity regimes, `sensitivity_param_comparisons` |
| [ControlledCTMC.lean](Papers/arxiv_2512_23188/ControlledCTMC.lean) | `IsAdmissibleSIRControl`, `IsBoundedSIRControl`, `aggregateInfectedSocialization`, `finitePopInfectionPressure_eq_aggregateInfectedSocialization`, `controlledSIRGenerator`, `agentStateFlow`, `expectedCostFrom`, `expectedCost` |
| [EquilibriumGame.lean](Papers/arxiv_2512_23188/EquilibriumGame.lean) | Expected-cost integrability, `expectedCost_eq_sum_expectedCostFrom`, `IsBestResponseControl`, `IsBoundedBestResponseControl`, `IsMFGNashEquilibrium`, `IsBoundedMFGNashEquilibrium`, `GameTheory.IsNashEquilibriumOn` bridges, separation witnesses |
| [SIRHamiltonian.lean](Papers/arxiv_2512_23188/SIRHamiltonian.lean) | `sirHamiltonian`, `unclippedAlphaS`, `optAlphaS`, `optAlpha`, `unclippedNu`, `optNuBounded`, `optNuUnbounded`, Hamiltonian minimization, `sirHJBDriftBounded`, `sirHJBDriftUnbounded`, `IsBoundedSIRFBODESolution`, `IsSIRFBODESolution` |
| [HJBVerification.lean](Papers/arxiv_2512_23188/HJBVerification.lean) | `valueFun`, `boundedValueFun`, `hjb_verification_bounded_eq`, `hjb_verification_unbounded_eq`, `sirFBODE_bounded_verification`, `_of_boundedPolicy`, `sirFBODE_unbounded_verification`, `_of_boundedPolicy`, `sirFBODE_interior_unclipped`, coupled FBODE witnesses |
| [DiscreteAlgorithm.lean](Papers/arxiv_2512_23188/DiscreteAlgorithm.lean) | Euler mesh `gridTime`, `discreteOptAlphaS`, `discreteOptNuBounded`, `eulerForwardSIRSweep`, `eulerBackwardSIRSweep`, `algoVaccStep`, continuous and discrete peak/disparity metrics |
| [SIRStability.lean](Papers/arxiv_2512_23188/SIRStability.lean) | Parameter extrema, `sirValueBound`, Step 0 Lipschitz bounds, Step 1 `existsUnique_backwardHJBSol_on_Icc` & time-reversed Grönwall stability `norm_backwardHJBSol_sub_le`, `sirShortTimeBound`, `IsSubintervalBoundedSIRFBODESolution` |
| [ExistenceUniqueness.lean](Papers/arxiv_2512_23188/ExistenceUniqueness.lean) | Step 2 `sirSubintervalSweep` Banach contraction, `existsUnique_subinterval_boundedSIRFBODESolution`, `existsUnique_boundedSIRFBODESolution`, `exists_boundedMFGNashEquilibrium_shortTime`, `_of_boundedPolicy` variants, `calibratedSIRParams_shortTime_equilibrium` |
| [SIRPatching.lean](Papers/arxiv_2512_23188/SIRPatching.lean) | `patch_subinterval_boundedSIRFBODESolution`, `patch_partition_boundedSIRFBODESolution`, `exists_boundedMFGNashEquilibrium_of_patched_partition`, `_of_boundedPolicy` variants, `exists_patched_beyond_shortTime_witness` |
| [DiscreteConvergence.lean](Papers/arxiv_2512_23188/DiscreteConvergence.lean) | `discreteAlgoDomain`, CFL invariance (`mapsTo_algoVaccStep`), `dist_algoVaccStep_le`, `existsUnique_fixedPoint_algoVaccStep`, `existsUnique_fixedPoint_algoVaccStep_of_boundedPolicy`, `algoVaccStep_finite_termination`, `fixedPoint_algoVaccStep_euler_equations`, `calibratedSIRParams_algoVaccStep_convergence` |
| [SIRDModel.lean](Papers/arxiv_2512_23188/SIRDModel.lean) | `SIRDState`, `sirToSIRD`, `SIRDParams`, `IsAdmissibleSIRDParams`, `calibratedSIRDParams`, `lowMortalitySIRDParams`, `zeroDeathCostSIRDParams`, `controlledSIRDGenerator`, `sirdStateFlow_D_mono`, `sirdExpectedCost`, SIRD Nash bridges |
| [SIRDVerification.lean](Papers/arxiv_2512_23188/SIRDVerification.lean) | `sirdTerminalValue`, `sirdHamiltonian`, `sirdOptAlpha`, `sirdOptNuBounded`, `sirdOptNuUnbounded`, `sirdFBODE_bounded_verification`, `sirdFBODE_unbounded_verification`, `_of_boundedPolicy` variants, `sirdFBODE_interior_unclipped`, `isBoundedSIRDFBODESolution_of_sir`, positive-mortality witness |
| [SIRDStability.lean](Papers/arxiv_2512_23188/SIRDStability.lean) | `maxDeathCost`, `sirdValueBound`, Step 0 SIRD Lipschitz bounds, Step 1 `existsUnique_sirdBackwardHJBSol_on_Icc` & `norm_sirdBackwardHJBSol_sub_le`, `sirdShortTimeBound`, `IsSubintervalBoundedSIRDFBODESolution` |
| [SIRDExistence.lean](Papers/arxiv_2512_23188/SIRDExistence.lean) | `existsUnique_subinterval_boundedSIRDFBODESolution`, `existsUnique_boundedSIRDFBODESolution`, `exists_boundedSIRDMFGNashEquilibrium_shortTime`, `_of_boundedPolicy` variants, `calibratedSIRDParams_shortTime_equilibrium` |
| [SIRDPatching.lean](Papers/arxiv_2512_23188/SIRDPatching.lean) | `patch_subinterval_boundedSIRDFBODESolution`, `patch_partition_boundedSIRDFBODESolution`, `exists_boundedSIRDMFGNashEquilibrium_of_patched_partition`, `_of_boundedPolicy` variants, `exists_sird_patched_beyond_shortTime_witness` |
| [SIRDAlgorithm.lean](Papers/arxiv_2512_23188/SIRDAlgorithm.lean) | SIRD Euler sweeps `eulerForwardSIRDSweep`, `eulerBackwardSIRDSweep` (`sirdTerminalValue`), `algoVaccSIRDStep`, `existsUnique_fixedPoint_algoVaccSIRD`, `algoVaccSIRD_finite_termination`, positive-mortality fixed-point witnesses, continuous/discrete SIRD mortality & infection metrics |
| [SIRDConvergence.lean](Papers/arxiv_2512_23188/SIRDConvergence.lean) | `discreteSIRDAlgoDomain`, CFL invariance (`mapsTo_algoVaccSIRDStep`), `dist_algoVaccSIRDStep_le`, `existsUnique_fixedPoint_algoVaccSIRDStep`, `_of_boundedPolicy`, `algoVaccSIRDStep_finite_termination`, `fixedPoint_algoVaccSIRDStep_euler_equations`, `calibratedSIRDParams_algoVaccSIRDStep_convergence` |
| [ErrataCounterexamples.lean](Papers/arxiv_2512_23188/ErrataCounterexamples.lean) | Thirteen verified counterexample theorems covering all seven statement discrepancies in `main_arxiv.tex` (`## Formalization Notes`) |

## Source Correspondence

| Compiled Source Item (`main_arxiv.tex`) | Lean Formalization | Notes |
|:--- |:--- |:--- |
| Model & SI Sec. 1 (L125–273, L446–494) | `EpidemicTypes`, `ControlledCTMC`, `EquilibriumGame` | Uncontrolled SIR limit (with line 481 repair logged in `## Formalization Notes`), finite-population `Z_t^k`, CTMC flows, Nash bridge |
| SI Sec. 2 Assumption `\label{assu:fbode}` (L502–505, cf. L138, 212) | `IsContinuousPolicy`, `IsBoundedContinuousPolicy`, `IsBoundedContinuousPolicy.toContinuous` | Continuous policy paths `[0, T] → [0, \bar{λ}]` with `\bar{λ} ≤ 1` (`_of_boundedPolicy` bridges across SIR/SIRD/algorithm; `\bar{λ} > 1` refuted in `## Formalization Notes`) |
| Main text (L282–332) & SI Sec. 2 Theorem `\label{the:fbode_sir}` (L507–592) | `sirFBODE_bounded_verification`, `sirFBODE_unbounded_verification`, `_of_boundedPolicy`, `sirFBODE_interior_unclipped` | Box-projected optimal controls on `[0, 1] × [0, V]` / `[0, ∞)` and interior agreement (`## Formalization Notes`) |
| SI Sec. 2 Theorem `\label{the:mfg_nash_existence_uniqueness_SIR}` (L594–669) | `existsUnique_boundedSIRFBODESolution`, `exists_boundedMFGNashEquilibrium_shortTime`, `_of_boundedPolicy` | Time-reversed backward HJB Grönwall stability in `SIRStability` (`## Formalization Notes`) |
| SI Sec. 2 Remark `Numerical benefit` (L599–601) | `patch_subinterval_boundedSIRFBODESolution`, `patch_partition_boundedSIRFBODESolution`, `exists_boundedMFGNashEquilibrium_of_patched_partition`, `_of_boundedPolicy` | Global-horizon recursive backward-forward gluing on `[0, T]` beyond `sirShortTimeBound` |
| Main text (L334–345) & SI Sec. 3 Algorithm `\label{algo:vacc}` (L671–698) | `algoVaccStep`, `existsUnique_fixedPoint_algoVaccStep`, `_of_boundedPolicy`, `algoVaccStep_finite_termination`, `fixedPoint_algoVaccStep_euler_equations`, metrics | Euler sweeps, Banach contraction under CFL + small-horizon conditions, finite loop termination, continuous/discrete metrics |
| SI Sec. 4 & 5 Survey Tables & Parameterization (L700–892) | `SurveyCalibration`, `behavSickYesCount_pos`, `behavChangeYes_pooled_comparison`, `erratum_si_line708_group_total_mismatch` | Respondent total `5444` vs. prose `8,991` (`## Formalization Notes`), rate orderings, pooled `51.9% vs. 34.0%`, contact matrix, parameter regimes |
| SI Sec. 6 SIRD Theorem `\label{the:fbode_sird}` & Extensions (L894–958) | `SIRDModel`, `SIRDVerification`, `SIRDStability`, `SIRDExistence`, `SIRDPatching`, `SIRDAlgorithm`, `SIRDConvergence` | Terminal cost `D^k`, corrected follower objective & `u_T(D) = D^k` (`## Formalization Notes`), SIR reduction, short-time existence, global `N`-subinterval SIRD patching, and SIRD Algorithm 1 (`algoVaccSIRDStep`, `calibratedSIRDParams_algoVaccSIRDStep_convergence`) |

## Verification

Verified on the frozen `HEAD` commit with zero `sorry`s, all files ≤ 1,490 lines, and all non-`import` lines ≤ 100 columns using:
- `lake build`
- `lake exe runLinter --no-build`
- `lake env .lake/build/bin/module-system 'Papers.arxiv_2512_23188'`
- Zero `sorry`s, standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), and full module-system compliance.
