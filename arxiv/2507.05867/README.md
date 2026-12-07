# Assessing Linear Control Strategies for Zero-Speed Fin Roll Damping (`arXiv:2507.05867v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two minor, repairable factor-of-$2$ algebraic discrepancies identified while
formalizing Nikita Savin, Elena Ambrosovskaya, Dmitry Romaev, and Anton Proskurnikov,
*Assessing Linear Control Strategies for Zero-Speed Fin Roll Damping* (`arXiv:2507.05867v1`).
Both discrepancies are isolated algebraic convention slips; after applying the adjusted formulations below,
all downstream control-design, identification, and incremental stability results hold as stated.

### 1. Factor of $2$ Between Linearized Damping $f_d(\dot\theta) = N_\theta \dot\theta$, $\nu_\theta = N_\theta / (J_{xx} \omega_0)$, and Equation (3)

* **Source location (`arXiv:2507.05867v1`)**: Section 2.1 (*Vessel Roll Dynamics*),
  `main_LONG.tex`, lines 84–112, Equation (1), item (b),
  Equation (3), and the display defining $\omega_0^2$ and $\nu_\theta$.
* **Source statement**: Starting from the nonlinear roll equation (Eq. (1))
  $$J_{xx} \ddot\theta + f_d(\dot\theta) + m g l(\theta) = M_w(t) + M_u(t),$$
  items (a)–(b) substitute $l(\theta) \approx h_\theta \theta$ and
  $f_d(\dot\theta) \approx N_\theta \dot\theta$ to obtain the normalized linear roll equation
  (Eq. (3)):
  $$\ddot\theta + 2 \nu_\theta \omega_0 \dot\theta + \omega_0^2 \theta = \frac{1}{J_{xx}}(M_u(t) + M_w(t)),$$
  followed by the parameter definitions
  $$\omega_0^2 = \frac{m g h_\theta}{J_{xx}}, \qquad \nu_\theta = \frac{N_\theta}{J_{xx} \omega_0}.$$
* **Discrepancy explanation**: Under the standing physical assumptions $J_{xx} > 0$, $\omega_0 > 0$,
  and $N_\theta > 0$, substituting $\nu_\theta = N_\theta / (J_{xx} \omega_0)$ into the damping
  term of Eq. (3) yields
  $$2 \nu_\theta \omega_0 \dot\theta = \frac{2 N_\theta}{J_{xx}} \dot\theta,$$
  whereas dividing Eq. (1) with $f_d(\dot\theta) = N_\theta \dot\theta$ by $J_{xx}$ yields
  $$\frac{N_\theta}{J_{xx}} \dot\theta \neq \frac{2 N_\theta}{J_{xx}} \dot\theta$$
  whenever $\dot\theta(t) \neq 0$. Either $\nu_\theta$ should be defined as
  $\nu_\theta = N_\theta / (2 J_{xx} \omega_0)$ (keeping $f_d(\dot\theta) = N_\theta \dot\theta$),
  or the linearized damping moment should carry the factor of $2$ from Eq. (2)
  ($f_d(\dot\theta) = 2 N_\theta \dot\theta$, keeping $\nu_\theta = N_\theta / (J_{xx} \omega_0)$).
* **Formalized counterexample and amended statements**:
  * [`Papers.arxiv_2507_05867.not_satisfiesRollDynamics_linear_iff_normalized_literal`](Papers/arxiv_2507_05867/RollModel.lean)
    and [`Papers.arxiv_2507_05867.satisfiesRollDynamics_linear_counterexample`](Papers/arxiv_2507_05867/RollModel.lean)
    prove that under $J_{xx}, \omega_0, N_\theta \ne 0$ and $\dot\theta(t) \ne 0$ (and explicitly on
    the twice-differentiable trajectory $\theta(t) = t$ with $J_{xx} = m = g = h_\theta = N_\theta =
    \omega_0 = \nu_\theta = 1$), Eq. (1) with the literal Section 2.1 formulas cannot simultaneously
    satisfy Eq. (3).
  * [`Papers.arxiv_2507_05867.satisfiesRollDynamics_linear_iff_normalized_of_half_damping`](Papers/arxiv_2507_05867/RollModel.lean)
    and [`Papers.arxiv_2507_05867.satisfiesRollDynamics_linear_iff_normalized`](Papers/arxiv_2507_05867/RollModel.lean)
    prove both adjusted formulations establishing exact equivalence between Eq. (1) and Eq. (3).

### 2. Factor of $2$ Between Incremental Slope $k_f = 2 k_{02} \omega_{f,\max}$ and Origin Secant Ratio $h_{\max}/\omega_{f,\max}$ in Equation (10)

* **Source location (`arXiv:2507.05867v1`)**: Section 3.2 (*Accounting for System Nonlinearities*),
  `main_LONG.tex`, lines 259–267, unnumbered saturation display and
  Equation (10).
* **Source statement**: After introducing the quadratic zero-speed fin torque
  $m_u(t) \approx k_{02} \omega_f(t)|\omega_f(t)|$ with $k_{02} > 0$ (Eq. (9), )
  and its saturation level outside $[-\omega_{f,\max}, \omega_{f,\max}]$,
  $$h_{\max} := k_{02} \omega_{f,\max}^2,$$
  Equation (10) states the slope restriction for the saturated rate-moment
  curve $h(\omega_f)$ as
  $$0 \le \frac{h(\omega_1) - h(\omega_2)}{\omega_1 - \omega_2} \le k_f := 2 k_{02} \omega_{f,\max} = \frac{h_{\max}}{\omega_{f,\max}}.$$
* **Discrepancy explanation**: Under the standing physical assumptions $k_{02} > 0$,
  $\omega_{f,\max} > 0$, and $h_{\max} = k_{02} \omega_{f,\max}^2$:
  1. Dividing $h_{\max} = k_{02} \omega_{f,\max}^2$ by $\omega_{f,\max}$ yields
     $$\frac{h_{\max}}{\omega_{f,\max}} = k_{02} \omega_{f,\max} = \frac{1}{2} k_f \neq 2 k_{02} \omega_{f,\max},$$
     whereas the incremental slope bound $k_f := 2 k_{02} \omega_{f,\max}$ satisfies
     $$k_f = 2 k_{02} \omega_{f,\max} = \frac{2 h_{\max}}{\omega_{f,\max}}.$$
  2. Geometrically (as illustrated in Figure 3, ), the ratio
     $h_{\max}/\omega_{f,\max} = k_{02} \omega_{f,\max}$ is the slope of the dashed secant line
     connecting the origin $(0, 0)$ to the saturation corner $(\omega_{f,\max}, h_{\max})$ (which
     bounds the origin sector ratio $0 \le h(\omega_f)/\omega_f \le h_{\max}/\omega_{f,\max}$),
     whereas $k_f = 2 k_{02} \omega_{f,\max} = 2 h_{\max}/\omega_{f,\max}$ is the maximum
     derivative $\frac{d}{d\omega_f}(k_{02} \omega_f |\omega_f|)\big|_{\omega_f = \omega_{f,\max}}
     = 2 k_{02} \omega_{f,\max}$ represented by the steeper solid line in Figure 3. On the
     subinterval $[\omega_{f,\max}/2, \omega_{f,\max}]$, the difference quotient of the saturated
     quadratic drag curve $h(\omega_f)$ equals $\frac{3}{2} k_{02} \omega_{f,\max} =
     \frac{3}{2} (h_{\max}/\omega_{f,\max}) > h_{\max}/\omega_{f,\max}$.
* **Formalized counterexample and amended statements**:
  * [`Papers.arxiv_2507_05867.maxTorqueSlope_ne_maxZeroSpeedTorque_div`](Papers/arxiv_2507_05867/Controller.lean),
    [`Papers.arxiv_2507_05867.saturatedZeroSpeedTorque_exceeds_secant_slope`](Papers/arxiv_2507_05867/Controller.lean),
    [`Papers.arxiv_2507_05867.saturatedZeroSpeedTorque_model_counterexample`](Papers/arxiv_2507_05867/Controller.lean), and
    [`Papers.arxiv_2507_05867.not_slopeRestricted_secant_saturatedZeroSpeedTorque`](Papers/arxiv_2507_05867/Controller.lean)
    prove that for all $k_{02} > 0$ and $\omega_{f,\max} > 0$ (and concretely for the benchmark
    vessel parameters $k_{02} = 0.1078$ and $\omega_{f,\max} = 35\pi/180\text{ rad/s}$),
    $2 k_{02} \omega_{f,\max} \neq h_{\max}/\omega_{f,\max}$ and the saturated quadratic drag curve
    is not slope-restricted by $h_{\max}/\omega_{f,\max}$.
  * [`Papers.arxiv_2507_05867.maxTorqueSlope_eq_two_mul_maxZeroSpeedTorque_div`](Papers/arxiv_2507_05867/Controller.lean),
    [`Papers.arxiv_2507_05867.saturatedZeroSpeedTorque_slope_bound_ordered`](Papers/arxiv_2507_05867/Controller.lean),
    [`Papers.arxiv_2507_05867.saturatedZeroSpeedTorque_diff_quotient_bounds`](Papers/arxiv_2507_05867/Controller.lean),
    [`Papers.arxiv_2507_05867.saturatedZeroSpeedTorque_secant_bounds`](Papers/arxiv_2507_05867/Controller.lean), and
    [`Papers.arxiv_2507_05867.slopeRestricted_saturatedZeroSpeedTorque`](Papers/arxiv_2507_05867/Controller.lean)
    prove both the sharp global incremental slope restriction with
    $k_f = 2 k_{02} \omega_{f,\max} = 2 h_{\max}/\omega_{f,\max}$ and the origin secant sector
    bound $0 \le h(\omega_f)/\omega_f \le h_{\max}/\omega_{f,\max}$.

## Source & Attribution

- **Title**: *Assessing Linear Control Strategies for Zero-Speed Fin Roll Damping*
- **Author(s)**: Nikita Savin, Elena Ambrosovskaya, Dmitry Romaev, Anton Proskurnikov
- **Copyright**: Copyright © 2025 Nikita Savin, Elena Ambrosovskaya, Dmitry Romaev, Anton Proskurnikov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.05867 (`arXiv:2507.05867v1`); DOI: https://doi.org/10.1016/j.ifacol.2025.11.729; IFAC-PapersOnLine, 2025, Volume 59, Issue 22, Pages 776-781
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This directory contains a Lean 4 formalization of `arXiv:2507.05867v1`, proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms. Every mathematical
model, definition, lemma, corollary, identification formulation, and analytical verification claim in
Sections 2–4 of the paper is formalized; empirical hardware-in-the-loop (HIL) testbench waveforms
and phase-portrait plots (Figs. 5, 7, and 9) are experimental visualizations rather than
mathematical theorems, while their underlying vessel parameters, calibration schedules, Nyquist
criteria, and 10-harmonic periodic wave entrainment guarantees are formally verified.

1. **Vessel Roll Dynamics, Fin Actuation, and Wave Disturbances (Section 2)**:
   - Nonlinear roll dynamics (Eq. (1)) with parametric quadratic-linear roll damping
     $f_d(\dot\theta) = 2 N_1 \dot\theta + N_2 |\dot\theta| \dot\theta$ (Eq. (2)), oddness,
     dissipativity, monotonicity, and exact half-period and full-period fundamental Fourier sine
     projection formulas for harmonic linearization (describing-function method).
   - Analysis of the linearized roll dynamics and normalized damped-pendulum roll equation
     $\ddot\theta + 2 \nu_\theta \omega_0 \dot\theta + \omega_0^2 \theta =
     (M_u(t) + M_w(t)) / J_{xx}$ (Eq. (3)), including a differentiable counterexample and both
     adjusted formulations for the factor-of-$2$ discrepancy in Section 2.1 (see `## Formalization Notes`).
   - Fin control moment decomposition $M_u = M_{\mathrm{lift}} + M_{\mathrm{zero}}$ (Eq. (4)),
     full-follow-up (FFU) electrohydraulic actuator rate law with deadband $\Delta$, slew-rate clamp
     $\omega_{f,\max}$, output angle clamp $\delta_{f,\max}$, and full-stroke travel time (Eq. (5),
     Fig. 2), plus the first-order inner-loop actuator ODE $\dot\delta_f = (u - \delta_f) / T_\delta$
     (Eq. (6)).
   - Polyharmonic wave disturbance model $M_w(t) = m g h_\theta \sum_{i=1}^N b_i \sin(\omega_i t +
     \varphi_i)$ with continuity, uniform amplitude bounds, and periodicity under commensurate
     harmonic frequencies.

2. **Linear Control Design and Saturated Zero-Speed Drag Nonlinearity (Sections 3.1–3.2)**:
   - Proposed linear fin-angle command law
     $u(t) = (1 - T_\delta c)\delta_f(t) - T_\delta (k_p \theta(t) + k_d \dot\theta(t))$ (Eq. (7))
     and its exact equivalence under first-order actuator dynamics with the damped fin-angle ODE
     $\dot\delta_f(t) + c \delta_f(t) = \omega_f^*(t) := -k_p \theta(t) - k_d \dot\theta(t)$
     (Eq. (8)), together with forward-invariant fin-angle and fin-rate saturation-avoidance bounds.
   - Saturated zero-speed drag rate-moment curve $h(\omega_f)$ (Eq. (9)–(10), Fig. 3), its
     describing-function gain (Section 3.4), global amplitude bound $|h(\omega_f)| \le h_{\max}$,
     sharp global slope restriction on $[0, k_f]$ with $k_f = 2 k_{02} \omega_{f,\max} =
     2 h_{\max}/\omega_{f,\max}$, origin secant sector bound $0 \le h(\omega_f)/\omega_f \le
     h_{\max}/\omega_{f,\max}$, and counterexample/repair for the Eq. (10) factor-of-$2$
     discrepancy (see `## Formalization Notes`).

3. **Closed-Loop Lur'e Realization, Circle Criterion, and Gain-Tuning Properties (Sections 3.2–3.4)**:
   - Exact equivalence (including `HasDerivAt` differentiable trajectory bridge) between the coupled
     scalar closed-loop roll–fin equations (Eq. (11), Fig. 4) and the 3-state SISO Lur'e system
     $\dot x = A x + B_h h(C x) + B_w m_w(t)$ on `Fin 3 → ℝ` (Eq. (12)) with state
     $x = (\theta, \dot\theta, \delta_f)^\top$ and output $y = \dot\delta_f = -k_p \theta - k_d
     \dot\theta - c \delta_f$.
   - Gain-independent boundedness of $(\theta, \dot\theta)$ under bounded saturated torque and
     bounded wave disturbance, yielding rigorous small-gain saturation avoidance for
     $(\delta_f, \dot\delta_f)$ (Section 3.2).
   - Characteristic determinant factorization $\det(sI - A) = (s + c)(s^2 + 2 n_\theta s +
     \omega_0^2)$, unconditional Hurwitz stability of $A$ for $\omega_0, n_\theta, c > 0$, general
     complex transfer function $W(s) = C(sI - A)^{-1} B_h$ for all non-pole $s \in \mathbb{C}$, and
     exact imaginary-axis frequency response $C(j\omega I - A)^{-1} B_h = -\tilde W(j\omega)$
     (Eq. (14)).
   - General SISO Lur'e incremental circle criterion (Lemma 1, Eq. (12)–(13)) with arbitrary input
     matrix $B_w$, establishing pointwise differential Lyapunov decay $\frac{d}{dt} V(\Delta x) \le
     -\varepsilon V(\Delta x)$, integrated quadratic decay, `sSup`-form incremental and origin
     input-to-state stability (ISS), unique unforced equilibrium convergence, periodic entrainment,
     and linear-gain specialization ($h(y) = ky$, $k \in [0, k_f]$).
   - Closed-loop roll–fin Corollary 2 (Eq. (14)) in both state-space and direct scalar-trajectory
     forms, linearity of $\mathrm{Re}\,\tilde W(j\omega)$ in $(k_p, k_d)$, convexity of
     `feasibleRollGainSet` for fixed $c > 0$, small-gain feasibility around $(0, 0)$, and
     feasibility under proportional gain reduction $(\lambda k_p, \lambda k_d)$.

4. **Ship Particulars, Least-Squares Identification, and Tuned-Gain Verification (Section 4)**:
   - Vessel and fin particulars (Table 1) and analytical harmonic comparison of speed-quadratic
     lift moment versus speed-independent non-harmonic zero-speed drag moment (Fig. 6).
   - Open-loop roll identification model (Eq. (15)), 3-parameter zero-speed and 4-parameter
     full-speed linear regressors, normal-equation Pythagorean decomposition, global least-squares
     optimality, unique parameter recovery under positive-definite Gram matrices $X^\top X$,
     benchmark and identified parameter sets (Table 2), and the 8-stage calibration maneuver
     schedule (Table 3).
   - Right-half-plane Nyquist passivity criterion ($\mathrm{Re}\,\tilde W(j\omega) \ge 0$,
     $\lim_{\omega \to \infty} \tilde W(j\omega) = 0$, Fig. 8), end-to-end verification of the
     tuned gains $(k_p, k_d, c) = (2.3, 15.1, 0.14)$ on both the benchmark and identified Navis JSC
     vessel models, and explicit non-vacuity and 10-harmonic periodic wave entrainment witnesses.

## Module Structure

| Module | Sections Covered | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2507_05867/Defs.lean`](Papers/arxiv_2507_05867/Defs.lean) | Tables 1–3, Section 4.3 constants | `ShipParticulars`, `navisShipParticulars`, `RollModelParams`, `identifiedRollParams`, `modelRollParams`, `CalibrationStage`, `calibrationStages`, `totalCalibrationDuration`, `tunedKp`, `tunedKd`, `tunedC` |
| [`Papers/arxiv_2507_05867/RollModel.lean`](Papers/arxiv_2507_05867/RollModel.lean) | Section 2.1–2.3 (Eq. (1)–(6), Fig. 2) | `SatisfiesRollDynamics`, `nonlinearRollDamping`, `describingFunctionDampingCoeff_eq_fourier_projection`, `describingFunctionDampingCoeff_eq_full_period_projection`, `not_satisfiesRollDynamics_linear_iff_normalized_literal`, `satisfiesRollDynamics_linear_counterexample`, `satisfiesRollDynamics_linear_iff_normalized_of_half_damping`, `satisfiesRollDynamics_linear_iff_normalized`, `finControlMoment`, `ffuActuatorRate`, `ffuAngleClamp`, `firstOrderActuatorRHS`, `waveDisturbanceMoment`, `periodic_waveDisturbanceMoment` |
| [`Papers/arxiv_2507_05867/Controller.lean`](Papers/arxiv_2507_05867/Controller.lean) | Sections 3.1–3.2, 3.4 (Eq. (7)–(10), Fig. 3) | `proposedLinearController`, `proposedLinearController_reduction_iff`, `finAngle_saturation_avoidance_of_damped_ode`, `finAngle_and_rate_within_actuator_limits`, `unsatZeroSpeedTorque_describing_function_gain`, `saturatedZeroSpeedTorque`, `slopeRestricted_saturatedZeroSpeedTorque`, `saturatedZeroSpeedTorque_secant_bounds`, `not_slopeRestricted_secant_saturatedZeroSpeedTorque` |
| [`Papers/arxiv_2507_05867/Identification.lean`](Papers/arxiv_2507_05867/Identification.lean) | Sections 4.1–4.2 (Fig. 6, Eq. (15)) | `finLiftMoment_harmonic`, `finZeroSpeedMoment_harmonic`, `harmonicLiftMomentAmplitude_scale_speed`, `harmonicLiftMomentAmplitude_lt_zeroSpeed`, `openLoopIdentificationRHS`, `zeroSpeedRegressor_dotProduct_paramVec`, `fullSpeedRegressor_dotProduct_paramVec`, `leastSquaresLoss_min_of_normalEq`, `leastSquares_unique_recovery` |
| [`Papers/arxiv_2507_05867/IncrementalStability.lean`](Papers/arxiv_2507_05867/IncrementalStability.lean) | Sections 3.2–3.4 (Eq. (11)–(14), Fig. 4, Lemma 1, Corollary 2) | `SatisfiesClosedLoopRollFin`, `hasDerivAt_rollLureState_lureField_iff`, `rollState_bounded_of_bounded_forcing`, `closedLoop_smallGain_saturation_avoidance`, `isHurwitzStable_rollLureA`, `sisoTransferFun_rollLure_eq`, `sisoFreqResp_rollLure_eq_neg_rollNegFreqResp`, `lure_incremental_stability_lemma1`, `lure_linear_gain_exponential_stability`, `closedLoopRollFin_incremental_stability`, `closedLoopRollFin_scalar_incremental_stability`, `closedLoopRollFin_incremental_stability_saturatedTorque`, `convex_feasibleRollGainSet`, `exists_small_gains_mem_feasibleRollGainSet`, `exists_proportional_gain_scaling_mem_feasibleRollGainSet` |
| [`Papers/arxiv_2507_05867/TunedVerification.lean`](Papers/arxiv_2507_05867/TunedVerification.lean) | Section 4.3 (Fig. 8–9, $N = 10$ wave witness) | `re_rollNegFreqResp_nonneg_of_coeff_nonneg`, `tendsto_rollNegFreqResp_atTop_zero`, `tunedGains_feasible_modelRollParams`, `tunedGains_feasible_identifiedRollParams`, `tuned_navis_roll_stabilizer_incrementally_stable`, `tuned_navis_polyharmonic_wave_entrainment_witness`, `navis_closedLoop_nonvacuity_witness` |
| [`Papers/arxiv_2507_05867.lean`](Papers/arxiv_2507_05867/) | Umbrella module | Re-exports all six submodules |
