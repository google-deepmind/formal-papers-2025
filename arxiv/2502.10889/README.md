# Formalization of `arXiv:2502.10889v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pratik Vernekar, *Nonlinear Feedback Linearization and LQG/LTR Control: A Comparative Study for a Single-Machine Infinite-Bus System*, `arXiv:2502.10889v1`.

## Source & Attribution

- **Title**: *Nonlinear Feedback Linearization and LQG/LTR Control: A Comparative Study for a Single-Machine Infinite-Bus System*
- **Author(s)**: Pratik Vernekar
- **Copyright**: Copyright © 2025 Pratik Vernekar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.10889 (`arXiv:2502.10889v1`); arXiv eess.SY (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper models and compares Nonlinear Feedback Linearization Control (NFLC), Integral NFLC (INFLC), and Linear Quadratic Gaussian control with Loop Transfer Recovery (LQG/LTR) for a Single-Machine Infinite-Bus (SMIB) synchronous generator with hydraulic turbine and speed governor:

1. **High-Fidelity Ninth-Order Model (Section II)**: Implicit Park $dq$ differential-algebraic system coupled with swing, turbine, and governor dynamics, algebraic equivalence with the explicit 9-state nonlinear system, and terminal voltage readout $V_t = \sqrt{V_d^2 + V_q^2}$.
2. **Fifth-Order Control-Design Model (Section III & Section IV Step 6)**: Quasi-steady-state stator reduction to the 5-state one-axis CDM ($[E'_q, \omega, \delta, T_m, G_V]^{\mathrm{T}}$) with control inputs $[E_{FD}, u_T]^{\mathrm{T}}$ and outputs $[V_t, \omega]^{\mathrm{T}}$, $C^\infty$ regularity, algebraic reconstruction of unmeasurable $E'_q$ from $(I_F, \delta)$ and $(I_F, I_d)$, and bidirectional correlation $V_F \leftrightarrow E_{FD}$.
3. **Feedback Linearization Geometry & Error Dynamics (Section IV Steps 1–3)**: Lie-derivative coordinate transformation $z = T(x)$ for alternate outputs $\tilde{y}(x) = [\delta, T_m]^{\mathrm{T}}$ achieving total vector relative degree $(r_1, r_2) = (3, 2)$ with $3 + 2 = 5$, local and signed half-branch global $C^\infty$ diffeomorphism, feedback-linearizing input law, tracking error coordinates $e = z - z_d$, and decoupling into 3rd-order generator and 2nd-order turbine-governor Brunovsky subsystems.
4. **NFLC / INFLC Synthesis, Stability, & Physical Field Voltage (Section IV Steps 3–6, Section VI)**: LQR CARE existence/uniqueness for both standard and integral-augmented subsystems, Routh–Hurwitz stability criteria (including the quartic criterion for INFLC), original-coordinate convergence $\lim_{t \to \infty} \|x(t) - x_d\| = 0$, physical $V_F$ synthesis from reconstructed $E'_q$, and stability/convergence verification for Section VI benchmark gains at Operating Points I and II.
5. **Jacobian Linearization, System Properties, & LQG/LTR Control (Section V & Section VI)**: Exact Fréchet linearization $(A, B, C, D)$ of the fifth-order CDM, symbolic PBH controllability and observability, Rosenbrock determinant $\det P(s) = g_{11} g_{55} f_{42} f_{28} T_1 s$ establishing absence of open RHP invariant zeros and transfer-matrix invertibility, Kalman filter LTR and LQR CARE solvability, dual steering proof of $q^{-2}\Psi(q) \to 0$ and high-gain covariance recovery, LQG closed-loop characteristic polynomial separation and exponential decay, Doyle–Stein compensator factorization, asymptotic $q \to \infty$ loop transfer recovery, certified open-loop and closed-loop Hurwitz stability at Operating Points I and II, and Section VI benchmark parameters, actuator bounds, and power profiles.

## Module Map

- **`Papers/arxiv_2502_10889.lean`** (`Papers.arxiv_2502_10889`): top-level entry module re-exporting all nine submodules.
- **`Papers/arxiv_2502_10889/HighFidelityModel.lean`**: `SMIBPhysicalParams`, `dAxisInductanceMatrix`/`Inv`, `qAxisInductanceMatrix`/`Inv`, `highFidelityDrift`, `highFidelityInput`, `highFidelityVd`/`Vq`/`Vt`, `IsHighFidelityDAESolution`, `IsHighFidelityStateSpaceSolution`, `highFidelity_dae_iff_stateSpace`, `highFidelity_terminalVoltage_eq`, `benchmarkParams`, `benchmarkParams_nondegenerate`.
- **`Papers/arxiv_2502_10889/ControlDesignModel.lean`**: `CDMParams`, `cdmParamsOfPhysical`, `benchmarkCDMParams`, `cdmDrift`, `cdmInput`, `cdmRhs`, `cdmVd`/`Vq`/`Vt`, `cdmOutput`, `cdmIsEquilibrium`, `contDiff_*`, `cdm_quasiSteady_reduction`, `eqPrime_reconstruction_from_fieldAndAngle`, `eqPrime_reconstruction_sensorless`, `fieldVoltage_correlation_eq`, `cdmEquilibrium_physical_values`.
- **`Papers/arxiv_2502_10889/FeedbackLinearizationCoord.lean`**: `nflcOutput`, `nflcSigma1`, `nflcGamma1`, `nflcSigma2`, `nflcGamma2`, `nflcOutput1_hasNonlinearRelativeDegreeOn`, `nflcOutput2_hasNonlinearRelativeDegreeOn`, `nflc_total_relative_degree`, `nflcTransform`, `nflcJacobian`, `nflcJacobian_det`, `exists_localDiffeomorph_nflcTransform`, `nflcNegBranchDomain`, `nflcNegBranchDiffeomorph`, `benchmarkOpPointI_mem_nflcNegBranchDomain`, `benchmarkOpPointII_mem_nflcNegBranchDomain`, `nflcTransform_not_globally_invertible`.
- **`Papers/arxiv_2502_10889/SMIBLinearization.lean`**: `smibLinearA`/`B`/`C`/`D`, `smibLinearT1`/`T2`, `hasFDerivAt_cdmDrift`, `hasFDerivAt_cdmOutput`, `cdmRhs_isLittleO_linearization`, `smibLinear_isControllable`, `smibLinear_isObservable`, `smibRosenbrockMatrix_det`, `smibRosenbrockMatrix_no_rhp_zeros`, `smibLinear_mimoTransferFun_isUnit_det`, `opPoint1State`, `opPoint1Input`, `opPoint2State`, and Operating Point I/II system-theoretic checks.
- **`Papers/arxiv_2502_10889/FeedbackLinearizationDynamics.lean`**: `nflcInput`, `nflcLinearA`/`B`, `nflcGenSub`, `nflcTurbSub`, `hasDerivAt_nflcTransform_of_cdm`, `isControlledLinearTrajectory_iff_cdm_of_nflcNegBranch`, `hasDerivAt_nflcTrackingError_of_equilibrium`, `isControlledLinearTrajectory_nflcLinear_iff_decoupled`.
- **`Papers/arxiv_2502_10889/FeedbackLinearizationControl.lean`**: `inflcGenA`/`B`, `inflcTurbA`/`B`, `inflcGen_isControllable`, `inflcTurb_isControllable`, `nflc_existsUnique_lqrCARE`, `inflc_existsUnique_lqrCARE`, `isHurwitzStable_inflcGenClosedLoop_of_routhHurwitz`, `nflc_tendsto_cdm_of_isHurwitzStable`, `inflc_tendsto_cdm_of_isHurwitzStable`, `benchmarkNFLC_KG`/`KT`, `benchmarkINFLC_KG`/`KT`, `benchmark_controllers_isHurwitzStable`, `opPointIExactState`, `opPointIIExactState`, `benchmark_nflc_tendsto_opPointI`/`II`, `benchmark_inflc_tendsto_opPointI`/`II`, `benchmark_nflc_inflc_nonvacuity`, `nflcFieldVoltageFromFieldAndAngle`, `nflcFieldVoltageSensorless`.
- **`Papers/arxiv_2502_10889/LQGLTRFilterAsymptotics.lean`**: `smibFilterProcessCov`, `smibFilterGain`, `smib_existsUnique_ltrFilterCARE`, `smibFilterCARE_div_sq`, `smib_tendsto_filterCARE_div_sq_zero`, `smibFilterGain_asymptotic_cov`, `smib_ltrFilterCARE_tendsto`, `smibIdealFilterGain`, `tendsto_smibIdealFilterGain_div_atTop`, `tendsto_smibIdealFilterGain_cov_atTop`.
- **`Papers/arxiv_2502_10889/LQGLTRControl.lean`**: `smib_existsUnique_lqrCARE`, `smib_existsUnique_lqrCARE_of_posDef`, `smib_lqr_integral_stageCost_eq`, `smibLQGClosedLoopMatrix`, `isHurwitzStable_smibLQGClosedLoopMatrix_iff`, `exists_exp_decay_smibLQGClosedLoop`, `tendsto_zero_smibLQGClosedLoop`, `smibPlantTF`, `smibCompensatorTF`, `smibLoopTF`, `smib_observerCompensatorTF_eq_doyleStein`, `smib_doyleSteinFilterGain_ne_mul_plantTF_inv`, `smib_opPoint1_doyleSteinFilterGain_ne_mul_plantTF_inv`, `smib_tendsto_loopTF_atTop`, `smib_opPoint1_loopTF_hundred_witness`, `benchmarkLQG_V10`/`V`/`V2_cdm`/`V2_hf`/`K`, `smib_opPoint1_benchmark_filterCARE`, `smib_opPoint2_benchmark_filterCARE`, `smib_benchmark_closedLoop_trace`, actuator bounds, and `case3MechanicalPower`.
- **`Papers/arxiv_2502_10889/LQGLTRBenchmark.lean`**: `smibLinearA_opPoint1_isHurwitzStable`, `smibLinearA_opPoint2_isHurwitzStable`, `smibLinearA_opPointIExact_isHurwitzStable`, `smibLinearA_opPointIIExact_isHurwitzStable`, `smib_opPoint1_benchmark_feedbackClosedLoop_isHurwitzStable`, `smib_opPoint2_benchmark_feedbackClosedLoop_isHurwitzStable`, `smib_opPoint1_benchmark_lqgClosedLoop`, `smib_opPoint2_benchmark_lqgClosedLoop`, `smib_opPoint1_q100_coupled_lqg_isHurwitzStable`, `smib_opPoint1_benchmark_ltrFilterCARE_tendsto`, `smib_opPoint2_benchmark_ltrFilterCARE_tendsto`, `smib_benchmark_ltrFilterCARE_cdm_hf`.

## Verification Scope

- **Errata and sharp repairs**: Two statements in `arXiv:2502.10889v1` require qualification and are documented in [Formalization Notes](#formalization-notes):
  1. Global invertibility of $z = T(x)$ across all of $0^\circ < \delta < 180^\circ$ (refuted by `nflcTransform_not_globally_invertible`; repaired globally on the negative-branch half-region `nflcNegBranchDomain` via `nflcNegBranchDiffeomorph`, which contains both OP I and OP II).
  2. Exact finite-gain Doyle–Stein equality $H(q)[I + C(sI - A)^{-1} H(q)]^{-1} = B[C(sI - A)^{-1} B]^{-1}$ (refuted by `smib_doyleSteinFilterGain_ne_mul_plantTF_inv` and `smib_opPoint1_doyleSteinFilterGain_ne_mul_plantTF_inv`; repaired by asymptotic high-gain recovery `smib_tendsto_loopTF_atTop` as $q \to \infty$).
- **Modeling and validation notes**:
  - In the ninth-order input matrix display `\eqref{ninthorder1}`, rows 3 and 8 (corresponding to $\dot{\delta}$ and $\dot{T}_m$) are omitted visually while the text specifies $G(x) : D \to \mathbb{R}^{9 \times 2}$ and `\eqref{ninthorder}` specifies all nine equations; `highFidelityInput` formalizes the full $9 \times 2$ matrix.
  - Because Table 2 entries in Section VI are decimal-rounded, `opPointIExactState`/`Input` and `opPointIIExactState`/`Input` construct the exact CDM equilibria sharing $(E'_{q0}, \omega_0 = 1, \delta_0)$ with `benchmarkOpPointI` and `benchmarkOpPointII` inside `nflcNegBranchDomain`. We also record `opPoint2State_not_mem_gateOpeningBounds`, verifying that Operating Point II's turbine gate opening $G_{V0} = 1.34899$ p.u. exceeds the nominal actuator bound $1.2$ p.u. (`smibGateOpeningMax`).
  - At Operating Point I with $q = 100$, Section V, Step 4 (`fig4`) infers closed-loop instability from the single-input single-output (SISO) Nyquist encirclements of the diagonal loop-transfer entries $H_{11}(s)$ and $H_{22}(s)$. For the coupled $2 \times 2$ MIMO LQG/LTR closed-loop CDM `\eqref{LTR7}`, `smib_opPoint1_q100_coupled_lqg_isHurwitzStable` establishes that open-loop $A$, state-feedback $A - B K$, Kalman filter observer $A - H(100) C$, and the full $10 \times 10$ coupled closed-loop matrix `smibLQGClosedLoopMatrix` remain strictly Hurwitz stable with exponential convergence to equilibrium (because diagonal SISO Nyquist checks omit the off-diagonal cross-coupling entries $H_{12}(s)$ and $H_{21}(s)$).
  - Section VI simulation figures (`fig3`–`fig12`) and qualitative comparison tables (`tab1`, `tab3`) present numerical Simulink/MATLAB simulation plots and engineering commentary rather than analytical mathematical claims; all quantitative benchmark parameters, actuator bounds, Case 3 mechanical power profile (`\eqref{Pm_var}`), NFLC/INFLC controller gains, and LQG/LTR CARE/stability/trace specifications are formally verified.

## Formalization Notes

This document records statements in Pratik Vernekar, *Nonlinear Feedback Linearization and LQG/LTR Control: A Comparative Study for a Single-Machine Infinite-Bus System* (`arXiv:2502.10889v1`, source file `Nonlinear_Feedback_Linearization_and_LQG-LTR_Control_SMIB.tex`), that fail as literally stated under all standing assumptions of the paper, together with Lean 4 counterexamples and sharp repairs proved under standard Lean axioms.

---

### 1. Non-global invertibility of $z = T(x)$ on $0^\circ < \delta < 180^\circ$

- **Source location**: `Nonlinear_Feedback_Linearization_and_LQG-LTR_Control_SMIB.tex:309` (`arXiv:2502.10889v1`, Section IV, Step 2, immediately following `\eqref{nfc1}`).
- **Compiled claim**:
  > *"The above state transformations are invertible and exist throughout the generator's normal working region or the domain of stable operation ($0^\circ <\delta <180^\circ $)."*
- **Mathematical discrepancy**:
  In `\eqref{nfc1}`, the third transformed coordinate
  $$z_3 = L_f^2 \tilde{h}_1(x) = f_{21} {E'_q}^2 + f_{22} E'_q \cos(\delta - \alpha) + f_{23} E'_q \sin(\delta - \alpha) + \dots + f_{28} T_m$$
  is quadratic in $x_0 = E'_q$ with nonzero leading coefficient $f_{21} \neq 0$ (`f21 = -0.0101` for `benchmarkCDMParams`). Consequently:
  1. $T$ is not injective on $\{x \in \mathbb{R}^5 \mid 0 < \delta < \pi\}$ (even restricting to positive $E'_q > 0$): holding $(\omega, \delta, T_m, G_V)$ fixed, distinct values of $E'_q$ symmetric around the quadratic axis yield the exact same image $T(x)$.
  2. Both the decoupling gain $\gamma_1(x)$ and the Jacobian determinant $\det DT(x) = -f_{42}\bigl(2 f_{21} E'_q + f_{22}\cos(\delta - \alpha) + f_{23}\sin(\delta - \alpha)\bigr)$ vanish along the fold hypersurface where $2 f_{21} E'_q + f_{22}\cos(\delta - \alpha) + f_{23}\sin(\delta - \alpha) = 0$, which intersects the region $E'_q > 0$, $0 < \delta < \pi$.
- **Formal disproof (`Papers.arxiv_2502_10889.nflcTransform_not_globally_invertible`)**:
  For `benchmarkCDMParams`, exhibits explicit positive-$E'_q$ states $x_1 \neq x_2$ at $\delta = 0.08 \in (0, \pi)$ with `nflcTransform benchmarkCDMParams x₁ = nflcTransform benchmarkCDMParams x₂`, refuting `Set.InjOn (nflcTransform benchmarkCDMParams) {x | 0 < x 2 ∧ x 2 < Real.pi}`, and exhibits a positive-$E'_q$ fold point `xStar` at $\delta = 0.08$ where `nflcGamma1 benchmarkCDMParams xStar = 0` and `(nflcJacobian benchmarkCDMParams xStar).det = 0`.
- **Sharp repair**:
  Restricting $T$ to either open half-region where the linear derivative $\partial z_3 / \partial E'_q$ has constant sign yields an exact global $C^\infty$ diffeomorphism with closed-form inverse. In particular, `Papers.arxiv_2502_10889.nflcNegBranchDomain` is the open half-region
  $$\{x \in \mathbb{R}^5 \mid f_{21} \neq 0 \wedge f_{42} \neq 0 \wedge 2 f_{21} E'_q + f_{22}\cos(\delta - \alpha) + f_{23}\sin(\delta - \alpha) < 0\},$$
  on which `Papers.arxiv_2502_10889.nflcNegBranchDiffeomorph` establishes a global $C^\infty$ diffeomorphism onto `nflcNegBranchTarget`. Both benchmark Operating Points I and II lie inside this half-region (`benchmarkOpPointI_mem_nflcNegBranchDomain`, `benchmarkOpPointII_mem_nflcNegBranchDomain`, `opPointIExact_mem_nflcNegBranchDomain`, `opPointIIExact_mem_nflcNegBranchDomain`), supporting the bidirectional trajectory equivalence `isControlledLinearTrajectory_iff_cdm_of_nflcNegBranch` and convergence theorems `nflc_tendsto_cdm_of_isHurwitzStable` and `inflc_tendsto_cdm_of_isHurwitzStable`.

---

### 2. Impossibility of exact finite-gain Doyle–Stein loop-transfer equality

- **Source location**: `Nonlinear_Feedback_Linearization_and_LQG-LTR_Control_SMIB.tex:574` (`arXiv:2502.10889v1`, Section V, Step 2).
- **Compiled claim**:
  > *"For the ideal Kalman filter gain scenario, the loop transfer functions for the LQG/LTR and full-state feedback controllers are identical if the Kalman filter dynamics satisfy $H(q)[I + C(sI-A)^{-1}H(q)]^{-1} = B[C(sI-A)^{-1}B]^{-1}$ for all values of the complex variable $s$ \cite{ref26}."*
- **Mathematical discrepancy**:
  Let $\Phi(s) = (sI - A)^{-1}$ and $N_R(s) = C \Phi(s) B$, and set $X(s) = C \Phi(s) H \in \mathbb{C}^{2 \times 2}$. Suppose a finite matrix $H \in \mathbb{C}^{5 \times 2}$ satisfies
  $$H (I + C \Phi(s) H)^{-1} = B N_R(s)^{-1}$$
  at a frequency $s \in \mathbb{C} \setminus (\{0\} \cup \mathrm{spec}(A))$, where $N_R(s)$ is invertible by `smibLinear_mimoTransferFun_isUnit_det`. Left-multiplying both sides by $C \Phi(s)$ gives
  $$X(s) (I + X(s))^{-1} = I.$$
  - If $I + X(s)$ is invertible, right-multiplying by $I + X(s)$ yields $X(s) = I + X(s)$, forcing $0 = I$.
  - If $I + X(s)$ is singular (in Lean's matrix inverse convention where singular inverse is $0$), $X(s) \cdot 0 = I$ again forces $0 = I$.
  Thus no finite filter gain $H$ can achieve exact equality at any frequency where $N_R(s)$ is invertible, so the antecedent condition of the stated conditional equality is unsatisfiable.
- **Formal disproof (`Papers.arxiv_2502_10889.smib_doyleSteinFilterGain_ne_mul_plantTF_inv`, `Papers.arxiv_2502_10889.smib_opPoint1_doyleSteinFilterGain_ne_mul_plantTF_inv`)**:
  Under the standing non-degeneracy hypotheses ($g_{11}, g_{55}, f_{42}, f_{28}, T_1 \neq 0$) and at any $s \neq 0$ with $\det(sI - A) \neq 0$, `smib_doyleSteinFilterGain_ne_mul_plantTF_inv` proves that for every finite $H \in \mathbb{C}^{5 \times 2}$,
  $$\mathrm{doyleSteinFilterGain}(A, C, H, s) \neq B (N_R(s))^{-1}.$$
  To confirm non-vacuity of the hypotheses, `smibLinear_opPoint1_nonpole_hundred` proves $100 \notin \mathrm{spec}(A)$ at Operating Point I, and `smib_opPoint1_doyleSteinFilterGain_ne_mul_plantTF_inv` specializes the impossibility theorem to Operating Point I at $s = 100$.
- **Sharp repair**:
  Loop transfer recovery holds asymptotically in the high-gain limit $q \to \infty$ whenever $q^{-1} H(q) \to B N$ for a non-singular $2 \times 2$ matrix $N$ (such as the ideal asymptotic filter gain $H_{\mathrm{ideal}}(q) = q B V^{1/2} (V_2^{1/2})^{-1}$): `Papers.arxiv_2502_10889.smib_tendsto_loopTF_atTop` proves both $\mathrm{doyleSteinFilterGain}(A, C, H(q), s) \to B N_R(s)^{-1}$ and `smibLoopTF c x0 K_fb (H q) s` $\to K(sI - A)^{-1} B$ as $q \to \infty$, specialized to Operating Points I and II in `smib_opPoint1_tendsto_loopTF_atTop`, `smib_opPoint2_tendsto_loopTF_atTop`, `smib_opPoint1_loopTF_hundred_witness`, and `smib_opPoint2_loopTF_hundred_witness`.
