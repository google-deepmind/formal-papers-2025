# Half-Global Deadbeat Parking for Dubins Vehicle (`arXiv:2509.25571v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of *"Half-Global Deadbeat Parking for Dubins Vehicle"*
(`arXiv:2509.25571v1`), using **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`) only. Every compiled definition, lemma, theorem, and structural identity across
Sections II–V and Appendix A of the source paper is formalized on genuine polar and Cartesian
unicycle ODE trajectories over `Fin 3 → ℝ` using standard Picard–Lindelöf / compact-exit ODE
machinery, with zero external axioms beyond the standard Lean 4 foundational trio.

## Formalization Notes

The notes below record verified quantifier-order discrepancies in the source preprint
`arXiv:2509.25571v1` (2025-09-29), together with machine-checked counterexamples on the genuine
closed-loop polar Dubins ODE systems and the corresponding adjusted Lean formalizations.

### 1. $\rho_0$-Dependence of the Exponential Decay Rates $\beta_1, \beta_2$ (Theorems 2, 3, and 5)

- **Source locations (`arXiv:2509.25571v1`)**:
  - Section III, Theorem 2 (decay bounds in Eqs. (21) and (22)).
  - Section IV-A, Theorem 3 (decay bounds in Eqs. (26) and (27)).
  - Section IV-C, Theorem 5 (decay bounds in Eqs. (38) and (39)).
- **Note**: In all three theorems, the source statement asserts that there exist constants
  $\beta_1 \ge \beta_2 > 0$ (depending only on $c_1, c_2$) and $N_2(\rho_0) \ge N_1(\rho_0) > 0$
  such that for all $\rho_0 > 0$ and admissible initial angles $(\delta_0, \gamma_0)$ the
  closed-loop trajectories satisfy $B(t)^2 \le N_1 e^{-\beta_1 / (1 - t / t_1)} B_0^2$ and
  $|\omega(t)| \le v N_2 e^{-\beta_2 / (1 - t / t_1)} \dots$ on $[0, \min\{t_1, T\})$.
  However, in the closed-loop $1/\rho^2$-backstepping dynamics of all three controllers, the
  distance-scale Lyapunov function $V$ satisfies $dV / d\rho \ge (2 \underline{c} / \rho^2) V$
  (with equality when $c_1 = c_2 = 1$ in Theorems 2 and 3, and a strict positive lower bound on
  $\tan(\delta / 2)$ of rate $c_1 / \rho^2$ in Theorem 5). Hence $V$ decays as
  $\exp(a (1/\rho_0 - 1/\rho)) = \exp(a / \rho_0) \exp(-(a / \rho_0) / (\rho / \rho_0))$, so the
  effective normalized exponential rate in $1 - t / t_1$ necessarily scales as $1 / \rho_0$ and
  cannot be chosen independently of $\rho_0 > 0$.
- **Lean counterexamples**:
  - `Papers.arxiv_2509_25571.not_exists_rho0_indep_beta_dubins2` in
    `Papers/arxiv_2509_25571/Backstepping.lean`: proves that for $(v, c_1, c_2) = (1, 1, 1)$, no
    constants $\beta_1 \ge \beta_2 > 0$ can work uniformly across all $\rho_0 > 0$ by evaluating
    the closed-loop trajectory from $\rho_0 = 4 / \beta_1$, $\delta_0 = 0$, and small
    $\gamma_0 = \arctan\tau$ at $t = \rho_0 (1 - \varepsilon)$.
  - `Papers.arxiv_2509_25571.not_exists_rho0_indep_beta_noCross` in
    `Papers/arxiv_2509_25571/NoCrossingSafety.lean`: proves the analogous refutation for
    `Papers.arxiv_2509_25571.noCrossOmega 1 1 1` under the angular decay bound Eq. (26).
  - `Papers.arxiv_2509_25571.not_exists_rho0_indep_beta_nonov` in
    `Papers/arxiv_2509_25571/CurbSafety.lean`: proves the analogous refutation for
    `Papers.arxiv_2509_25571.nonovOmega 1 1 1` under the angular decay bound Eq. (38) using the
    exact lower bound `Papers.arxiv_2509_25571.tan_half_ge_exp_inv` from
    $\delta_0 = 2 \arctan\tau \in (0, \pi)$, $\gamma_0 = 0$.
- **Formalization note / adjustment**: The Lean theorems
  `Papers.arxiv_2509_25571.dubins_ft_stabilize2`,
  `Papers.arxiv_2509_25571.dubins_ft_stabilize3`, and
  `Papers.arxiv_2509_25571.dubins_nonovershoot` place $\rho_0 > 0$ before
  $\beta_1, \beta_2, N_1, N_2$ (with explicit $\rho_0$-dependent witnesses `dubinsBeta1`,
  `dubinsBeta2`, `noCrossBeta1`, `noCrossBeta2`, `nonovBeta1`, `nonovBeta2` scaling as
  $1 / \rho_0$). For any compact range $\rho_0 \in (0, \bar{\rho}_0]$, taking
  $\beta_i \propto 1 / \bar{\rho}_0$ recovers uniform rates on that compact radial set.

### 2. Quantifier Order of the Gain Condition on $c_1$ (Eq. (36)) in Theorem 5

- **Source location (`arXiv:2509.25571v1`)**:
  Section IV-C, Theorem 5, gain condition Eq. (36).
- **Note**: Theorem 5 fixes the controller gains $c_2 > 0$ and
  $$c_1 > \max\left\{0, -\frac{\rho_0 \tan\gamma_0}{\sin\delta_0}\right\}$$
  before quantifying *"for all $\rho_0 > 0$, $\delta_0 \in (0, \pi)$ and $\gamma_0 \in (-\pi/2, \pi/2)$"*.
  Since $-\rho_0 \tan\gamma_0 / \sin\delta_0 \to +\infty$ as $\rho_0 \to +\infty$, as
  $\gamma_0 \to -\pi / 2^+$, or as $\delta_0 \to 0^+$, the gain condition Eq. (36) depends on the
  initial state $(\rho_0, \delta_0, \gamma_0)$ and cannot hold uniformly for a fixed $c_1 > 0$.
  Moreover, if $c_1$ is fixed first and $(\delta_0, \gamma_0)$ violates Eq. (36) (with $\delta_0$
  sufficiently small and $\gamma_0 = -\pi / 4$), the vehicle crosses the curb $\delta = 0$ into
  $y > 0$ in finite time.
- **Lean counterexamples**:
  - `Papers.arxiv_2509_25571.not_exists_uniform_c1_nonov` in
    `Papers/arxiv_2509_25571/CurbSafety.lean`: proves that for every fixed $\rho_0 > 0$, no
    constant $c_1 \in \mathbb{R}$ satisfies Eq. (36) across all $\delta_0 \in (0, \pi)$ and
    $\gamma_0 \in (-\pi / 2, \pi / 2)$.
  - `Papers.arxiv_2509_25571.exists_curb_violation_of_fixed_c1` in
    `Papers/arxiv_2509_25571/CurbSafety.lean`: for any fixed $c_1, c_2 \in \mathbb{R}$ (in
    particular, any $c_1 > 0, c_2 > 0$), speed $v > 0$, and initial radius $\rho_0 > 0$, constructs
    explicit initial angles $\delta_0 \in (0, \pi)$ and
    $\gamma_0 = -\pi / 4 \in (-\pi / 2, \pi / 2)$ together with a closed-loop trajectory
    $(\rho, \delta, \gamma)$ of `Papers.arxiv_2509_25571.nonovOmega v c₁ c₂` on $[0, T)$ ($0 < T$)
    reaching an interior time $t \in [0, T)$ with $t < \rho_0 / v \le t_1$ where
    $\delta(t) \in (-\pi, 0)$ and $y(t) = -\rho(t) \sin\delta(t) > 0$.
- **Formalization note / adjustment**: `Papers.arxiv_2509_25571.dubins_nonovershoot_design` states
  the intended design order where $c_1$ is chosen after $(\rho_0, \delta_0, \gamma_0)$ subject to
  Eq. (36), while `Papers.arxiv_2509_25571.dubins_nonovershoot` fixes $(c_1, c_2, \rho_0)$ and
  includes Eq. (36) as a hypothesis restricting the admissible initial angles
  $(\delta_0, \gamma_0)$.

## Source & Attribution

- **Title**: Half-Global Deadbeat Parking for Dubins Vehicle
- **Authors**: Miroslav Krstić, Kwang Hak Kim, and Velimir Todorovski
- **Copyright**: Copyright © 2025 Miroslav Krstić, Kwang Hak Kim, and Velimir Todorovski (retained
  by the authors under the Creative Commons license below)
- **Source**: <https://arxiv.org/abs/2509.25571> (`arXiv:2509.25571v1`, posted 2025-09-29)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source preprint and adapted formalization are provided as-is and
  without warranties or representations of any kind (see Section 5 of
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (the umbrella file
  `Papers/arxiv_2509_25571.lean`, all submodules under `Papers/arxiv_2509_25571/`, this
  `README.md`) is an AI-generated adaptation that translates the mathematical definitions,
  statements, and proofs of `arXiv:2509.25571v1` into machine-checked Lean 4 code.
  Quantifier-order adjustments documented in `## Formalization Notes` make the dependences
  $\beta_1, \beta_2(\rho_0)$ and $c_1(\rho_0, \delta_0, \gamma_0)$ explicit. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Complete formalization of all mathematical results in `arXiv:2509.25571v1`:
  - **Section II & Appendix A** (Lemma 1, Lemma 2, and polar/Cartesian unicycle models in
    Eqs. (1)–(2)), including complete proofs of the maximal existence, uniqueness, and finite-time
    convergence $\lim_{t \to T^-} \rho(t) = 0$ theorems omitted in the conference preprint.
  - **Section III** (Theorem 1, velocity slowdown Eq. (10), and Theorem 2 with closed-loop
    $1/\rho^2$ Lyapunov and bootstrap proofs).
  - **Section IV-A** (Theorem 3, non-crossing parking on $\delta \in (-\pi, \pi)$).
  - **Section IV-B** (Theorem 4, decelerating forward velocity $v = c_0 \rho^{n / (n + 1)}$ with
    full polynomial-decay proofs).
  - **Section IV-C** (Theorem 5, nonovershooting curb-safe parking keeping
    $\delta(t) \in (0, \pi) \subseteq [0, \pi)$ and $y(t) \le 0$).
  - **Section V** (distance-as-time normal forms Eqs. (41)–(43), feedback-linearizing
    diffeomorphism $(\delta, \gamma) \mapsto (\delta, \tan\gamma)$, and scaled-time zero dynamics
    Eq. (44)).
  - Numerical ODE simulation plots (Figures 1–5) are reflected by concrete Lean existence witnesses
    at the paper's simulation parameter values (`dubins_ft_stabilize_witness`,
    `dubins_ft_stabilize2_witness`, `dubins_ft_stabilize3_witness`, `decel_ft_stabilize_witness`,
    `dubins_nonovershoot_witness`); no numerical floating-point discretization is claimed.

## Module & Section Correspondence

| Source section / result | Module | Key Lean declarations |
|:--- |:--- |:--- |
| Section II Eqs. (1)–(2) | `Papers/arxiv_2509_25571/Basic.lean` | `Papers.arxiv_2509_25571.IsCartesianUnicycleSolOn`, `Papers.arxiv_2509_25571.IsPolarUnicycleSolOn`, `Papers.arxiv_2509_25571.IsClosedLoopPolarSolOn`, `Papers.arxiv_2509_25571.polarCartX`, `Papers.arxiv_2509_25571.polarCartY`, `Papers.arxiv_2509_25571.polarCartTheta`, `Papers.arxiv_2509_25571.IsPolarUnicycleSolOn.isCartesianUnicycleSolOn`, `Papers.arxiv_2509_25571.IsPolarUnicycleSolOn.deriv_delta_gamma_of_comp_rho` |
| Lemma 1 (Section II & Appendix A) | `Papers/arxiv_2509_25571/Basic.lean` | `Papers.arxiv_2509_25571.lyapunov_le_rpow_of_derivWithin_ge`, `Papers.arxiv_2509_25571.lyapunov_le_exp_inv_of_derivWithin_ge`, `Papers.arxiv_2509_25571.traj_le_rpow_of_deriv_le`, `Papers.arxiv_2509_25571.traj_le_exp_inv_of_deriv_le`, `Papers.arxiv_2509_25571.traj_eq_exp_inv_of_deriv_eq`, `Papers.arxiv_2509_25571.traj_ge_exp_inv_of_deriv_ge` |
| Lemma 2 (Section II & Appendix A) | `Papers/arxiv_2509_25571/Basic.lean` | `Papers.arxiv_2509_25571.lemma2Horizon`, `Papers.arxiv_2509_25571.rho_le_linear_of_isClassK`, `Papers.arxiv_2509_25571.rho_le_linear_of_tan_sq_le`, `Papers.arxiv_2509_25571.rho_ge_sub_mul` |
| Eq. (8), bootstrap invariance, maximal parking | `Papers/arxiv_2509_25571/Basic.lean` | `Papers.arxiv_2509_25571.backstepBoundM`, `Papers.arxiv_2509_25571.backstepMatrixP`, `Papers.arxiv_2509_25571.sq_add_sq_le_backstepBoundM_sq_mul`, `Papers.arxiv_2509_25571.abs_delta_gamma_le_arctan_of_bootstrap`, `Papers.arxiv_2509_25571.abs_gamma_le_arctan_of_bootstrap`, `Papers.arxiv_2509_25571.polarClosedLoopVec`, `Papers.arxiv_2509_25571.exists_maximal_closedLoopPolarSol` |
| Section III Theorem 1, Eq. (10) | `Papers/arxiv_2509_25571/Backstepping.lean` | `Papers.arxiv_2509_25571.dubinsB`, `Papers.arxiv_2509_25571.dubinsOmega1`, `Papers.arxiv_2509_25571.dubinsHorizon1`, `Papers.arxiv_2509_25571.dubins_ft_stabilize_apriori`, `Papers.arxiv_2509_25571.dubins_ft_stabilize`, `Papers.arxiv_2509_25571.dubins_ft_stabilize_slowdown`, `Papers.arxiv_2509_25571.dubins_ft_stabilize_slowdown_mul`, `Papers.arxiv_2509_25571.dubins_ft_stabilize_witness` |
| Section III Theorem 2 | `Papers/arxiv_2509_25571/Backstepping.lean` | `Papers.arxiv_2509_25571.dubinsZeta2`, `Papers.arxiv_2509_25571.dubinsBarOmega2`, `Papers.arxiv_2509_25571.dubinsOmega2`, `Papers.arxiv_2509_25571.dubinsBeta1`, `Papers.arxiv_2509_25571.dubinsBeta2`, `Papers.arxiv_2509_25571.dubinsN1`, `Papers.arxiv_2509_25571.dubinsN2`, `Papers.arxiv_2509_25571.dubinsHorizon2`, `Papers.arxiv_2509_25571.dubins_ft_stabilize2_apriori`, `Papers.arxiv_2509_25571.dubins_ft_stabilize2`, `Papers.arxiv_2509_25571.dubins_ft_stabilize2_witness`, `Papers.arxiv_2509_25571.not_exists_rho0_indep_beta_dubins2` |
| Section IV-A Theorem 3 | `Papers/arxiv_2509_25571/NoCrossingSafety.lean` | `Papers.arxiv_2509_25571.noCrossB`, `Papers.arxiv_2509_25571.noCrossZeta`, `Papers.arxiv_2509_25571.noCrossBarOmega`, `Papers.arxiv_2509_25571.noCrossOmega`, `Papers.arxiv_2509_25571.noCrossBeta1`, `Papers.arxiv_2509_25571.noCrossBeta2`, `Papers.arxiv_2509_25571.noCrossN1`, `Papers.arxiv_2509_25571.noCrossN2`, `Papers.arxiv_2509_25571.noCrossHorizon`, `Papers.arxiv_2509_25571.no_crossing_target_line`, `Papers.arxiv_2509_25571.noCross_lyapunov_deriv`, `Papers.arxiv_2509_25571.dubins_ft_stabilize3_apriori`, `Papers.arxiv_2509_25571.dubins_ft_stabilize3`, `Papers.arxiv_2509_25571.dubins_ft_stabilize3_witness`, `Papers.arxiv_2509_25571.not_exists_rho0_indep_beta_noCross` |
| Section IV-B Theorem 4 | `Papers/arxiv_2509_25571/Deceleration.lean` | `Papers.arxiv_2509_25571.decelV`, `Papers.arxiv_2509_25571.decelOmega`, `Papers.arxiv_2509_25571.decelConstA`, `Papers.arxiv_2509_25571.decelHorizon`, `Papers.arxiv_2509_25571.hasDerivWithinAt_rpow_inv_succ_of_decelV`, `Papers.arxiv_2509_25571.decel_ft_stabilize_apriori`, `Papers.arxiv_2509_25571.decel_ft_stabilize`, `Papers.arxiv_2509_25571.decel_ft_stabilize_exists_a`, `Papers.arxiv_2509_25571.decel_ft_stabilize_witness` |
| Section IV-C Theorem 5 | `Papers/arxiv_2509_25571/CurbSafety.lean` | `Papers.arxiv_2509_25571.nonovB`, `Papers.arxiv_2509_25571.nonovZeta`, `Papers.arxiv_2509_25571.nonovBarOmega`, `Papers.arxiv_2509_25571.nonovOmega`, `Papers.arxiv_2509_25571.nonovBeta1`, `Papers.arxiv_2509_25571.nonovBeta2`, `Papers.arxiv_2509_25571.nonovN1`, `Papers.arxiv_2509_25571.nonovN2`, `Papers.arxiv_2509_25571.nonovHorizon`, `Papers.arxiv_2509_25571.dubins_nonovershoot_apriori`, `Papers.arxiv_2509_25571.dubins_nonovershoot_design`, `Papers.arxiv_2509_25571.dubins_nonovershoot`, `Papers.arxiv_2509_25571.dubins_nonovershoot_witness`, `Papers.arxiv_2509_25571.not_exists_rho0_indep_beta_nonov`, `Papers.arxiv_2509_25571.not_exists_uniform_c1_nonov`, `Papers.arxiv_2509_25571.exists_curb_violation_of_fixed_c1` |
| Section V normal forms (Eqs. (41)–(43)), feedback linearization, zero dynamics (Eq. (44)) | `Papers/arxiv_2509_25571/TimeScale.lean` | `Papers.arxiv_2509_25571.logDistTime`, `Papers.arxiv_2509_25571.invDistTime`, `Papers.arxiv_2509_25571.deriv_wrt_logDistTime_double_integrator`, `Papers.arxiv_2509_25571.deriv_wrt_invDistTime_linear`, `Papers.arxiv_2509_25571.deriv_two_tan_half_wrt_invDistTime`, `Papers.arxiv_2509_25571.dubinsFeedbackLinMap`, `Papers.arxiv_2509_25571.dubinsFeedbackLinInv`, `Papers.arxiv_2509_25571.bijOn_dubinsFeedbackLinMap`, `Papers.arxiv_2509_25571.deriv_scaled_time_wrt_logDistTime`, `Papers.arxiv_2509_25571.zero_dynamics_time_lt_horizon`, `Papers.arxiv_2509_25571.timeScale_zero_dynamics_witness` |
