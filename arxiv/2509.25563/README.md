# Inverse Optimal Feedback and Gain Margins for Unicycle Stabilization (`arXiv:2509.25563v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kwang Hak Kim, Velimir Todorovski, and Miroslav Krstić, *Inverse Optimal Feedback and Gain Margins for Unicycle Stabilization* (`arXiv:2509.25563v1`).

## Source & Attribution

- **Title**: *Inverse Optimal Feedback and Gain Margins for Unicycle Stabilization*
- **Author(s)**: Kwang Hak Kim, Velimir Todorovski, Miroslav Krstić
- **Copyright**: Copyright © 2025 Kwang Hak Kim, Velimir Todorovski, Miroslav Krstić (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.25563 (`arXiv:2509.25563v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable mathematical definitions, propositions, theorems, examples, and proofs in `root.tex` (`arXiv:2509.25563v1`) are formalized in Lean 4 inside `namespace Papers.arxiv_2509_25563`. Numerical simulation trajectories in Figs. 2–5 are illustrative simulation plots rather than mathematical theorem statements; all analytical formulas plotted in Fig. 1 and used in Examples 1–4 and Section VI are proved symbolically.

## Formalization Notes

Four minor mathematical statement discrepancies in `root.tex` (`arXiv:2509.25563v1`) were identified during formalization; each has a compiling counterexample inside the standing hypotheses and a sharp repaired formulation proved in full:

1. **Gain parameter $k_2 = 1$ in Eq. `(3a)` (`\label{eq:Lg1V_GloBa}`, `root.tex:163-169`, `arXiv:2509.25563v1`)**:
   Eq. `(2)` defines $V(\rho, \delta, \gamma) = \rho^2 + \delta^2 + (\gamma + \frac{1}{2}\arctan(2\delta))^2$, corresponding to $k_2 = 1$ in the two-parameter family from Restrepo et al. (2020), whereas line 169 writes $z = \gamma + \frac{1}{2}\arctan(2 k_2 \delta)$. For $k_2 \neq 1$, Eq. `(3a)` does not equal $-L_{\bar{g}_1}V/2$.
   - *Counterexample*: `Papers.arxiv_2509_25563.neg_half_lieDerivBarG1_k2_ne_one_counterexample` (`PolarUnicycle.lean`) evaluates both sides at $(\rho, \delta, \gamma) = (1, 1, \pi/2)$ with $\rho > 0$ and $k_2 = 2$.
   - *Repaired statement*: `Papers.arxiv_2509_25563.neg_half_lieDerivBarG1` proves Eq. `(3a)` with $z = \gamma + \frac{1}{2}\arctan(2\delta)$ ($k_2 = 1$).

2. **Derivative vs. antiderivative in Example 4 (`\label{example:IOC4}`, `root.tex:231,406-409`, `arXiv:2509.25563v1`)**:
   Example 4 and Fig. 1(d) write $\eta(r) = e/(e^{1/r} - e)$ alongside $(\eta')^{-1}(r) = 1/(1 + \ln(1 + 1/r))$ on $[0, 1)$. Solving $\eta'(r) = s$ from $(\eta')^{-1}(s) = 1/(1 + \ln(1 + 1/s))$ gives $\eta'(r) = e/(e^{1/r} - e)$ as the *derivative*, and $\eta(r) = \int_0^r \frac{e}{e^{1/u} - e}\,du$ as the corresponding cost penalty.
   - *Counterexample*: `Papers.arxiv_2509_25563.erratum_example4_naive_eta_deriv_ne` (`CostPenalties.lean`) proves that differentiating $r \mapsto e/(e^{1/r} - e)$ at $r = 1/2$ does not equal $1/(e - 1)$, while `relay_naive_eta_is_inverse_at_one_half` verifies $(1/(1 + \ln(1 + 1/(1/(e-1))))) = 1/2$.
   - *Repaired statement*: `Papers.arxiv_2509_25563.relayEtaDeriv`, `Papers.arxiv_2509_25563.relayEta`, `Papers.arxiv_2509_25563.admissibleCostPenalty_relay`, and `Papers.arxiv_2509_25563.derivInv_relay` (`CostPenalties.lean`).

3. **Overshoot-bound constants $M, m$ in Theorem 2 (`\label{thrm:adapt}`, Eqs. `(32)`–`(33)`, `root.tex:543-572`, `arXiv:2509.25563v1`)**:
   Eq. `(32)` states $\Upsilon(t) \le a_1^{-1}(M(e^{m\,a_2(\Upsilon(0))} - 1))$ with $M = \max\{1, c_2/c_1\}$ and $m = \max\{c_2, 1/c_2\}$. When $c_1 = c_2 = 1$, this gives $M = m = 1$, which is violated both statically on sublevels $V_{\mathrm{a}}(\Xi_1, \hat{\varepsilon}_1) \le V_{\mathrm{a}}(\Xi_0, \hat{\varepsilon}_0)$ and dynamically along genuine closed-loop trajectories of Eqs. `(20)`–`(22)` and `(26)`–`(27)`. Bounding $\ln(1 + n(V(0))) + c_2\|\tilde{\varepsilon}(0)\|^2 \le (1 + c_2)a_2(\Upsilon(0))$ and $\Upsilon(t) \le \sqrt{2}\max\{\|\Xi(t)\|, \|\tilde{\varepsilon}(t)\|\}$ gives the sharp prefactor $\sqrt{2}$ and exponent weight $\max\{1, 1/c_1\}(1 + c_2)$.
   - *Counterexamples*: `Papers.arxiv_2509_25563.theorem2_eq32_sublevel_counterexample` and `Papers.arxiv_2509_25563.theorem2_eq32_trajectory_counterexample` (`AdaptiveExistence.lean`).
   - *Repaired statements*: `Papers.arxiv_2509_25563.theorem2_overshoot_bound` and `Papers.arxiv_2509_25563.theorem2_overshoot_bound_quadratic_linear` (`AdaptiveUnicycle.lean`).

4. **Strict derivative positivity $n'(V) > 0$ on $(0, \infty)$ for convergence in Theorem 2 (`\label{thrm:adapt}`, `root.tex:506,573`, `arXiv:2509.25563v1`)**:
   Line 506 only assumes $n \in \mathcal{K}_\infty \cap C^1$, which permits inflection points where $n'(V_0) = 0$ at some $V_0 > 0$ (for example $n(r) = (r - 1)^3 + 1$ at $r = 1$). Starting at $\Xi(0) = (1, 0, 0)$ with $\hat{\varepsilon}_1(0) = \hat{\varepsilon}_2(0) = 0$ makes the closed-loop trajectory constant and non-convergent. Thus the overshoot bound holds for arbitrary $n \in \mathcal{K}_\infty \cap C^1$ (`IsC1ClassKInf`), while state convergence $\Xi(t) \to 0$ requires `∀ r, 0 < r → 0 < n' r`.
   - *Counterexample*: `Papers.arxiv_2509_25563.theorem2_inflection_counterexample` (`AdaptiveExistence.lean`).
   - *Repaired statements*: `Papers.arxiv_2509_25563.theorem2_state_convergence` and `Papers.arxiv_2509_25563.theorem2_wrong_sign_initial_gain` (`AdaptiveUnicycle.lean`).

## Module Map

| Module | Source Section | Mathematical Content |
| :--- | :--- | :--- |
| `Papers/arxiv_2509_25563.lean` | Umbrella | Public root export of all formalization modules |
| `Papers/arxiv_2509_25563/PolarUnicycle.lean` | Section II | Polar unicycle kinematics, `perturbedPlantRhs`, Cartesian-to-polar bridge, global strict CLF $V$, quadratic $\mathcal{K}_\infty$ bounds, desingularized Lie derivatives, non-radial-unboundedness of $L_{\bar{g}}V$, and Eq. `(3a)` $k_2 = 1$ counterexample |
| `Papers/arxiv_2509_25563/LegendreFenchel.lean` | Section III-B (Def. 1) | Class $\mathcal{K}_\infty[0, a)$ functions on `EReal` domains (`ODE.classKInterval`, `ODE.IsClassKOn`, `ODE.IsClassKInf`), admissible cost penalties, Legendre–Fenchel transform $\ell\eta$, Fenchel–Young inequality & equality, `TauCeti.fenchelConjugate` bridge, and continuity of $\ell\eta(r)/r$ |
| `Papers/arxiv_2509_25563/CostPenalties.lean` | Section IV & Fig. 1 | Concrete penalty families $\eta(r)$ (quadratic, hyperbolic cosine, logarithmic-cosine, relay-approximating), quadratic-vs-cosh and sublinear $\mathrm{arsinh}$ comparisons, and Example 4 derivative check |
| `Papers/arxiv_2509_25563/InverseOptimal.lean` | Section III-B (Thm. 1) | Inverse optimal and stabilizing feedback laws (`(6)`–`(10)`) on $\{\rho \ge 0\}$, continuity, positive definiteness, and HJB dissipation characterization |
| `Papers/arxiv_2509_25563/InverseOptimalStability.lean` | Section III-B (Thm. 1) | Forward invariance of $\{\rho > 0\}$, Lyapunov and global asymptotic stability (`ODE.IsLyapunovStableOn`, `ODE.IsAsympStableOn`) of $(v^*, \omega^*)$ and $(v, \omega)$, global forward trajectory existence, and finite- and infinite-horizon cost optimality |
| `Papers/arxiv_2509_25563/InverseOptimalExamples.lean` | Sections III-A, IV, V | Quadratic inverse optimality, attainment, GAS, and existence (`(4)`–`(5)`); Examples 1–4 control laws and actuator saturation bounds (with literal $\varepsilon_1(\rho)$); infinite gain margin $(0, \infty)$, global existence, and sign alignment |
| `Papers/arxiv_2509_25563/AdaptiveUnicycle.lean` | Section VI (Thm. 2) | Adaptive control and update laws under unknown $b_1, b_2 > 0$, adaptive CLF $V_{\mathrm{a}}$, repaired $\mathcal{K}_\infty$ overshoot bound, state regulation via Barbalat's lemma, and wrong-sign initial gain robustness |
| `Papers/arxiv_2509_25563/AdaptiveExistence.lean` | Section VI (Thm. 2) | Global forward existence (`theorem2_exists_global_solution`), inflection-point counterexample (`theorem2_inflection_counterexample`), and static/trajectory counterexamples to literal Eq. `(32)` |

## Main Formalized Declarations

- **Section II (`PolarUnicycle.lean`)**: `PolarState`, `polarUnicycleRhs`, `desingularizedRhs`, `perturbedPlantRhs`, `hasDerivAt_mkPolarState_of_cartesian`, `globalCLF`, `one_third_norm_sq_le_globalCLF`, `globalCLF_le_three_mul_norm_sq`, `tendsto_globalCLF_cobounded`, `neg_half_lieDerivBarG1`, `neg_half_lieDerivG2`, `lieDeriv_eq_zero_iff`, `globalCLF_isStrictCLF`, `globalCLF_strictCLF_fderiv`, `not_tendsto_lieDeriv_cobounded`, `neg_half_lieDerivBarG1_k2_ne_one_counterexample`.
- **Section III-B (`LegendreFenchel.lean`, `InverseOptimal.lean`, `InverseOptimalStability.lean`)**: `IsClassKInftyOn`, `AdmissibleCostPenalty`, `derivInv`, `legendreTransform`, `fenchelYoung_le`, `fenchelYoung_eq_iff`, `legendreTransform_eq_fenchelConjugate`, `legendreQuot`, `continuous_legendreQuot`, `iocOptForwardVel`, `iocOptSteerRate`, `iocStabForwardVel`, `iocStabSteerRate`, `ioc_hjb_ineq`, `ioc_hjb_eq_iff`, `theorem1_finite_horizon_optimality`, `theorem1_opt_finite_horizon_cost`, `theorem1_infinite_horizon_optimality`, `theorem1_opt_infinite_horizon_cost`, `theorem1_opt_gas`, `theorem1_opt_isLyapunovStableOn`, `theorem1_opt_isAsympStableOn`, `theorem1_opt_exists_global_solution`, `theorem1_stab_gas`, `theorem1_stab_isLyapunovStableOn`, `theorem1_stab_isAsympStableOn`, `theorem1_stab_exists_global_solution`.
- **Sections III-A, IV & V (`CostPenalties.lean`, `InverseOptimalExamples.lean`)**: `admissibleCostPenalty_quad`, `admissibleCostPenalty_cosh`, `admissibleCostPenalty_logCos`, `admissibleCostPenalty_relay`, `quadEta_le_coshEta`, `tendsto_arsinh_div_self_atTop`, `erratum_example4_naive_eta_deriv_ne`, `basic_quadratic_inverse_optimality`, `basic_quadratic_inverse_optimality_attainment`, `basic_quadratic_gas`, `basic_quadratic_exists_global_solution`, `abs_iocOptForwardVel_cosh_le_quad`, `abs_iocOptForwardVel_logCos_lt`, `abs_iocOptSteerRate_logCos_lt`, `abs_iocOptForwardVel_relay_lt`, `abs_iocOptSteerRate_relay_lt`, `gainMargin_infinite_opt_gas`, `gainMargin_infinite_opt_exists_global_solution`, `gainMargin_infinite_stab_gas`, `gainMargin_infinite_stab_exists_global_solution`, `quad_gain_scaling_inverse_optimal`, `ioc_sign_alignment`, `arbitrarily_low_saturation_existence`, `arbitrarily_low_saturation_exists_global_solution`.
- **Section VI (`AdaptiveUnicycle.lean`, `AdaptiveExistence.lean`)**: `adaptivePlantRhs`, `adaptForwardVel`, `adaptSteerRate`, `IsC1ClassKInf`, `adaptiveCLF`, `adaptUpdate1`, `adaptUpdate2`, `hasDerivWithinAt_adaptiveCLF_comp`, `adaptiveCLF_forward_invariant_rho`, `adaptiveCLF_le_init`, `theorem2_overshoot_bound`, `theorem2_overshoot_bound_quadratic_linear`, `theorem2_state_convergence`, `theorem2_wrong_sign_initial_gain`, `theorem2_exists_global_solution`, `theorem2_inflection_counterexample`, `theorem2_eq32_sublevel_counterexample`, `theorem2_eq32_trajectory_counterexample`.
