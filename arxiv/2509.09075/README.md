# Optimal Control of an SIR Model with Noncompliance as a Social Contagion

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Chloe Ngo, Christian Parkinson, and Weinan Wang,  
> *Optimal Control of an SIR Model with Noncompliance as a Social Contagion*,  
> [`arXiv:2509.09075v3`](https://arxiv.org/abs/2509.09075) (`Revised_Manuscript1_clean.tex`).

## Formalization Notes

The notes below record three mathematical discrepancies identified while formalizing Chloe Ngo, Christian Parkinson, and Weinan Wang, *Optimal Control of an SIR Model with Noncompliance as a Social Contagion* (`arXiv:2509.09075v3`, `Revised_Manuscript1_clean.tex`). Each discrepancy is witnessed under the paper's standing assumptions by compiling counterexamples in [`Errata.lean`](Papers/arxiv_2509_09075/Errata.lean) and [`ErrataSQH.lean`](Papers/arxiv_2509_09075/ErrataSQH.lean), alongside the amended statement used in the main formalization.

---

### 1. Reproductive Ratio Formula Eq. (2.6) (`Revised_Manuscript1_clean.tex`, line 268)

#### Printed expression
Equation (2.6) displays
$$
\mathscr R_0(s, s^*) = \frac{\beta\Big[(1-\alpha)^2\Big(1 + \frac{\alpha\mu s^*/(1-\alpha)-\eta}{\gamma+\eta+\nu+\delta+(\mu^*-\mu)s^*}\Big)s + \Big(1-\frac{\alpha\nu}{\gamma+\eta+\nu+\delta+(\mu^*-\mu) s^*}\Big)s^*\Big]}{\gamma+\delta+\frac{\eta\nu}{\gamma+\eta+\nu+\delta+(\mu^*-\mu)s^*}},
$$
writing $\alpha \mu s^*/(1-\alpha) - \eta$ in the first nested numerator instead of $\alpha (\mu^* - \mu) s^*/(1-\alpha) - \eta$ (defined via `\omu` on line 98).

#### Mathematical discrepancy and counterexamples
Evaluating the true next-generation matrix spectral radius $\rho(F V^{-1})$ (`trace_nextGenF_mul_inv_nextGenV`, `norm_eigenvalue_le_reprodRatio`) gives $(\mu^* - \mu)$ in both nested fractions (`reprodRatio_eq_nested_fraction`). The literal printed expression (`printedReprodRatio`) agrees with $\rho(F V^{-1})$ when $s^* = 0$ (`printedReprodRatio_eq_reprodRatio_of_sStar_eq_zero`) or $\mu^* = 2\mu$ (`printedReprodRatio_eq_reprodRatio_of_muStar_eq_two_mul`), but for general $s^* > 0$ and $\mu^* \neq 2\mu$:

* **Proposition 2.2(i) ($\mu$-monotonicity) fails**: `printedReprodRatio_not_antitone_mu` exhibits valid parameters $(\beta,\gamma,\delta,\mu^*,\alpha,\eta,\nu,s,s^*) = (1,1,1,10,1/2,0,0,1,1)$ where increasing $\mu$ from $0$ to $10$ raises `printedReprodRatio` from $5/8$ to $5/4$.
* **Proposition 2.2(i) ($\alpha$-monotonicity) fails**: `printedReprodRatio_not_antitone_alpha` exhibits valid parameters with $\mu = \mu^* = 10$ where increasing $\alpha$ from $0$ to $1/5$ raises `printedReprodRatio` from $1$ to $61/50$.
* **Proposition 2.2(ii) ($s^*$-monotonicity along $s+s^*=b/\delta$) fails**: `printedReprodRatio_not_monotone_dfeSlice` exhibits valid parameters where increasing $s^*$ from $2$ to $4$ along $s+s^*=4$ lowers `printedReprodRatio` from $15/4$ to $2$.
* **Theorem 2.3(ii) threshold fails in both directions**:
  * `printedReprodRatio_lt_one_while_reprodRatio_gt_one_dfe2`: at $(s_2, s_2^*) = (1/2, 7/2)$, `printedReprodRatio = 319/320 < 1` while `reprodRatio = 737/720 > 1` and the infectious Jacobian $F - V$ has determinant $-17/40 < 0$ and a positive real eigenvalue.
  * `reprodRatio_lt_one_while_printedReprodRatio_gt_one_dfe2`: at $(s_2, s_2^*) = (1, 3)$, `reprodRatio = 493/500 < 1` while `printedReprodRatio = 2059/2000 > 1` and $F - V$ is Hurwitz stable.

#### Formalization
[`ReproductiveRatio.lean`](Papers/arxiv_2509_09075/ReproductiveRatio.lean) defines `reprodRatio` as the true next-generation spectral radius $\rho(F V^{-1})$ (equivalent to Eq. (2.6) with $\mu^* - \mu$ in both terms, `reprodRatio_eq_nested_fraction`). With `reprodRatio`, all parts of Proposition 2.2 and Theorem 2.3 hold unconditionally.

---

### 2. Missing Integration-by-Parts Sign in Weak Formulations Eq. (3.6) and Eq. (3.7) (`Revised_Manuscript1_clean.tex`, lines 329 and 347)

#### Printed expression
Equations (3.6) and (3.7) state that for every $\phi \in C_c^1([0, T]; \mathbb{R}^6)$,
$$
\int_0^T \langle x(t), \phi'(t) \rangle\, dt = \int_0^T \langle f(x(t), u(t)), \phi(t) \rangle\, dt.
$$

#### Mathematical discrepancy and counterexample
Integrating $\int_0^T \langle x'(t), \phi(t) \rangle\, dt$ by parts when $\phi$ is compactly supported in $(0, T)$ yields a minus sign:
$$
-\int_0^T \langle x(t), \phi'(t) \rangle\, dt = \int_0^T \langle f(x(t), u(t)), \phi(t) \rangle\, dt.
$$
With the sign omitted (`SatisfiesPrintedWeakEq`), `not_satisfiesPrintedWeakEq_counterexample` constructs the Carathéodory solution on $[0, 1]$ from $x_0 = 0$ with $u = 0$ and $(b, \delta, \beta, \gamma, \xi, \mu^*) = (1, 1, 1, 1, 0, 1)$ together with a compactly supported $C^1$ test vector $\phi$, showing that both sides are strictly nonzero and equal in magnitude with opposite signs (`SatisfiesBehavioralWeakEq` holds, while `SatisfiesPrintedWeakEq` fails).

#### Formalization
[`SobolevWeakSol.lean`](Papers/arxiv_2509_09075/SobolevWeakSol.lean) defines `SatisfiesBehavioralWeakEq` with the integration-by-parts minus sign and proves equivalence with Carathéodory solutions (`isBehavioralWeakSol_iff_isBehavioralCaratheodorySol`), used in Step 1 (`controlToState_weaklyClosed`) of [`WeakL2Convergence.lean`](Papers/arxiv_2509_09075/WeakL2Convergence.lean).

---

### 3. Unconstrained SQH Updates and the BV Lower Bound in Theorem 4.3(a) (`Revised_Manuscript1_clean.tex`, lines 410 and 468)

#### Printed statement
Step (ii) of Algorithm 1 (line 410) updates controls pointwise over the control box $U_{\mathrm{ad}}$:
$$
u^{(k+1)}(t) = \arg\min_{w \in U_{\mathrm{ad}}} \mathcal{H}_\varepsilon\bigl(x^{(k)}(t), p^{(k)}(t), u^{(k)}(t), w\bigr),
$$
without imposing the total-variation constraint $\mathrm{TV}(u_i) \le M$ from Eq. (3.3). Theorem 4.3(a) (line 468) then asserts that the monotone limit $J^*$ of $\{J(x^{(k)}, u^{(k)})\}$ satisfies
$$
J^* \ge \min_{u \in \mathscr{U}_{\mathrm{ad}}} J(x, u).
$$

#### Mathematical discrepancy and counterexamples
Because Step (ii) only constrains pointwise values in $U_{\mathrm{ad}}$, iterates $u^{(k)}$ belong to $L^\infty([0, T]; U_{\mathrm{ad}})$ and need not remain in $\mathscr{U}_{\mathrm{ad}}$. Setting $M = 0$ forces every control in $\mathscr{U}_{\mathrm{ad}}$ to be Lebesgue-a.e. constant (`exists_ae_eq_const_of_mem_admissibleControls_zero` in [`Errata.lean`](Papers/arxiv_2509_09075/Errata.lean)), while for every $0 \le M < 1$ (including $M = 1/2 > 0$, where `discontinuous_control_mem_admissibleControls_half` constructs a genuinely discontinuous non-a.e.-constant control in $\mathscr{U}_{\mathrm{ad}}$), pointwise auxiliary-Hamiltonian minimization produces controls whose variation exceeds $M$ and strictly decreases the cost functional below $\min_{u \in \mathscr{U}_{\mathrm{ad}}} J(\mathcal{S}(u), u)$:

* `sqh_unconstrained_step_below_bv_min` exhibits valid parameters on $[0, 10^{-3}]$ for every $0 \le M < 1$ with $x_0 = (0, 1, 0, 0, 0, 0)$ and convex policy cost (`r(x) = 8000(I + I^*)`, `\ell(u) = \sum |u_i| + \frac{1}{2}\sum u_i^2`) such that starting Algorithm 1 at an optimal control $u^* \in \mathscr{U}_{\mathrm{ad}}$, any single pointwise step with sufficiently large $\varepsilon$ yields $u_1 \notin \mathscr{U}_{\mathrm{ad}}$ satisfying $J(\mathcal{S}(u_1), u_1) < \min_{u \in \mathscr{U}_{\mathrm{ad}}} J(\mathcal{S}(u), u)$.
* `sqh_unconstrained_seq_limit_below_bv_min` constructs the full monotone-decreasing SQH sequence initialized at $u^*$, showing its limit satisfies $J^* < \min_{u \in \mathscr{U}_{\mathrm{ad}}} J(\mathcal{S}(u), u)$ for all $0 \le M < 1$.

#### Formalization
[`SQHMethod.lean`](Papers/arxiv_2509_09075/SQHMethod.lean) formalizes both the unconditional lower bound over measurable admissible controls $L^\infty([0, T]; U_{\mathrm{ad}})$ (`sqhSequence_tendsto_cost`),
$$
J^* \ge \inf_{u \in L^\infty([0, T]; U_{\mathrm{ad}})} J(\mathcal{S}(u), u),
$$
and the conditional lower bound over $\mathscr{U}_{\mathrm{ad}}$ (`sqhSequence_min_admissibleControls_le_of_mem`) under the hypothesis that all SQH iterates remain in $\mathscr{U}_{\mathrm{ad}}$ (instantiated non-vacuously at $\mathrm{DFE}_1$ with $M = 1$ in `scenario1_dfe1_sqh_bv_nonvacuity` in [`Scenarios.lean`](Papers/arxiv_2509_09075/Scenarios.lean)).

## Source & Attribution

- **Title**: *Optimal Control of an SIR Model with Noncompliance as a Social Contagion*
- **Author(s)**: Chloe Ngo, Christian Parkinson, Weinan Wang
- **Copyright**: Copyright © 2026 Chloe Ngo, Christian Parkinson, Weinan Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.09075 (`arXiv:2509.09075v3`); arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

All formalized definitions, theorems, propositions, lemmas, algorithms, and counterexamples are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

### Additional Scope Notes

* **Global asymptotic stability remark after Theorem 2.3** (`Revised_Manuscript1_clean.tex:292`): Section 2 proves local asymptotic stability and instability in Theorem 2.3 (formalized in full in `dfeStability_part1`, `dfeStability_part2`, `dfeStability_part3`), and briefly remarks that global asymptotic stability holds via Lyapunov functions constructed in `[PW3]` (*Math. Biosciences* 392, 2026) without giving that proof in this paper.
* **Pontryagin Minimum Principle optimality system** (`Revised_Manuscript1_clean.tex:371–380`): Section 3.1 recalls the necessary first-order Pontryagin conditions Eq. (3.10)–(3.12) from textbook sources (`[Athans, Liberzon, Pontryagin, CTTextbook]`) without proving necessity inside this manuscript. `SQHMethod.lean` formalizes the behavioral PMP system (`IsBehavioralPMPSystem`), proves the Bolza-cost equivalence (`costFunctional_eq_bolzaCost`), and proves global Mangasarian–Pontryagin sufficiency for piecewise-$C^1$ Pontryagin triples (`costFunctional_le_of_behavioralPMP_of_piecewise`) via `PaperLib.Optimization.Control.MaximumPrinciple.Basic`.
* **Numerical simulations and Section 5 scenarios** (`Revised_Manuscript1_clean.tex:602–714`): The 8 MATLAB figure groups (Figures 2–8) illustrate explicit-Euler simulations ($\Delta t = 0.1$). `Scenarios.lean` formalizes the exact Section 5 cost functional Eq. (5.1), the closed-form Borel-measurable SQH pointwise minimizer `policyAuxHMinimizer` (yielding unconditional Algorithm 1 convergence on Eq. (5.1)), the $L^1$ bang-no-bang property (`bangNoBang_of_d2_eq_zero`), the Scenario 1 reproductive-ratio thresholds reported in the text, and joint non-vacuity theorems instantiating the paper's hypotheses simultaneously across Scenarios 1–3.
* **Statement discrepancies and repairs**: Three mathematical discrepancies between the printed manuscript and the underlying derivations (Eq. (2.6), Eq. (3.6)/Eq. (3.7), and Theorem 4.3(a)) are amended in the main formalization and witnessed by compiling counterexamples in `Errata.lean` and `ErrataSQH.lean`. See `## Formalization Notes` for details.

## Module Architecture

Root export: [`Papers/arxiv-2509.09075.lean`](Papers/arxiv_2509_09075/). All project declarations live inside `namespace Papers.arxiv_2509_09075`.

| Module | Summary |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2509_09075/Defs.lean) | Classical SIR (Eq. (2.1)) and behavioral SIR (Eq. (2.2)) drifts, `noncompliantPop`, `totalPop`, inward orthant bounds, Lipschitz/boundedness estimates, `admissibleControlBox` (Eq. (3.2)), and `IsMeasurableAdmissibleControl`. |
| [`WellPosedness.lean`](Papers/arxiv_2509_09075/WellPosedness.lean) | `IsBehavioralCaratheodorySol`, Proposition 2.1 (`existsUnique_behavioralCaratheodorySol`), total-population law Eq. (2.3), `controlToState`, and `costFunctional` (Eq. (3.1)). |
| [`Equilibria.lean`](Papers/arxiv_2509_09075/Equilibria.lean) | Constant controls `constControl`, disease-free state `dfeState`, classification of nonnegative DFEs (Eq. (2.4)–(2.5)), $\xi \to 0^+$ limits, worst-case values, and $\partial s_3^* / \partial \xi > 0$. |
| [`ReproductiveRatio.lean`](Papers/arxiv_2509_09075/ReproductiveRatio.lean) | Next-generation matrices $(F, V)$, true spectral radius `reprodRatio`, literal printed formula `printedReprodRatio`, and Proposition 2.2 (`antitoneOn_reprodRatio_*`, `monotoneOn_reprodRatio_dfeSlice`, `monotoneOn_reprodRatio_dfe3_xi`). |
| [`DFELinearization.lean`](Papers/arxiv_2509_09075/DFELinearization.lean) | Behavioral SIS subpopulation dynamics remark, $6 \times 6$ DFE Jacobian `dfeJacobianMatrix`, block-triangular characteristic polynomial factorization, Hurwitz equivalences, and positive eigenvector lift. |
| [`DFEStability.lean`](Papers/arxiv_2509_09075/DFEStability.lean) | General $C^1$ Hurwitz asymptotic stability, Chetaev hyperbolic instability in invariant sets, and Theorem 2.3 (`dfeStability_part1`, `dfeStability_part2`, `dfeStability_part3`). |
| [`AdmissibleBV.lean`](Papers/arxiv_2509_09075/AdmissibleBV.lean) | BV control space `admissibleControls` (Eq. (3.3), Eq. (3.4)), convexity, Helly selection, and strong $L^2$ sequential closure. |
| [`SobolevWeakSol.lean`](Papers/arxiv_2509_09075/SobolevWeakSol.lean) | $(H^1(0, T))^6$ lift `controlToStateH1`, repaired weak formulation (`SatisfiesBehavioralWeakEq`, `IsBehavioralWeakSol`), and $L^2$-Lipschitz continuity of $\mathcal{S}$ (Lemma 3.2, `exists_lipschitz_L2_controlToState`). |
| [`WeakL2Convergence.lean`](Papers/arxiv_2509_09075/WeakL2Convergence.lean) | Weak $L^2$ convergence (`IsWeakL2Tendsto`), weak sequential compactness, weak $L^2$ closure of $\mathscr{U}_{\mathrm{ad}}$, Step 1 (`controlToState_weaklyClosed`), and Step 2 (`tendsto_L2_controlToState_of_weakL2`). |
| [`VariationalLSC.lean`](Papers/arxiv_2509_09075/VariationalLSC.lean) | Hyperrectangle corner bounds, Step 3 weak-$L^2$ lower semicontinuity (`integral_le_liminf_of_isWeakL2Tendsto`), and `reducedCost` (Eq. (3.8)) lower boundedness. |
| [`OptimalControl.lean`](Papers/arxiv_2509_09075/OptimalControl.lean) | Theorem 3.1 (`exists_optimalControl`, `exists_optimalControl_trajectory`): direct-method existence of optimal BV controls and trajectories. |
| [`CostateHamiltonian.lean`](Papers/arxiv_2509_09075/CostateHamiltonian.lean) | Pontryagin Hamiltonian Eq. (3.9), SQH auxiliary Hamiltonian Eq. (4.1), state Jacobian `behavioralSIRStateFDeriv`, backward costate ODE Eq. (3.11), and uniform $L^\infty$ bounds. |
| [`CostateEstimate.lean`](Papers/arxiv_2509_09075/CostateEstimate.lean) | Exact cost-Hamiltonian remainder identity (Eq. (4.4)–(4.6)) and Lemma 4.1 (`exists_costFunctional_sub_le_hamiltonian_add_sq` and variants). |
| [`SQHMethod.lean`](Papers/arxiv_2509_09075/SQHMethod.lean) | `IsBehavioralPMPSystem`, Mangasarian–Pontryagin sufficiency, Theorem 4.2 (`sqh_sufficient_decrease_of_minimizer`, `sqh_sufficient_decrease_of_ge`), constructive Algorithm 1 (`runSQHAlgorithm`), and Theorem 4.3 (`sqhSequence_tendsto_cost`, `sqhSequence_min_admissibleControls_le_of_mem`, `sqhSequence_tendsto_L2_control_diff`, `sqhSequence_tendsto_L2_state_diff`). |
| [`Scenarios.lean`](Papers/arxiv_2509_09075/Scenarios.lean) | Policy cost Eq. (5.1), closed-form Borel-measurable SQH minimizer `policyAuxHMinimizer`, bang-no-bang property (`bangNoBang_of_d2_eq_zero`), Scenarios 1–3 joint non-vacuity, and `scenario1_dfe1_sqh_bv_nonvacuity`. |
| [`Errata.lean`](Papers/arxiv_2509_09075/Errata.lean) | Counterexamples for printed Eq. (2.6) and signless Eq. (3.6), plus `M = 0` BV constancy (`exists_ae_eq_const_of_mem_admissibleControls_zero`). |
| [`ErrataSQH.lean`](Papers/arxiv_2509_09075/ErrataSQH.lean) | Counterexamples for unmodified Theorem 4.3(a) for all `0 ≤ M < 1` (`sqh_unconstrained_step_below_bv_min`, `sqh_unconstrained_seq_limit_below_bv_min`) and non-constant `M = 1 / 2` BV witness (`discontinuous_control_mem_admissibleControls_half`). |

## Source Correspondence

| Paper Reference (`Revised_Manuscript1_clean.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Eq. (2.1) (lines 218–224) | `basicSIRDrift` |
| Eq. (2.2) (lines 225–233) | `behavioralSIRDrift`, `noncompliantPop`, `totalPop`, `behavioralSIRDrift_inward` |
| Proposition 2.1 (lines 247–249) | `IsBehavioralCaratheodorySol`, `existsUnique_behavioralCaratheodorySol`, `controlToState` |
| Eq. (2.3) (line 251) | `IsBehavioralCaratheodorySol.totalPop_eq`, `IsBehavioralCaratheodorySol.totalPop_le` |
| Eq. (2.4)–(2.5) (lines 253–265) | `dfe1Susceptible`, `dfe2Compliant`, `dfe2Noncompliant`, `dfe3Compliant`, `dfe3Noncompliant`, `nonneg_dfe_iff_of_xi_eq_zero`, `nonneg_dfe_iff_of_xi_mem_Ioc`, `tendsto_dfe3_nhdsGT_zero_of_le`, `tendsto_dfe3_nhdsGT_zero_of_gt` |
| Eq. (2.6) (lines 267–270) | `nextGenF`, `nextGenV`, `reprodRatio`, `printedReprodRatio`, `norm_eigenvalue_le_reprodRatio`, `reprodRatio_worstCase`, `reprodRatio_bestCase` |
| Proposition 2.2 (lines 273–278) | `antitoneOn_reprodRatio_alpha`, `antitoneOn_reprodRatio_eta`, `antitoneOn_reprodRatio_mu`, `antitoneOn_reprodRatio_nu`, `monotoneOn_reprodRatio_dfeSlice` |
| Theorem 2.3 (lines 284–290) | `dfeStability_part1`, `dfeStability_part2`, `dfeStability_part3` |
| Behavioral SIS remark (lines 294–302) | `hasDerivWithinAt_behavioralSIS_of_ode`, `behavioralSIS_threshold_iff` |
| $\partial s_3^* / \partial \xi > 0$ (lines 306–311) | `hasDerivAt_dfe3Noncompliant`, `deriv_dfe3Noncompliant_pos`, `monotone_dfe3Noncompliant`, `monotoneOn_reprodRatio_dfe3_xi` |
| Eq. (3.1)–(3.6) (lines 319–330) | `costFunctional`, `admissibleControlBox`, `admissibleControls`, `SatisfiesBehavioralWeakEq`, `IsBehavioralWeakSol`, `isBehavioralWeakSol_iff_isBehavioralCaratheodorySol` |
| Theorem 3.1 (lines 334–358) | `controlToState_weaklyClosed`, `tendsto_L2_controlToState_of_weakL2`, `integral_le_liminf_of_isWeakL2Tendsto`, `exists_optimalControl`, `exists_optimalControl_trajectory` |
| Lemma 3.2 (lines 362–367) | `controlToStateH1`, `exists_norm_controlToStateH1_le`, `exists_lipschitz_L2_controlToState`, `exists_lipschitz_L2_controlToState_admissibleControls` |
| Eq. (3.9)–(3.12) (lines 371–379) | `behavioralHamiltonian`, `IsBehavioralCostateSol`, `existsUnique_behavioralCostateSol`, `IsBehavioralPMPSystem`, `costFunctional_le_of_behavioralPMP_of_piecewise` |
| Eq. (4.1), Algorithm 1 (lines 387–431) | `auxHamiltonian`, `IsPointwiseAuxHMinimizer`, `sqhControlSeq`, `sqhAcceptedEps`, `runSQHAlgorithm`, `runSQHAlgorithm_terminates` |
| Lemma 4.1 (Eq. (4.3)–(4.7), lines 435–451) | `costFunctional_sub_eq_hamiltonian_add_remainder`, `exists_costFunctional_sub_hamiltonian_abs_le`, `exists_costFunctional_sub_le_hamiltonian_add_sq`, `exists_costFunctional_sub_rev_le_hamiltonian_add_sq` |
| Theorem 4.2 (lines 453–462) | `sqh_sufficient_decrease_of_minimizer`, `sqh_sufficient_decrease_of_ge` |
| Theorem 4.3 (lines 466–477) | `sqhSequence_antitone_cost`, `sqhSequence_tendsto_cost`, `sqhSequence_min_admissibleControls_le_of_mem`, `sqhSequence_tendsto_L2_control_diff`, `sqhSequence_tendsto_L2_state_diff`, `exists_kMax_runSQHAlgorithm_stops_by_tol` |
| Section 5 (Eq. (5.1), bang-no-bang, Scenarios 1–3, lines 602–714) | `policyRunningCost`, `policyControlCost`, `policyAuxHMinimizer`, `exists_policySQHSequence`, `bangNoBang_of_d2_eq_zero`, `scenario_joint_nonvacuity`, `scenario1_*`, `scenario2_joint_nonvacuity`, `scenario3_joint_nonvacuity` |
