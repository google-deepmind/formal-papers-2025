# Backcasting the Optimal Decisions in Transport Systems (`arXiv:2502.02622`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical models, analytical optimality derivations, sensitivity
analysis, and policy-comparison results from *Backcasting the Optimal Decisions in Transport
Systems: An Example with Electric Vehicle Purchase Incentives* (`arXiv:2502.02622v1`,
submitted 2025-02-04). All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The following typographical and indexing discrepancies were identified when formalizing
`main.tex` (`arXiv:2502.02622v1`, submitted 2025-02-04). Each item
is accompanied by an explicit compiling counterexample in
[`ErrataCounterexamples.lean`](Papers/arxiv_2502_02622/ErrataCounterexamples.lean), verified under standard Lean axioms on
positive, non-degenerate parameters satisfying all standing model hypotheses, together with the
amended statement proved in [`ReducedOrderModel.lean`](Papers/arxiv_2502_02622/ReducedOrderModel.lean) or
[`FullOrderModel.lean`](Papers/arxiv_2502_02622/FullOrderModel.lean).

### 1. Cumulative emission double-sum limits and decay exponent

- **Source location**: `main.tex` (`arXiv:2502.02622v1`), Section 2.2,
  Eqs. (11) and (22).
- **Note**: Integrating Eq. (3) ($\mathcal{E}(t) = \mathcal{E}(t-1) + \epsilon_1 M S_1(t)$)
  from $t_0 + 1$ to $T$ sums $M \epsilon_1 S_1(t)$ over $t = t_0 + 1, \dots, T$. Eqs. (11) and
  (22) instead substitute the terminal-time expression $S_1(T)$ into the summand (using $\eta^T$
  and inner upper limit $T$, and omitting $\mathcal{E}(t_0)$ in Eq. (22)), summing $T - t_0$
  copies of $M \epsilon_1 S_1(T)$ rather than the intermediate annual stocks $S_1(t)$.
- **Counterexamples**: `Papers.arxiv_2502_02622.erratum_cumEsol_counterexample` and
  `Papers.arxiv_2502_02622.erratum_ETlam_counterexample` (both at $t_0 = 0$, $T = 2$,
  $\mathcal{E}(0) = 0$, $\eta = 1/2$, $M = \epsilon_1 = 1$, positive sales $N(t) > 0$, showing
  `11/8 ≠ 5/4` for Eq. (11) and strict inequality `<` for Eq. (22) at $\nu_0 = 5$
  with strictly positive optimal controls $u^*(t) > 0$).
- **Formalized statement**: `Papers.arxiv_2502_02622.reducedCumEmission_eq` (and
  `reducedCumEmission_eq_weighted_sum`), using $\eta^{t - t_0} S_1(t_0) + \sum_{\tau = t_0 + 1}^t
  \eta^{t - \tau} N(\tau) P_1(\tau, u(\tau))$ inside the outer sum over $t \in [t_0 + 1, T]$.

### 2. Initial-time shift `t₀ > 0` in reduced-order stock and adjoint exponents

- **Source location**: `main.tex` (`arXiv:2502.02622v1`), Section 2.2,
  Eq. (10), the adjoint solution Eq. (19), and the definition of $a(t)$ following Eq. (21).
- **Note**: Eq. (10) writes $\eta^T S_1(t_0)$ rather than
  $\eta^{T - t_0} S_1(t_0)$, and Eq. (19) and the definition of $a(t)$ following Eq. (21) write
  the exponents $T - t + t_0$ and $T - (t - t_0)$ rather than $T - t$. All three expressions
  coincide with the exact formulas when $t_0 = 0$, but when $t_0 > 0$ (for example, $t_0 = 2022$
  in Section 3) Eq. (10) differs from the state recursion Eq. (2) and Eq. (19) violates the
  transversality condition $\lambda(T) = 0$.
- **Counterexample**: `Papers.arxiv_2502_02622.erratum_initialTime_counterexample` (at $t_0 = 1$,
  $T = 2$, $\eta = 1/2$, $M = \epsilon_1 = \nu_0 = 1$, positive sales $N(2) = 1/2$, showing
  $S_1(2) = 3/4 \ne 1/2$, $\lambda_{\mathrm{lit}}(2) = 1/2 \ne 0$, and $a_{\mathrm{lit}}(2) =
  \frac{3}{2}\ln 2 - 1 \ne \ln 2 - 1$).
- **Amended statements**: `Papers.arxiv_2502_02622.reducedStock1_eq`,
  `reducedAdjointLambda_closed_form`, and `reducedCoeffA_eq_div` (with `reducedStock1_eq_zero`
  recovering the $t_0 = 0$ special case).

### 3. Grouping and vehicle-type summation in the full-order sales equation

- **Source location**: `main.tex` (`arXiv:2502.02622v1`), Section 2.3,
  Eq. (28) (and Eq. (29)).
- **Note**: The explicit formula for $N(t, \mathbf{s}(t-1))$ in Eq. (28) writes
  $\frac{G(t)}{M(t)} - \sum_{v, a=1}^{A-1} \eta_a S_{v,a-1}(t-1) + \eta_A S_{v,A-1}(t-1) +
  \eta_A S_{vA}(t-1)$, omitting grouping parentheses and the summation over $v$ on the two
  age-$A$ survival terms. Fleet balance $\sum_{v,a} S_{va}(t) = G(t)/M(t)$ and the adjoint
  equations Eqs. (31)–(32) require subtracting the full sum over $v$ of all surviving
  vehicles. (Separately, Eq. (29) writes $\eta_A(t)$ where the survival rate $\eta_A$ is
  time-independent.)
- **Counterexample**: `Papers.arxiv_2502_02622.erratum_fullSales_counterexample` (at $A = 2$,
  $G = 10$, $M = 1$, $\eta \equiv 1/2$, $S_{va} \equiv 1$, $P_1 = 1/2$, showing that `fullSales`
  equals $7$ with conserved total stock $10 = G/M$, whereas both literal sign readings give
  sales $10$ or $11$ and total stocks $13 \ne 10$ and $14 \ne 10$).
- **Amended statements**: `Papers.arxiv_2502_02622.fullSales`, `fullSales_eq_repaired`,
  `fullStep_sum_eq_div`, and `hasDerivAt_fullHamiltonian_stock_last`.

## Source & Attribution

- **Title**: *Backcasting the Optimal Decisions in Transport Systems: An Example with Electric Vehicle Purchase Incentives*
- **Author(s)**: Vinith Lakshmanan, Xavier Guichet, Antonio Sciarretta
- **Copyright**: Copyright © 2025 Vinith Lakshmanan, Xavier Guichet, Antonio Sciarretta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.02622 (`arXiv:2502.02622v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical and structural results of the compiled source
(`main.tex` and its companion TikZ/pgfplots figures in
`figParc/` and `figParc_aac/`):

- **Logit discrete choice, Bass diffusion, and empirical calibration** (`LogitAndBass.lean`):
  the two-type vehicle utility and logit probability decomposition, monotonicity and exact
  derivatives with respect to the EV purchase incentive, the continuous-time Bass ODE solution and
  quadratic peak rate, the discrete Euler Bass recurrence matching the paper's adoption plot, and
  the calibration formulas for survival rates, quadratic emission factors, and mileage.
- **Reduced-order optimal control problem and Lambert $W$ solution** (`ReducedOrderModel.lean`):
  state evolution and repaired closed-form integration, the discrete-time Hamiltonian and
  Euler–Lagrange adjoint equations, unique closed-form Lambert $W$ optimal control law, exact
  sensitivity derivatives, monotonicity in the shooting multiplier, global optimality among
  feasible policies, and existence and uniqueness of the shooting parameter.
- **Full-order age-structured model and reference scenarios** (`FullOrderModel.lean`):
  the $(A+1)$-age-class fleet transition, exact fleet conservation, control independence of total
  stock by age and annual sales, the full-order Hamiltonian and all four first-order optimality
  derivatives, ordering theorems across the reference scenarios (`BI`, `IP`, `IC`, `I0`), and a
  complete non-vacuity instantiation on the Metropolitan France parameter set (`2022–2050`, `A = 30`).
- **Source discrepancy witnesses** (`ErrataCounterexamples.lean`):
  explicit counterexamples on positive, non-degenerate parameter values for three formula
  discrepancies in the preprint, detailed in `## Formalization Notes`.

Boundary of formalization: numerical solutions produced by the external Python `scipy.optimize`
(`trust-constr`) solver in Table 3 and the optimal trajectory plots are numerical outputs rather
than closed-form algebraic theorems; the formalization verifies the exact governing equations,
first-order optimality conditions, qualitative policy ordering, and parameter validity.

## Section-to-Module Mapping

| Source section / figure | Lean module | Main declarations |
|:--- |:--- |:--- |
| §2.2 Logit choice (Eqs. (4)–(9)) | `LogitAndBass.lean` | `vehicleUtility`, `logitProb1`, `logitProb2`, `logitChoice_eq_logitProb1`, `hasDerivAt_logitProb1` |
| §3.1 Bass ODE & `figParc/AdoptionCoeff.tex` | `LogitAndBass.lean` | `bassCumAdoption`, `bassCoeff`, `hasDerivAt_bassCumAdoption`, `bassPeak_france`, `bassEulerCoeff` |
| §3.1 Calibration (Table 2, Section 3.1) | `LogitAndBass.lean` | `quadEmissionFactor`, `ageEmissionFactor`, `calibratedSurvivalRate`, `calibratedMileage` |
| §2.2 Reduced-order dynamics (Eqs. (1)–(12)) | `ReducedOrderModel.lean` | `reducedSales`, `reducedStock1_eq`, `reducedCumEmission_eq`, `reducedTotalBudget` |
| §2.2 Hamiltonian & adjoints (Eqs. (16)–(20)) | `ReducedOrderModel.lean` | `reducedHamiltonian`, `reducedAdjointLambda_step`, `hasDerivAt_reducedHamiltonian_control_eq_zero_iff` |
| §2.2 Lambert $W$ control, sensitivities & shooting | `ReducedOrderModel.lean` | `reducedOptControl_eq_iff`, `reducedCumEmission_opt_eq_lambertW_sum`, `reducedTotalBudget_opt_eq_lambertW_sum`, `hasDerivAt_inv_one_add_lambertW`, `hasDerivAt_lambertW_budget_term`, `reducedOptControl_isGlobalMin`, `existsUnique_shooting_nu₀` |
| §2.3 Full-order dynamics (Eqs. (25)–(28)) | `FullOrderModel.lean` | `fullSales`, `fullSales_eq_repaired`, `fullStep`, `fullStep_sum_eq_div`, `fullSalesAt_indep` |
| §2.3 Full-order Hamiltonian & adjoints (Eqs. (29)–(33)) | `FullOrderModel.lean` | `fullHamiltonian`, `hasDerivAt_fullHamiltonian_control`, `hasDerivAt_fullHamiltonian_stock_lt`, `hasDerivAt_fullHamiltonian_stock_last`, `hasDerivAt_fullHamiltonian_cumEmission` |
| §3.2–3.3 Reference scenarios & France witness | `FullOrderModel.lean` | `policyI0`, `policyIC`, `policyIP`, `policy_order_cumEmission_and_evStock`, `france_params_valid`, `france_policy_ordering` |
| Formula discrepancy counterexamples | `ErrataCounterexamples.lean` | `erratum_cumEsol_counterexample`, `erratum_ETlam_counterexample`, `erratum_initialTime_counterexample`, `erratum_fullSales_counterexample` |
| Umbrella export | `../arxiv_2502_02622.lean` | Re-exports all four modules |
