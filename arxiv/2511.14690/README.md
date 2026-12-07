# On the Modified Eguchi-Oki-Matsumura System (`arXiv:2511.14690v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of P. O. Mchedlov-Petrosyan and L. N. Davydov,
*"On the Modified Eguchi-Oki-Matsumura System"* (`arXiv:2511.14690v1`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Section 3, Equation `(3.21)` and Table 1 (`Modified_Eguchi_Mchedlov.tex:167-194`) — Endpoint Positivity for $\gamma < 0$**:
   In `arXiv:2511.14690v1`, Section 3 requires the concentration profile $u(z) = \gamma v(z) + \beta$ to be strictly positive everywhere on $\mathbb{R}$. Assuming $v_1 < v_2$ are the asymptotic roots in `(2.14)`, Equation `(3.21)` checks only the $v \to v_1$ asymptote:
   $$\gamma v_1 + \beta > 0 \iff \beta - \gamma \sqrt{b(\gamma^2 + 1) - \beta^2} > 0.$$
   When $\gamma < 0$, the affine function $v \mapsto \gamma v + \beta$ is strictly decreasing on $(v_1, v_2)$, so its infimum on $\mathbb{R}$ is the $v \to v_2$ asymptote $\gamma v_2 + \beta = (\beta + \gamma \sqrt{b(\gamma^2 + 1) - \beta^2})/(\gamma^2 + 1)$, not $\gamma v_1 + \beta$. Consequently, `(3.21)` is not sufficient for positivity when $\gamma < 0$: for $\beta < 0$ and $\gamma < 0$ with $\beta^2 < \gamma^2 b$ (and also for $\beta > 0$ and $\gamma < 0$ with $\beta^2 < \gamma^2 b$), the one-sided inequality `(3.21)` holds at $v \to v_1$ even though $\gamma v_2 + \beta < 0$ and $u(z)$ takes negative values (whereas for $\beta < 0$ and $\gamma < 0$ with $\beta^2 > \gamma^2 b$, inequality `(3.21)` fails since $\beta - \gamma \sqrt{b(\gamma^2 + 1) - \beta^2} < 0$, and $u(z) < 0$ everywhere).

   **Formalization & Counterexample**: In `Papers/arxiv_2511_14690/PositivityAndClassification.lean`, `concentration_positivity_iff` establishes the exact characterization for both signs of $\gamma$: both asymptotic limits $\gamma v_1 + \beta$ and $\gamma v_2 + \beta$ are positive if and only if $\beta > 0$ and $\beta^2 > \gamma^2 b = (y - 1)b$ (`(3.22)`), and $u(z) > 0$ for all $z \in \mathbb{R}$ ($\kappa \ne 0$) if and only if $\beta > 0$ and $\beta^2 \ge \gamma^2 b$. The theorem `gamma_neg_one_sided_positivity_counterexample` provides a compiling counterexample ($b = 2, \gamma = -1, \beta = -1, \kappa = 1$) satisfying `(3.21)` for which $u(0) = -1/2 < 0$. Under uniform positivity $\beta > 0 \land \beta^2 > (y - 1)b$, `table1_sign_classification` recovers the full sign classification of Table 1.

2. **Section 3, Equations `(3.23)`–`(3.24)` and Appendix 2 (`Modified_Eguchi_Mchedlov.tex:172-183, 281-302`) — Unconditional Positivity of $P_3(y)$ on $[3/2, y_2)$**:
   In `arXiv:2511.14690v1`, Appendix 2 assumes that when $\frac{15}{4} D + 3a - b < 0$, the cubic polynomial $P_3(y) = y^3 + \frac{a + b - D}{D} y^2 - \frac{4b}{D} y + \frac{4b}{D}$ (`(A2.2)`) has two real roots $\hat{y}_2 < \hat{y}_3$ inside $(3/2, y_2)$, splitting the allowed interval into $(3/2, \hat{y}_2) \cup (\hat{y}_3, y_2)$. In fact, $P_3(y)$ satisfies the exact sum-of-squares decomposition
   $$P_3(y) = y^2(y - 1) + \frac{a}{D} y^2 + \frac{b}{D}(y - 2)^2.$$
   Whenever $a > 0$, $b > 0$, and $D > 0$, every term on the right-hand side is non-negative for all $y \ge 1$ and $\frac{a}{D} y^2 > 0$, so $P_3(y) > 0$ holds on the entire interval $[3/2, y_2)$ regardless of whether $\frac{15}{4} D + 3a > b$.

   **Formalization**: In `Papers/arxiv_2511_14690/PositivityAndClassification.lean`, `cubicPolyP3_pos_of_one_le` proves $P_3(y) > 0$ for all $y \ge 1$ whenever $a, b, D > 0$, `cubicPolyP3_no_roots_ge_one` proves $P_3(y) \ne 0$ for all $y \ge 1$ (so $P_3$ has no real roots in $[3/2, y_2)$), and `exists_positive_travelingWave_solution` establishes existence of positive traveling-wave solutions across the full interval $[3/2, y_2)$ without requiring an upper bound on $b$.

3. **Minor Notational Notes**:
   - In Equation `(1.4)` (`Modified_Eguchi_Mchedlov.tex:49`), the gradient coefficient in $\bar{\mu}_v$ is typeset as $\xi$ rather than $\bar{\xi}$ as in `(1.1)` and `(1.6)`; `chemPotentialV` uses $\bar{\xi}$ consistently.
   - In Equation `(2.4)` (`Modified_Eguchi_Mchedlov.tex:75`), the dimensionless viscosity $\eta = \bar{\eta}/T = \bar{\eta} r K / g$ appearing in `(2.1)` is implicit from the time scale $T = g/(rK)$ defined in `(2.3)`; it is defined explicitly as `dimEta` in `Papers/arxiv_2511_14690/System.lean`.

## Source & Attribution

- **Title**: *On the Modified Eguchi-Oki-Matsumura System*
- **Author(s)**: P. O. Mchedlov-Petrosyan, L. N. Davydov
- **Copyright**: Copyright © 2025 P. O. Mchedlov-Petrosyan, L. N. Davydov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.14690 (`arXiv:2511.14690v1`); arXiv cond-mat.stat-mech (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

The paper studies a modified Eguchi-Oki-Matsumura (EOM) phase-field model on the one-dimensional
infinite domain $\mathbb{R}$, coupling a convective-viscous Cahn-Hilliard equation for the
conserved concentration $\bar{u}(x', t')$ with an Allen-Cahn equation for the non-conserved order
parameter $\bar{v}(x', t')$. Every section, equation, table, and appendix of the compiled
manuscript (`Modified_Eguchi_Mchedlov.tex`) is formalized in Lean 4
under standard Lean axioms:

- **Section 1 & Section 2 (`(1.1)`–`(1.7)`, `(2.1)`–`(2.6)`)**: Free-energy density $f(\bar{u},
  \bar{v})$ and variational derivatives (`hasDerivAt_freeEnergyDensity`), reduction of the modified
  EOM PDE system to the classic EOM system at $\bar{\alpha} = \bar{\eta} = 0$
  (`isDimModifiedEOMSolution_zero_convection_viscosity_iff`), exact equivalence between the
  dimensional and non-dimensional PDE systems (`dimPDE_iff_dimensionlessPDE`), and reduction to
  the traveling-wave ODE system in $z = x - \sigma t$ (`travelingWave_pde_iff_ode`).
- **Section 2 (`(2.7)`–`(2.29)`)**: Linear functional ansatz $u = \gamma v + \beta$, front
  velocity $\sigma = -2\alpha\beta/(\gamma^2 + 1)$, asymptotic roots $v_{1,2}$ and Vieta relations
  (`waveRoot_vieta`), first-order Riccati equation $dv/dz = \kappa(v - v_1)(v - v_2)$ and
  second-derivative identity (`riccatiWaveODE_second_deriv`), reduction under the five algebraic
  constraints `(2.24)`–`(2.28)` (`riccatiWaveODE_solves_integratedODE`,
  `riccatiWaveODE_solves_travelingWaveODE`), derivative extremum and monotonicity/asymptotics of
  the explicit $\tanh$ profile (`tanhWaveProfile_deriv_extremum`, `tanhWaveProfile_asymptotics`),
  and exact PDE verification in both dimensionless (`tanhWave_solves_dimensionlessPDE`) and
  dimensional (`tanhWave_solves_dimPDE`) coordinates.
- **Section 3 & Appendix 1 (`(3.1)`–`(3.20)`, `(3.27)`, `(A1.1)`–`(A1.8)`)**: Equivalence between
  the five constraints `(2.24)`–`(2.28)` and the explicit relations in $y = D / \varepsilon =
  \gamma^2 + 1$ (`satisfiesAlgebraicConstraints_iff`), viscosity non-negativity $\eta(y) \ge 0 \iff
  y \ge 3/2$ (`gamma_kappa_and_viscosity_props`), squared velocity $\sigma^2(y) > 0$
  (`waveSpeed_sq_eq_and_pos`), and Appendix 1 quadratic discriminant interval analysis
  $[3/2, 4) \cap (y_1, y_2) = [3/2, y_2)$ with existence condition $a + D/2 < b$
  (`appendix1_interval_bounds`).
- **Section 3, Section 4, Appendix 2 & Appendix 3 (`(3.21)`–`(3.26)`, Table 1, `(4.1)`–`(4.4)`,
  Table 2, `(A2.1)`–`(A2.11)`, `(A3.1)`–`(A3.2)`)**: Unconditional positivity of the cubic
  polynomial $P_3(y)$ for all $y \ge 1$ via the exact decomposition
  $P_3(y) = y^2(y - 1) + \frac{a}{D}y^2 + \frac{b}{D}(y - 2)^2 > 0$
  (`cubicPolyP3_pos_of_one_le`, `cubicPolyP3_no_roots_ge_one`; see `## Formalization Notes`), exact uniform
  concentration positivity criterion (`concentration_positivity_iff` and counterexample
  `gamma_neg_one_sided_positivity_counterexample`), Table 1 sign classification
  (`table1_sign_classification`), Table 2 kink/anti-kink classification
  (`table2_kink_classification`), dimensional coupling and ordering threshold
  (`dimensional_coupling_y_eq`, `dimensional_ordering_threshold_iff`), Appendix 3 viscosity maximum
  at $\bar{y}_2 = \frac{3}{2} + \frac{\sqrt{3}}{2}$ and threshold `(4.4)`
  (`appendix3_viscosity_maximum`), strict monotonicity of $\sigma^2$ in $D$
  (`sigmaSqOfY_strictMono_in_D`), end-to-end existence on $[3/2, y_2)$
  (`exists_positive_travelingWave_solution`), and a concrete non-vacuity witness
  (`concrete_nonvacuous_regime_witness`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2511_14690.lean` | Umbrella module importing all formalization components. |
| `Papers/arxiv_2511_14690/System.lean` | Free-energy density `(1.2)`, chemical potentials `(1.3)`–`(1.4)`, dimensional and non-dimensional PDE systems `(1.6)`–`(1.7)` and `(2.1)`–`(2.2)`, rescaling equivalence, and traveling-wave ODE `(2.5)`–`(2.6)`. |
| `Papers/arxiv_2511_14690/TravelingWave.lean` | Linear ansatz `(2.7)`, front speed `(2.13)`, roots `(2.14)`, Riccati ODE `(2.16)`, constraints `(2.24)`–`(2.28)`, and exact `\tanh` traveling-wave solutions `(2.29)`. |
| `Papers/arxiv_2511_14690/ParametricDependence.lean` | Parameterization by $y = D/\varepsilon$ `(3.1)`–`(3.14)`, velocity formula `(3.27)`, and Appendix 1 quadratic interval bounds `(3.15)`–`(3.20)` / `(A1.1)`–`(A1.8)`. |
| `Papers/arxiv_2511_14690/PositivityAndClassification.lean` | Appendix 2 cubic analysis `(A2.1)`–`(A2.11)`, uniform positivity `concentration_positivity_iff`, Tables 1 & 2, Appendix 3 viscosity maximum `(4.4)` / `(A3.1)`–`(A3.2)`, and end-to-end existence. |
| `## Formalization Notes` | Mathematical notes and counterexample for the $\gamma < 0$ concentration positivity condition and unconditional $P_3(y) > 0$ analysis in Section 3 and Appendix 2. |

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2511_14690
```
