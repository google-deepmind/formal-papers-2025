# A Single-Equation Approach to Classifying Neuronal Operational Modes (`arXiv:2510.01386v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Global coincidence-detector sign condition (Section 2.4, `knowles_etal.tex`, line 192)**:
   - *Source statement*: Assuming a stable negative leak (`\beta_1 = -1`), if `\beta_m < 0` (where `m = \min \{ j \ge 2 : \beta_j \ne 0 \}`), then `f'(y) < 0` and the system acts as a coincidence detector pulled back toward rest.
   - *Formalized scope and repair*: Locally near rest, `\beta_1 < 0` and `\beta_m < 0` unconditionally imply `R(y) < \beta_1 y < 0` and `R'(y) < \beta_1 < 0` on a right neighborhood `(0, \delta)` (`detector_local_attracting_near_rest` in `OperationalModes.lean` and `nonlinear_deviation_sign_near_rest` in `Perturbation.lean`). Globally on `(0, 1]` or `(0, \infty)`, however, positive higher-order coefficients `\beta_j > 0` (`j > m`) can dominate: `counterexample_detector_pos_higher_order` (`Perturbation.lean`) proves that `R(y) = 4 y^3 - y^2 - y` (`R(0) = 0`, `\beta_1 = -1`, `m = 2`, `\beta_2 = -1 < 0`) satisfies `R(1) = 2 > 0`, `R'(1) = 9 > 0`, and admits an interior repelling equilibrium in `(0, 1)`. Accordingly, the global detector theorem `detector_mode_of_nonpos_nonlinear` (`OperationalModes.lean`) adds the sufficient hypothesis `\forall j \ge 2, \beta_j \le 0`, under which `R(y) < 0` and `R'(y) < 0` hold on all of `(0, \infty)`.

2. **Super-threshold crossing and tail nonnegativity for integrator equilibria (Section 2.4, `knowles_etal.tex`, line 192)**:
   - *Source statement*: Assuming a stable negative leak (`\beta_1 = -1`), if `\beta_m > 0`, then `f'(y) > 0` and there exists an interior repellor near rest enabling integration to threshold (`y \in (0, 1]`).
   - *Formalized scope and repair*: Near `y = 0`, `R'(0) = \beta_1 < 0`, so `\beta_m > 0` unconditionally ensures positive nonlinear deviation `R(y) > \beta_1 y` and `R'(y) > \beta_1` on `(0, \delta)` (`nonlinear_deviation_sign_near_rest`), but alone does not guarantee that `R(y)` crosses zero or achieves `R'(y) > 0` on `(0, 1]`: `errata_counterexample_small_positive_beta2` (`Perturbation.lean`) proves that for `R(y) = \frac{1}{4} y^2 - y` (`R(0) = 0`, `\beta_1 = -1`, `m = 2`, `\beta_2 = \frac{1}{4} > 0`), both `R(y) < 0` and `R'(y) < 0` hold everywhere on `(0, 1]`. Moreover, even when `R(1) > 0`, negative higher-order terms can produce attracting equilibria inside `(0, 1)`: `counterexample_integrator_neg_higher_order` (`Perturbation.lean`) shows that `R(y) = \frac{32}{3} y^4 - 16 y^3 + \frac{22}{3} y^2 - y` (`R(0) = 0`, `\beta_1 = -1`, `m = 2`, `\beta_2 = \frac{22}{3} > 0`, `R(1) = 1 > 0`) has a strictly attracting interior equilibrium at `y_* = \frac{1}{2} \in (0, 1)` (`R'(\frac{1}{2}) = -\frac{1}{3} < 0`). Accordingly, `integrator_interior_equilibrium_and_pos_slope` adds the super-threshold crossing condition `R(1) > 0` to obtain a minimal positive equilibrium `y_* \in (0, 1)` with `R'(y_*) \ge 0` (repelling when transverse) and a positive-slope point `y_c \in (0, 1)`, while `integrator_repelling_equilibrium_of_nonneg_tail` (and `integrator_repelling_equilibrium_exists_of_nonneg_tail`) add `\forall j \ge 2, \beta_j \ge 0` so that every interior equilibrium in `(0, 1)` is strictly repelling.

3. **Display-equation index and typographic normalizations (Appendix A.1 & A.3, `knowles_etal.tex`, lines 359, 365, 424)**:
   - In Appendix A.1 (`knowles_etal.tex`, line 359), the display formula for `c_2` writes `\sum_{k=1}^n \frac{k(k-1)}{2} a_k E_{\mathrm{rest}}^{k-2}`; since the `k = 1` summand vanishes identically (`1 \cdot 0 / 2 = 0`), `restCenterPoly_coeff_two_eq_sum` (`Nondimensionalization.lean`) indexes over `k \in [2, n]` cleanly avoiding negative exponents when `k = 1`. Similarly, `Q(X) = c_i X^i` (`knowles_etal.tex`, line 365) denotes `\sum_{i=1}^n c_i X^i` (`restCenterPoly_eval_eq_sum_from_one`).
   - In Appendix A.3 (`knowles_etal.tex`, line 424), `n_\infty(V) \_\infty(V)` stands for the steady-state gating product `n_\infty(V) l_\infty(V)` (`polyIonicCurrent` in `Defs.lean`).

## Source & Attribution

- **Title**: *A Single-Equation Approach to Classifying Neuronal Operational Modes*
- **Author(s)**: Lindsey Knowles, Cesar Ceballos, Rodrigo Pena
- **Copyright**: Copyright © 2025 Lindsey Knowles, Cesar Ceballos, Rodrigo Pena (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.01386 (`arXiv:2510.01386v2`); arXiv q-bio.NC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical definitions, reductions, and dynamical-systems claims in the compiled preprint `knowles_etal.tex` (`arXiv:2510.01386v2`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using canonical Mathlib and TauCeti polynomial and differential-calculus carriers.

Empirical MATLAB simulation sweeps and numerical trajectory plots comparing fitted seventh-order polynomials to Hodgkin–Huxley conductance traces (Section 3.1, Figures 1, 3, and 4) are outside the scope of deductive proof; the underlying mathematical model equations, degree bounds, coordinate shifts, nondimensionalization, and phase-line stability theorems are fully formalized.

## Module Map

- [`Papers/arxiv_2510_01386/Defs.lean`](Papers/arxiv_2510_01386/Defs.lean): Sigmoidal gating curve `hhSteadyState`, polynomial ionic current `polyIonicCurrent`, rest-centered Taylor polynomial `restCenterPoly`, nondimensionalized coefficients `nondimCoeff`, drift polynomial `nondimPoly`, rescaled input `nondimInput`, and lowest nonlinear order `lowestNonlinearIndex` / `lowestNonlinearCoeff`.
- [`Papers/arxiv_2510_01386/Nondimensionalization.lean`](Papers/arxiv_2510_01386/Nondimensionalization.lean): Hodgkin–Huxley resting equilibrium, fast-gating polynomial reduction and `2n + 3` degree bounds (Section 3.1), binomial Taylor formulas, and forward/reverse chain-rule ODE nondimensionalization equivalence.
- [`Papers/arxiv_2510_01386/OperationalModes.lean`](Papers/arxiv_2510_01386/OperationalModes.lean): Linear stability definitions and phase-line attraction/repulsion, coincidence detector mode (Figure 2(a)), and integrator interior-equilibrium and repelling-threshold theorems (Figure 2(b)).
- [`Papers/arxiv_2510_01386/Perturbation.lean`](Papers/arxiv_2510_01386/Perturbation.lean): `|\beta_m|` curvature monotonicity, lowest nonlinear deviation sign near rest, hyperbolic equilibrium persistence under linear-leak perturbations, positive-leak calcium/potassium dichotomy (Section 3.2, Figure 5), concrete channel witnesses, and the Section 2.4 counterexamples documented in `## Formalization Notes`.
