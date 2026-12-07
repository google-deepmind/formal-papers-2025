# Simple Numerical Scheme for Solving the Impregnation Equations in a Porous Pellet

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) of N. V. Peskov and T. M. Lysak, *"Simple numerical scheme for solving the impregnation equations in a porous pellet"* (`arXiv:2501.18939`, compiled from `sim_sol_imp_02.tex`).

## Formalization Notes

### 1. Omitted Moving-Front Boundary Condition for Adsorbed Concentration in Continuous Mass Balance

- **Source location**: `sim_sol_imp_02.tex` (`arXiv:2501.18939`), Section 2 (*Impregnation equations*, lines 66–80) and Section 4 (*Numerical example*, lines 124–129).
- **Note**:
  In Section 2, the continuous impregnation system consists of the solute transport PDE, the adsorption-desorption kinetics ODE, and the imbibition flux relation $Q(\tau) = (1 - \rho_f(\tau))^2 \frac{\mathrm{d}\rho_f}{\mathrm{d}\tau}$ on $0 < \rho < \rho_f(\tau)$, together with the Danckwerts boundary condition at $\rho = 0$, the homogeneous Neumann boundary condition $\frac{\partial u}{\partial \rho} = 0$ at $\rho = \rho_f(\tau)$, and $\rho_f(0) = 0$. Section 2 states that there is no place to prescribe initial conditions and prescribes no boundary condition on the adsorbed species concentration $\theta(\rho, \tau)$ at the advancing liquid front $\rho = \rho_f(\tau)$.

  In Section 4 (lines 124–129), it is stated that for the correct continuous solution one must have $M_1(\tau) = M_2(\tau)$ for each $\tau$, where
  $$M_1(\tau) = u^0 \int_0^\tau Q(\xi)\,\mathrm{d}\xi, \qquad M_2(\tau) = \int_0^{\rho_f(\tau)} \bigl[u(\xi, \tau) + \eta\theta(\xi, \tau)\bigr](1 - \xi)^2\,\mathrm{d}\xi.$$
  Differentiating $M_2(\tau)$ with respect to $\tau$ via the moving-boundary Leibniz rule and substituting the solute transport PDE, imbibition flux relation, and both boundary conditions for $u$ yields
  $$\frac{\mathrm{d}M_2}{\mathrm{d}\tau}(\tau) = u^0 Q(\tau) + \eta Q(\tau)\,\theta(\rho_f(\tau), \tau),$$
  and therefore
  $$M_2(\tau) = M_1(\tau) + \eta \int_0^\tau Q(\xi)\,\theta(\rho_f(\xi), \xi)\,\mathrm{d}\xi.$$
  When $\eta \neq 0$ and $\theta(\rho_f(\tau), \tau) \neq 0$, the boundary flux of adsorbed concentration swept by the advancing liquid front produces a strictly nonzero discrepancy between $M_2(\tau)$ and $M_1(\tau)$. (In the discrete scheme of Section 3, line 91, the authors implicitly supply zero pre-existing adsorption at the newly wetted front cell via $\theta_1^1 = 0$, which restores discrete mass conservation.)

- **Counterexample in Lean**:
  In `Papers/arxiv_2501_18939/MassConservation.lean`, `massBalance_counterexample_ex1` (and `massBalance_counterexample_reachTime`) instantiates the first numerical benchmark parameter set `exampleOneParams` ($\sigma = 5$, $\tau_e = 1/30$, $\eta = 6$, $d = 0.1$, $K^+ = 10$, $K^- = 0.1$, $u^0 = 1$) with the constant capillary front $\rho_f(\tau) = \mathrm{capillaryFrontPos}\,5\,\tau$, imbibition rate $Q(\tau) = \mathrm{capillaryImbibitionRate}\,5\,\tau$, and smooth steady concentration fields
  $$u(\rho, \tau) \equiv 1, \qquad \theta(\rho, \tau) \equiv \frac{K^+}{K^+ + K^-} = \frac{100}{101}.$$
  The companion lemmas `counterexample_wetBoxBounded`, `counterexample_soluteTransportEq`, `counterexample_adsorptionKineticsEq`, `counterexample_danckwertsBC`, and `counterexample_frontNeumannBC` verify that $(u, \theta)$ satisfies every equation and unit-interval bound of Section 2 on $(0, 1/30)$, while `massBalance_counterexample_ex1` proves that for every $\tau \in (0, 1/30]$,
  $$M_2(\tau) = \frac{701}{101} M_1(\tau) \neq M_1(\tau),$$
  with $M_1(1/30) = 1/3$ and $M_2(1/30) = 701/303$ at the reach time $\tau_e = 1/30$.

- **Amended Statement in Lean**:
  In `Papers/arxiv_2501_18939/MassConservation.lean`:
  1. `pelletSoluteMass_eq_enteredSoluteMass_add_frontIntegral` establishes the unconditional exact balance identity $M_2(\tau) = M_1(\tau) + \eta \int_0^\tau Q(\xi)\,\theta(\rho_f(\xi), \xi)\,\mathrm{d}\xi$ for all $\tau \in [0, \tau_e]$.
  2. `pelletSoluteMass_eq_enteredSoluteMass` proves $M_2(\tau) = M_1(\tau)$ for all $\tau \in [0, \tau_e]$ under the explicit moving-front zero-adsorption boundary condition `∀ τ ∈ Set.Ioo 0 τe, IsFrontZeroAdsorption ρf θ τ` ($\theta(\rho_f(\tau), \tau) = 0$).

## Source & Attribution

- **Title**: *Simple numerical scheme for solving the impregnation equations in a porous pellet*
- **Author(s)**: N. V. Peskov, T. M. Lysak
- **Copyright**: Copyright © 2025 N. V. Peskov, T. M. Lysak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.18939 (`arXiv:2501.18939v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all mathematical equations, coordinated space-time grid constructions, implicit Euler and nonuniform finite-difference discretization properties, closed-form constant-capillary-pressure hydrodynamics, and moving-boundary solute mass conservation laws in `sim_sol_imp_02.tex`. As in the source preprint, PDE existence/uniqueness and global scheme convergence are not claimed, and illustrative MATLAB plots (`fig_10.png`, `fig_100.png`, `fig_100_c.png`, absent from the TeX source archive) are not part of the formalization.
- **Note**: Section 4 states that $M_1(\tau) = M_2(\tau)$ for any solution of the Section 2 system, whereas Section 2 omits a moving-front boundary condition on the adsorbed concentration $\theta(\rho_f(\tau), \tau)$. Both the exact unconditional balance law with the moving-front boundary integral, the amended equality under $\theta(\rho_f(\tau), \tau) = 0$, and an explicit smooth counterexample when $\theta(\rho_f(\tau), \tau) \neq 0$ are proved in `MassConservation.lean` and documented in `## Formalization Notes`.

## Module Map

| Source Section (`sim_sol_imp_02.tex`) | Lean Module | Main Formalized Content |
|:--- |:--- |:--- |
| Umbrella export | [`Papers/arxiv_2501_18939.lean`](Papers/arxiv_2501_18939/) | Top-level module re-exporting all paper modules |
| Section 2 & Section 4 ($M_1, M_2$) | [`Defs.lean`](Papers/arxiv_2501_18939/Defs.lean) | `ImpregnationParams`, `IsPhysicalParams`, `exampleOneParams`, `exampleTwoParams`, PDE/ODE/BC predicates, `enteredSoluteMass`, `pelletSoluteMass`, spherical coordinate identities, and steady-state bounds |
| Section 3 (lines 85–86) & Section 5 (line 142) | [`CoordinatedGrid.lean`](Papers/arxiv_2501_18939/CoordinatedGrid.lean) | Equal-arc-length temporal nodes `timeGridNode`, midpoint radial grid `radialMidNode`, equidistribution & step bounds, parametric curve reparametrization `paramCurveTimeNode`, and concrete witnesses |
| Section 3 (lines 87–92) | [`NumericalScheme.lean`](Papers/arxiv_2501_18939/NumericalScheme.lean) | Implicit Euler adsorption update `thetaImplicitUpdate`, `[0, 1]`-invariance, Lipschitz contraction, first-plane initialization, nonuniform radial operator consistency, discrete shell conservation, and Picard contraction |
| Section 4 (lines 95, 110–123) | [`CapillaryHydrodynamics.lean`](Papers/arxiv_2501_18939/CapillaryHydrodynamics.lean) | Constant-capillary-pressure front trajectory `capillaryFrontPos`, imbibition rate `capillaryImbibitionRate`, inverse derivative flux law verification, closed-form $M_1(\tau)$, and benchmark evaluations ($\sigma = 5, \tau_e = 1/30$) |
| Section 4 (lines 124–129) | [`MassConservation.lean`](Papers/arxiv_2501_18939/MassConservation.lean) | Moving-boundary Leibniz differentiation `pelletSoluteMass_hasDerivWithinAt`, exact defect law, repaired conservation theorem `pelletSoluteMass_eq_enteredSoluteMass`, counterexample `massBalance_counterexample_ex1`, and non-vacuity witness |
