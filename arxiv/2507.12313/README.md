# Velocity Distribution and Diffusion of an Athermal Inertial Run-and-Tumble Particle in a Shear-Thickening Medium

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Subhanker Howlader, Sayantan Mondal, and Prasenjit Das, *Velocity Distribution and Diffusion of an Athermal Inertial Run-and-Tumble Particle in a Shear-Thickening Medium*, `arXiv:2507.12313v1` (DOI `10.1103/sy7f-7mn4`, *Phys. Rev. E* **112**, 025403 (2025)).

## Formalization Notes

Source: Subhanker Howlader, Sayantan Mondal, and Prasenjit Das, *Velocity Distribution and Diffusion of an Athermal Inertial Run-and-Tumble Particle in a Shear-Thickening Medium*, `arXiv:2507.12313v1` (`main.tex`).

None.

## Source & Attribution

- **Title**: *Velocity Distribution and Diffusion of an Athermal Inertial Run-and-Tumble Particle in a Shear-Thickening Medium*
- **Author(s)**: Subhanker Howlader, Sayantan Mondal, Prasenjit Das
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2507.12313 (`arXiv:2507.12313v1`); DOI: https://doi.org/10.1103/sy7f-7mn4; Phys. Rev. E 112, 025403 (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions and theorems are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2507_12313`. The formalization covers every analytical model equation, PDE/ODE reduction, closed-form steady-state velocity distribution, moment property, activity-induced transition regime, quadrature diffusion formula, Kubo/backward-Poisson derivation, small-strength Newtonian limit, discrete-time flip probability, and cubic-drag robustness result in `main.tex` (`arXiv:2507.12313v1`). Numerical Monte Carlo trajectory averages plotted in Sections 3 and 4 (`Figures 1–6`) are outside the scope of symbolic theorem proving, while the underlying Euler discretization steps (`apeqn31`–`apeqn32`), exact dichotomous flip probability (`apeqn33`), and analytical steady-state moment integrals (`apeqn34`) are formalized.

## Module Map

- `Papers/arxiv_2507_12313.lean`: Root export module importing all submodules below.
- `Papers/arxiv_2507_12313/Model.lean`: Dimensional and nondimensional Langevin equations (`apeqn1`–`apeqn2b`), deterministic velocity attractors and positive invariance of `[-arctan sigma, arctan sigma]` (`apeqn3`–`apeqn4`), two-state Fokker–Planck PDE reduction (`apeqn5`–`apeqn16`), and core analytical definitions (`apeqn17`–`apeqn41`).
- `Papers/arxiv_2507_12313/SteadyState.lean`: Exact integrating-factor quadrature (`apeqn17`–`apeqn18`), differentiability, steady-state Fokker–Planck ODE verification and uniqueness, parity, integrability and unit normalization on `(-arctan sigma, arctan sigma)`, vanishing stationary mean velocity (`apeqn25`–`apeqn26`), and strict bounds on the steady-state mean-squared velocity (`apeqn34`).
- `Papers/arxiv_2507_12313/Transitions.lean`: Extrema equation (`apeqn23`–`apeqn24`), critical-point classification, near-boundary power-law asymptotics for `W_s(v)` (`apeqn19`) and `W_s'(v)` (`apeqn22`), complete classification of the four activity-induced transition regimes `(a)`–`(d)` in Subsection `2b`, and threshold values at `sigma = 2`.
- `Papers/arxiv_2507_12313/DiffusionQuadrature.lean`: Closed-form evaluation, parity, and derivative of the auxiliary potential `V(x)` (`apeqn28`), boundary tail bounds, integrability, and strict positivity of Lindner's quadrature formula for `D_eff` (`apeqn27`).
- `Papers/arxiv_2507_12313/Diffusion.lean`: Derivation of Lindner's quadrature formula from the stationary Kubo relation and two-state backward Poisson equations (`apeqn25`–`apeqn27`), small-strength Newtonian asymptotics `D_eff / (sigma² / (2 * lam)) → 1`, and discrete dichotomous flip transition probability bounds and small-step asymptotics (`apeqn33`).
- `Papers/arxiv_2507_12313/Robustness.lean`: Cubic shear-thickening drag `f(v) = v³` (`apeqn41`, Section `sec4`), deterministic velocity confinement to `[-sigma^(1/3), sigma^(1/3)]`, steady-state density `W_s^{(3)}(v)` and unit normalization, universal near-boundary power-law transitions, and strict separation of the transition curves `3 * sigma^(2/3)` and `1 + sigma²`.
