# FNPF-SEM: A Parallel Spectral Element Model in Firedrake for Fully Nonlinear Water Wave Simulations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, spectral element variational formulations,
explicit Runge–Kutta time integration, modal filtering, relaxation zones, convergence rates,
parallel scaling laws, and validation observables from Visbech, Melander, and Engsig-Karup
(`arXiv:2506.09435`).

## Formalization Notes

Source paper: Jens Visbech, Anders Melander, and Allan Peter Engsig-Karup,
*"FNPF-SEM: A parallel spectral element model in Firedrake for fully nonlinear water wave
simulations"*, `arXiv:2506.09435` (submitted 2025-06-11).

### 1. Sign of the Horizontal Kinetic Energy Term in the Weak Dynamic Free-Surface Form

- **Compiled location**: `Texts/Numerical_discretization.tex`, Section 3.1.1 (*Weak variational
  formulations*), Equation (5) (line 49).
- **Description**: In Section 2.1 (`Texts/Mathematical_model.tex`, Equation (3), line 29), the
  strong Zakharov dynamic free-surface equation is stated as
  $$\partial_t \phi_\eta = -g\eta - \frac{1}{2}\widetilde{\nabla}\phi_\eta \cdot
    \widetilde{\nabla}\phi_\eta + \frac{1}{2}w_\eta^2(1 + \widetilde{\nabla}\eta \cdot
    \widetilde{\nabla}\eta).$$
  When moving all right-hand-side terms to the left-hand side to form the weak residual
  $F_d[\partial_t \phi_\eta; \nu_{\Gamma^\eta}] = 0$ in Equation (5), the paper writes
  $$F_d[\partial_t \phi_\eta; \nu_{\Gamma^\eta}] =
    \langle \partial_t \phi_\eta, \nu_{\Gamma^\eta} \rangle_{\Gamma^\eta} +
    \left\langle g\eta - \frac{1}{2}\widetilde{\nabla}\phi_\eta \cdot
    \widetilde{\nabla}\phi_\eta - \frac{1}{2}w_\eta^2(1 + \widetilde{\nabla}\eta \cdot
    \widetilde{\nabla}\eta), \nu_{\Gamma^\eta} \right\rangle_{\Gamma^\eta},$$
  retaining a minus sign in front of $\frac{1}{2}\widetilde{\nabla}\phi_\eta \cdot
  \widetilde{\nabla}\phi_\eta$ rather than flipping it to $+\frac{1}{2}\widetilde{\nabla}\phi_\eta
  \cdot \widetilde{\nabla}\phi_\eta$ (as was done correctly for $+g\eta$ and
  $-\frac{1}{2}w_\eta^2(1 + \widetilde{\nabla}\eta \cdot \widetilde{\nabla}\eta)$).
- **Lean formalization and counterexample**: Both the corrected weak form `dynamicWeakForm`
  (with $+\frac{1}{2}\widetilde{\nabla}\phi_\eta \cdot \widetilde{\nabla}\phi_\eta$) and the
  verbatim printed form `dynamicWeakFormPrinted` (with $-\frac{1}{2}\widetilde{\nabla}\phi_\eta
  \cdot \widetilde{\nabla}\phi_\eta$) are defined in `Papers/arxiv_2506_09435/Variational.lean`.
  - `IsZakharovFreeSurfaceOn.dynamicWeakForm_eq_zero` proves that every strong Zakharov solution
    satisfies `dynamicWeakForm = 0` against every test function.
  - `dynamicWeakFormPrinted_uniformStream_eq_neg_one` and
    `dynamicWeakFormPrinted_uniformStream_ne_zero` prove on the concrete steady uniform horizontal
    stream $\phi(x, y, z, t) = x - \frac{1}{2}t$, $\eta(x, y, t) = 0$, $w_\eta = 0$,
    $\phi_\eta(x, y, t) = x$, $\partial_t \phi_\eta = -\frac{1}{2}$ over $\Gamma^\eta = (0, 1)^2$
    with flat depth $h = 1$ that all strong Laplace and Zakharov equations hold and all fields belong
    to the $C^0$ spectral element space $\mathcal{V}_{\Gamma^\eta}$ for every $p \ge 1$, yet
    evaluating `dynamicWeakFormPrinted` against the constant test function $\nu_{\Gamma^\eta} \equiv
    1 \in \mathcal{V}_{\Gamma^\eta}$ yields $-1 \neq 0$.

## Source & Attribution

- **Title**: *FNPF-SEM: A parallel spectral element model in Firedrake for fully nonlinear water wave simulations*
- **Author(s)**: Jens Visbech, Anders Melander, Allan Peter Engsig-Karup
- **Copyright**: Copyright © 2025 Jens Visbech, Anders Melander, Allan Peter Engsig-Karup (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.09435 (`arXiv:2506.09435v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

All declarations live inside `namespace Papers.arxiv_2506_09435` and are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

| Module | Paper Section | Mathematical Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2506_09435.lean` | All | Root export module re-exporting all four formalization modules. |
| `Papers/arxiv_2506_09435/PotentialFlow.lean` | Section 2 | 3D fluid domain $\Omega(t)$ and boundary decomposition $\Gamma = \Gamma^\eta \cup \Gamma^{\mathrm{b}} \cup \Gamma^{\mathrm{w}} \cup \Gamma^{\mathrm{p}}$; potential-flow operators; strong Laplace BVP and uniqueness; Zakharov kinematic and dynamic free-surface equations and Eulerian equivalence; LPF linearization and exact 3D Airy progressive wave dispersion. |
| `Papers/arxiv_2506_09435/Variational.lean` | Section 3.1 | $C^0$ piecewise-polynomial Lagrange spaces $\mathcal{V}_{\mathcal{D}}$ on non-overlapping tessellations; planar and spatial node counts $(p+1)(p+2)/2$ and $(p+1)(p+2)(p+3)/6$; weak Laplace and homogeneous Dirichlet Galerkin lifting; weak Zakharov forms with a counterexample to the sign typo in Equation (5); extruded prismatic meshes and MPI surface extraction. |
| `Papers/arxiv_2506_09435/TimeFilter.lean` | Sections 3.2–3.4 | Explicit 4-stage, 4th-order Runge–Kutta (ERK4) Butcher tableau, linear stability polynomial, exact degree-4 polynomial integration, and CFL condition; reference triangle $\mathcal{R}$ and modal-nodal Vandermonde filtering; relaxation zone blending with 5-period ramp; 7-step semi-discrete computational workflow. |
| `Papers/arxiv_2506_09435/Verification.lean` | Section 4 & Appendix | Surface vertical velocity $\infty$-norm error; algebraic $h$-convergence vs. spectral $p$-convergence dominance; strong and weak parallel scaling efficiencies with Amdahl's law; periodic extruded mesh degree-of-freedom identities; harmonic Fourier projection; run-up $\eta_m/(2H)$ and variation $\eta_v/H$ observables; submerged bar, vertical cylinder, and V-shaped breakwater geometries. |

## Scope & Notes

- **Axiom profile**: Every theorem in `Papers.arxiv_2506_09435` is proved unconditionally under
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Scope**: Formalizes all mathematical models, PDE and weak variational formulations, discrete
  spaces, numerical schemes, convergence and parallel scaling laws, and validation observables of
  `arXiv:2506.09435`. Empirical runtime timings, hardware benchmark measurements, and numerical
  plots obtained from external Firedrake/PETSc/MPI simulations are outside the mathematical scope
  of the formalization.
- **Discrepancy log**: See `## Formalization Notes` for the sign discrepancy in the
  printed weak dynamic free-surface residual (Equation (5)) and its formal counterexample.
