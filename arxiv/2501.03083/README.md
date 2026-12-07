# Solving the Porous Medium Equation with the eXtreme Mesh Deformation Approach (X-Mesh)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (under standard Lean axioms) of Alexandre Chemin, Jonathan Lambrechts, Nicolas Moës, and Jean-François Remacle, *Solving the Porous Medium Equation with the eXtreme Mesh deformation approach (X-Mesh)* (`arXiv:2501.03083v1`).

## Formalization Notes

1. **Printed symbol $b$ in place of $\beta$ in benchmark initialization (`manuscript.tex`, Section 4.1, line 709)**:
   - **Printed statement**: Equation `\label{eq:valBPsim}` writes
     $$t_0 = (k r^2)^{\frac{1}{\alpha m + 2 b}}$$
     where the exponent denominator prints $2 b$ (an undefined parameter $b$, distinct from the advection slope parameter $b$ introduced later in Appendix A) in place of the spatial spreading exponent $\beta = \frac{1}{m d + 2}$ defined in Section 2.3 (line 159).
   - **Discrepancy and repair**: Under the Barenblatt–Pattle scaling identity $\alpha m + 2 \beta = 1$ (`bpAlpha_mul_add_two_mul_bpBeta_of_pos`), replacing $b$ by $\beta$ yields $\frac{1}{\alpha m + 2 \beta} = 1$, hence $t_0 = k r^2$ (`bpInitTime_eq`) and initial front radius $f(t_0) = r$ for $C = t_0^{\alpha m}$ (`bpFrontRadius_bpInitConstant_bpInitTime`). Whenever $k r^2 \ne 1$ and $b \ne \beta$ with $\alpha m + 2 b \ne 0$, the printed expression yields $f(t_0^{\mathrm{printed}}) \ne r$.
   - **Formalization**: `Papers.arxiv_2501_03083.bpFrontRadius_bpInitTimePrinted_ne` and the concrete two-dimensional witness `Papers.arxiv_2501_03083.bpInitTimePrinted_benchmark2D_counterexample` ($d = 2$, $m = 2$, $\kappa = 1$, $r = 3 / 20$, $b = 0$, giving $t_0^{\mathrm{printed}} = (3 / 800)^{3 / 2} \ne 3 / 800$ and $f(t_0^{\mathrm{printed}}) \ne 3 / 20$) in [`Papers/arxiv_2501_03083/Errata.lean`](Papers/arxiv_2501_03083/Errata.lean).

## Source & Attribution

- **Title**: *Solving the Porous Medium Equation with the eXtreme Mesh deformation approach (X-Mesh)*
- **Author(s)**: Alexandre Chemin, Jonathan Lambrechts, Nicolas Moës, Jean-François Remacle
- **Copyright**: Copyright © 2025 Alexandre Chemin, Jonathan Lambrechts, Nicolas Moës, Jean-François Remacle (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.03083 (`arXiv:2501.03083v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions and theorems are formalized in Lean 4 inside `namespace Papers.arxiv_2501_03083` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms. The formalization covers all analytical definitions, equations, discrete formulations, algorithms, asymptotic derivations, and benchmark identities across Sections 1–4 and Appendix A of `manuscript.tex` (`arXiv:2501.03083v1`). Qualitative simulation plots and runtime visualizations (Figures 2, 3, 7–15) are outside the scope of formal proof, while their underlying analytical solutions, metrics, and topological domain decompositions are formalized.

## Module Map

- [`Papers/arxiv_2501_03083.lean`](Papers/arxiv_2501_03083/): Root umbrella importing all submodules below.
- [`Papers/arxiv_2501_03083/PorousMedium.lean`](Papers/arxiv_2501_03083/PorousMedium.lean): Classical and signed Porous Medium Equation (`eq:PME`, `eq:PMEINIT`, `eq:posPME`, `eq:initSol`, `eq:posPME2`), linear heat reduction at $m = 0$, topological partition into positive phase, sharp interface, and empty region (`fig:defPQ`), mass conservation under homogeneous Neumann boundary conditions (Section 2.1), Darcy pressure and interface velocity waiting-time criterion (`eq:intVelocity`, Section 2.2), and Ebmeyer's finite-element error exponent (`eq:convRate`, Section 2.4).
- [`Papers/arxiv_2501_03083/BarenblattPattle.lean`](Papers/arxiv_2501_03083/BarenblattPattle.lean): Barenblatt–Pattle self-similar family and spherical free boundary (`eq:barenblatt`, `eq:bpIntF`, Section 2.3), free-boundary regularity trichotomy across $0 < m < 1$, $m = 1$, and $m > 1$, benchmark initialization (`eq:valBPsim`), quantitative assessment metrics (`eq:relativeIntLocError`, `eq:relativeMassVar`, `eq:l2norm`, Section 4.1), and 2D benchmark witnesses.
- [`Papers/arxiv_2501_03083/ALEFormulation.lean`](Papers/arxiv_2501_03083/ALEFormulation.lean): Arbitrary Lagrangian–Eulerian (ALE) mapping admissibility (`eq:condX`), material-invariant test function space (`eq:defTestSpace`), Reynolds-transport ALE weak formulation (`eq:varform`), $\theta$-scheme time discretization (`eq:timediscr`), P1 discrete residual (`eq:defr`), X-Mesh discrete nonlinear problem (`eq:pbXM0`, `eq:pbXM`), and outer solving scheme (`alg:xm`, Sections 3 and 3.1).
- [`Papers/arxiv_2501_03083/LagrangeMultipliers.lean`](Papers/arxiv_2501_03083/LagrangeMultipliers.lean): Lagrange-modified Newton–Raphson saddle-point and condensed block systems (`eq:NR`, `eq:NRmod`, `eq:NRmod2`, `alg:NRmod`), active Dirichlet constraint set updates, Hilbert residual gradient stopping norm, constrained discrete variational equation (`eq:defrLag`), and mass balance under active multipliers versus exact mass conservation upon convergence (`eq:massConsLag`, Section 3.2).
- [`Papers/arxiv_2501_03083/InterfaceUpdate.lean`](Papers/arxiv_2501_03083/InterfaceUpdate.lean): Nodal phase and interface candidate selection (`localize_interface`), patch neighbor search (`eq:patchSolVal`, `eq:nodeBelongsInterface`), uniqueness of monotone edge-search subproblems justifying bisection (`eq:pbLocInterfaceSub`), minimal-deformation target selection (`eq:qp`), damped edge translation ($\alpha = 0.6$), inverted-simplex flattening (`fix_inverted_elements`), and interface update sweep (`alg:updateInterface`, Section 3.3).
- [`Papers/arxiv_2501_03083/MeshVelocity.lean`](Papers/arxiv_2501_03083/MeshVelocity.lean): Two-phase and one-phase ALE nodal mesh velocities (`eq:constrW`, `eq:defaultW`, `eq:newW`), Dirac-impulse weak equivalence (`eq:defWbase` vs. `eq:newWdefSimple`), and exact closed-form solutions and $\Delta t \to 0^+$ asymptotics for the 4-node 3-element 1D advection benchmark (`eq:adv1Dex`, `eq:solAdv1Ddiscr`, `eq:resWuncorr2`, Section 3.4 and Appendix A).
- [`Papers/arxiv_2501_03083/WaitingTimeAndTopology.lean`](Papers/arxiv_2501_03083/WaitingTimeAndTopology.lean): Aronson–Caffarelli–Kamin waiting-time initial condition (`eq:waitingTime1`), vanishing initial Darcy interface velocity, analytical waiting time $t_w(m, \gamma) = \frac{1}{2(m + 2)(1 - \gamma)}$ (`eq:wTanalytic`, Section 4.2), and topological transitions of five-disk coalescence and annulus inner-boundary vanishing (`fig:coal`, `fig:vanish`, Section 4.3).
- [`Papers/arxiv_2501_03083/Errata.lean`](Papers/arxiv_2501_03083/Errata.lean): Formal analysis and counterexample for the typographical substitution $b \leftrightarrow \beta$ in `eq:valBPsim` (Section 4.1).
