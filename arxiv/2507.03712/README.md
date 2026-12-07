# Adjoint-Based A Posteriori Error Analysis for Semi-Explicit Index-1 and Hessenberg Index-2 DAEs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *Adjoint-based A Posteriori Error Analysis for Semi-explicit Index-1 and Hessenberg Index-2 Differential-Algebraic Equations* (`arXiv:2507.03712`), verified under standard Lean axioms.

## Source & Attribution

- **Title**: *Adjoint-based A Posteriori Error Analysis for Semi-explicit Index-1 and Hessenberg Index-2 Differential-Algebraic Equations*
- **Author(s)**: Jehanzeb H. Chaudhry, Owen L. Lewis, Md Al Amin Molla
- **Copyright**: Copyright © 2026 Jehanzeb H. Chaudhry, Owen L. Lewis, Md Al Amin Molla (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.03712 (`arXiv:2507.03712v2`); DOI: https://doi.org/10.1007/s10543-026-01155-3; BIT Numerical Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

During formalization of `arXiv:2507.03712` (`paper_BIT.tex`), four source statement discrepancies were identified, paired with repaired definitions/theorems, and verified with explicit counterexamples and universal negations under standard Lean axioms:

1. **Index-2 Adjoint Algebraic Terminal Condition (`\label{eq:phi_z_final}`, `paper_BIT.tex:420`)**:
   For a Hessenberg index-2 DAE ($\bar{g}_z = 0$), differentiating $\bar{f}_z(t)^T \phi^{(y)}(t) + \psi^z(t) = 0$ at $t = T$ via the product rule introduces the time-derivative term $-\frac{\mathrm{d}\bar{f}_z^T}{\mathrm{d}t}(T)\,\phi^{(y)}(T)$ inside the bracket of $\phi^{(z)}(T) = -(\bar{f}_z^T \bar{g}_y^T)^{-1}[-\frac{\mathrm{d}\bar{f}_z^T}{\mathrm{d}t}\phi^{(y)} + \bar{f}_z^T \bar{f}_y^T \phi^{(y)} + \bar{f}_z^T \psi^y - \psi_t^z]\bigr|_{t=T}$. The printed formula omits this derivative term whenever $\bar{f}_z(t)$ depends on $t$ and $\frac{\mathrm{d}\bar{f}_z^T}{\mathrm{d}t}(T)\,\phi^{(y)}(T) \ne 0$. Both `Papers.arxiv_2507_03712.adjointPhiZTerminalIndex2Repaired` (`Papers.arxiv_2507_03712.eq_adjointPhiZTerminalIndex2Repaired_of_isAdjointDAESol`, `Papers.arxiv_2507_03712.adjointPhiZTerminalIndex2Repaired_eq_printed_of_deriv_zero`) and `Papers.arxiv_2507_03712.adjointPhiZTerminalIndex2Printed` are formalized in `Papers/arxiv_2507_03712/AdjointDAE.lean`, together with the concrete counterexample `Papers.arxiv_2507_03712.exists_adjointPhiZTerminalIndex2Printed_discrepancy` and universal negation `Papers.arxiv_2507_03712.not_forall_adjointPhiZTerminalIndex2Printed` on $n = 1, m = 1, T = 1$ ($f(y, z, t) = (1 + t)z$, $g(y, t) = y$, $y \equiv 0$, $z \equiv 0$, $\psi^y \equiv 0$, $\psi^z(t) = -(1 + t)$, $\phi^{(y)} \equiv 1$, $\phi^{(z)} \equiv 0$, where $\phi^{(z)}(1) = 0$ matches the repaired value `0` whereas the printed formula evaluates to `-1/2`).

2. **Leading Inner-Product Term in Lemma `lem:tech_results` Item (1) (`paper_BIT.tex:662`)**:
   Expanding $P^T = I - \bar{g}_y^T (\bar{f}_z^T \bar{g}_y^T)^{-1} \bar{f}_z^T$ against $e^{(y)}$ gives $(P^T \zeta^y, e^{(y)}) = (\zeta^y, e^{(y)}) + ((\bar{f}_z^T \bar{g}_y^T)^{-1} \bar{f}_z^T \zeta^y, g(Y))$. While Appendix A (`paper_BIT.tex:1781`) and Theorem `thm:adj2_qoi_terminal_time_both_diff_alg_vari` (`paper_BIT.tex:745`) derive and apply the full identity, the printed display at line 662 omits $(\zeta^y, e^{(y)})$. Both the repaired identity `Papers.arxiv_2507_03712.hessenberg_tech_result_one` and the counterexample `Papers.arxiv_2507_03712.exists_hessenberg_tech_result_one_printed_discrepancy` plus universal negation `Papers.arxiv_2507_03712.not_forall_hessenberg_tech_result_one_printed` are formalized in `Papers/arxiv_2507_03712/AdjointDAEError.lean` on $n = 2, m = 1, T = 1$ ($f(y, z, t) = (z_1, 0)^T$, $g(y, t) = y_1$, $y \equiv (0, 1)^T$, $Y \equiv (0, 0)^T$, $\zeta^y = (0, 1)^T$, where $(P^T \zeta^y, e^{(y)}) = 1$ whereas the printed RHS equals `0`).

3. **Sign in the Analytic Initial Condition (`\label{eq:analytic_IC}`, `paper_BIT.tex:1497`)**:
   Differentiating the electroneutrality constraint $c - a = 0$ in the ENNPE PDE `\label{eq:hc_model_equation}` (`paper_BIT.tex:1376–1381`) yields $0 = \partial_x(D_c c_x - D_a a_x + (D_c c + D_a a) w)$, so zero-flux boundary conditions force $w(x, 0) = -(D_c \partial_x c - D_a \partial_x a)/(D_c c + D_a a)$ rather than the printed positive sign at line 1497 (which also opposite-signs the discrete initial condition `\label{eq:semi_discrete_IC}` at line 1504 and the exact solution `w(x, t)` at line 1398). The repaired initial condition `Papers.arxiv_2507_03712.ennpeAnalyticICRepaired` (`Papers.arxiv_2507_03712.ennpeAnalyticPotGrad_zero_eq_repaired`) and printed comparison `Papers.arxiv_2507_03712.ennpeAnalyticICPrinted` are proved in `Papers/arxiv_2507_03712/ENNPE.lean`, together with `Papers.arxiv_2507_03712.exists_ennpeAnalyticICPrinted_discrepancy` and `Papers.arxiv_2507_03712.not_forall_ennpeAnalyticICPrinted`.

4. **Printed Anion Flux Coefficient and Index Typo (`\label{eq:hc_index_2_equation}`, `paper_BIT.tex:1426, 1453`)**:
   In `\label{eq:hc_index_2_equation}`, the anion semi-discrete equation is printed as $\dot{A} = D_a M A - D_c B_A$ with $C_{N_s}$ in the last entry of $B_A$, whereas the Nernst–Planck anion equation (`paper_BIT.tex:1379`) and Appendix B (`paper_BIT.tex:1872`) use $-D_a B_A$ and $A_{N_s}$. Both the conservative semi-discretization `Papers.arxiv_2507_03712.ennpeDiscreteF` (`Papers.arxiv_2507_03712.ennpeDiscreteF_sum_anion_eq_zero`, `Papers.arxiv_2507_03712.ennpeDiscrete_sol_cell_zero_electroneutrality`) and the literal printed right-hand side `Papers.arxiv_2507_03712.ennpeDiscreteFPrinted` are formalized in `Papers/arxiv_2507_03712/ENNPE.lean`, together with `Papers.arxiv_2507_03712.exists_ennpeDiscreteFPrinted_anion_conservation_failure` and `Papers.arxiv_2507_03712.not_forall_ennpeDiscreteFPrinted_anion_conservation` showing that the printed formula violates discrete anion mass conservation.

## Mathematical Scope

All declarations reside in `namespace Papers.arxiv_2507_03712` and are proved under standard Lean axioms:

- **Primal DAEs, Calculus, Index Reduction, and BDF-1 Discretization (`Defs.lean`, `OpenCalculus.lean`, `Calculus.lean`)**:
  - Semi-explicit index-1 DAEs ($\dot{y} = f(y, z, t)$, $0 = g(y, z, t)$) and Hessenberg pure index-2 DAEs ($\dot{y} = f(y, z, t)$, $0 = g(y, t)$), consistent initial conditions, hidden constraints $g_y f + g_t = 0$, index-reduced ODE equivalences (both global and on general open regularity domains $U$), `ContDiffOn` smoothness of `index1ZDot` and `index2ZDot`, and Hessenberg-to-index-1 reduction.
  - Uniform-step BDF-1 (implicit Euler) discrete chains, continuous piecewise-linear nodal interpolation, exact satisfaction of algebraic constraints at $t = T$, cumulative interval and terminal Quantities of Interest (QoIs), integral-averaged secant linearization operators, and terminal BDF-1 secant differentiability.
- **Adjoint DAE System, Index Preservation, and Terminal Consistency (`AdjointDAE.lean`)**:
  - Global and piecewise-smooth adjoint DAE solution predicates and `[0, T)`-to-`[0, T]` continuity extension.
  - Preservation of index-1 ($\det(\bar{g}_z^T) \ne 0$) and Hessenberg index-2 ($\bar{g}_z^T = 0$, $\det(\bar{f}_z^T \bar{g}_y^T) \ne 0$) structure under sufficiently small state approximation errors (on both global and open regularity domains).
  - Consistent terminal conditions for $\phi^{(z)}(T)$ in both index-1 and Hessenberg index-2 adjoint systems, including the repaired time-derivative term and counterexample.
- **Adjoint DAE Error Representations (`AdjointDAEError.lean`, `OpenAdjointDAEError.lean`)**:
  - Fundamental piecewise integration-by-parts error identity for interval QoIs and its BDF-1 piecewise-linear specialization.
  - Exact cumulative interval and terminal-time QoI error representations for semi-explicit index-1 DAEs and Hessenberg index-2 DAEs (on both global and open regularity domains), including the oblique projector $P = I - \bar{f}_z(\bar{g}_y \bar{f}_z)^{-1}\bar{g}_y$ and the three technical identities of Section 3.3 / Appendix A.
- **Adjoint ODE Error Representations, Estimator Discretizations, Quadrature, and Effectivity Ratio (`AdjointODEError.lean`, `OpenAdjointODEError.lean`, `ErrorEstimates.lean`, `QuadratureEstimates.lean`)**:
  - Unified cumulative and terminal-time QoI error representations via the adjoint to the index-reduced ODE system (both global and open-domain specializations).
  - Refined-grid backward BDF-1 adjoint DAE and ODE discretizations (`IsAdjointDAEBDF1Chain`, `IsAdjointODEBDF1Chain`), computable error estimator functionals, secant-to-Jacobian affine bridges, and exact unit effectivity ratio identities.
  - Composite 5-point Gauss–Legendre quadrature inner products (`gaussLegendre5TimeInner`), degree `≤ 9` exactness, `O((T / N)^10)` error bounds, and GL5 unit effectivity recovery.
- **Benchmark DAE/PDAE Models and Non-Vacuity (`ENNPE.lean`, `Examples.lean`, `NonVacuity.lean`)**:
  - Electro-Neutral Nernst–Planck Equations (ENNPE) exact analytical solution, no-flux Robin boundary conditions, PDE verification, staggered-grid conservative semi-discretization (Appendix B), discrete mass conservation, cell-0 electroneutrality propagation, index-2 invertibility, open-domain regularity, and four-way integral splitting.
  - Robertson index-1 chemical kinetics system, index-1 and index-2 nonlinear pendulums, and Petzold's non-autonomous nonlinear index-2 system, together with non-degenerate non-vacuity instantiations.
- **Scope Note on Numerical Tables**:
  - Floating-point numerical experiment tables reporting `SciPy` (`solve_ivp`/`fsolve`) reference runs and 5-point Gauss–Legendre quadrature values in Section 6 are empirical numerical demonstrations rather than mathematical theorems; the underlying mathematical definitions, consistency properties, conservation laws, quadrature error bounds, and exact error identities are proved symbolically.

## Module Map

| File | Summary |
| :--- | :--- |
| `Papers/arxiv_2507_03712.lean` | Root umbrella module exporting all thirteen formalization modules |
| `Papers/arxiv_2507_03712/Defs.lean` | Partial Fréchet derivatives, primal index-1/index-2 DAEs, BDF-1 chains, QoIs, secant operators |
| `Papers/arxiv_2507_03712/OpenCalculus.lean` | Open-domain chain rules, index reduction, `ContDiffOn` smoothness of `index1ZDot`/`index2ZDot`, secant continuity |
| `Papers/arxiv_2507_03712/Calculus.lean` | Global chain rules, mixed partial symmetry, global index reduction, BDF-1 interpolation, QoI identities |
| `Papers/arxiv_2507_03712/AdjointDAE.lean` | Adjoint DAE predicates, index preservation under small errors, consistent terminal conditions |
| `Papers/arxiv_2507_03712/AdjointDAEError.lean` | Adjoint DAE error representations for index-1 and Hessenberg index-2 DAEs and oblique projector identities |
| `Papers/arxiv_2507_03712/AdjointODEError.lean` | Index-reduced adjoint ODE error representations for index-1 and Hessenberg index-2 DAEs |
| `Papers/arxiv_2507_03712/OpenAdjointDAEError.lean` | Open-domain adjoint DAE continuity extension and cumulative/terminal QoI error representations |
| `Papers/arxiv_2507_03712/OpenAdjointODEError.lean` | Open-domain index-reduced adjoint ODE continuity extension and cumulative/terminal QoI error representations |
| `Papers/arxiv_2507_03712/ErrorEstimates.lean` | Refined-grid backward BDF-1 adjoint discretizations, computable estimators, and unit effectivity recovery |
| `Papers/arxiv_2507_03712/QuadratureEstimates.lean` | 5-point composite Gauss–Legendre quadrature inner products, error bounds, and GL5 unit effectivity recovery |
| `Papers/arxiv_2507_03712/ENNPE.lean` | ENNPE analytical PDE solution, Robin BCs, conservative staggered-grid discretization, conservation, and index-2 regularity |
| `Papers/arxiv_2507_03712/Examples.lean` | Robertson, index-1/index-2 pendulum, and Petzold index-2 DAE models plus Section 6 QoI weights |
| `Papers/arxiv_2507_03712/NonVacuity.lean` | Concrete non-constant, non-degenerate joint witnesses for index-1 and index-2 adjoint DAE/ODE error identities |
