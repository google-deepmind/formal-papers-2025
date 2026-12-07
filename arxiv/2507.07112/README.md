# Formalization of `arXiv:2507.07112`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Antonio J. Pan-Collantes, *A $\mathcal C^\infty$-structures approach to finding traveling wave solutions of the gKdV equation* (`arXiv:2507.07112`).

## Formalization Notes

The notes below record two minor formula discrepancies identified in `main_arxiv.tex` (`arXiv:2507.07112`, submitted 2025-09-19) during formalization, together with their compiling counterexamples and adjusted formulations in `Papers/arxiv_2507_07112/ParticularCases.lean` and `Papers/arxiv_2507_07112/NonlinearCases.lean`.

### 1. Inverse Hyperbolic vs. Circular Tangent in Section 4.1 (`main_arxiv.tex`, line 464)

- **Compiled source statement**: For the classical KdV equation $a(u) = 6u$ with $C_2 = C_3 = 0$, $c > 0$, and $\frac{c - 2y}{c} > 0$, line 464 states the implicit first-integral relation
  $$I_1 = z + \frac{2}{\sqrt{c}} \arctan\!\left(\sqrt{\frac{c - 2y}{c}}\right) = C_1.$$
- **Note**: Differentiating $H_3^{\mathrm{src}}(y) = -\frac{2}{\sqrt{c}} \arctan\!\left(\sqrt{\frac{c - 2y}{c}}\right)$ with respect to $y$ on $0 < y < c / 2$ yields
  $$\frac{d}{dy} H_3^{\mathrm{src}}(y) = \frac{1}{(c - y)\sqrt{c - 2y}},$$
  which differs from the required integrand $\frac{1}{\sqrt{-2y^3 + cy^2}} = \frac{1}{y\sqrt{c - 2y}}$ whenever $y \neq c / 2$. Replacing $\arctan$ by $\mathrm{arctanh}$ gives
  $$I_1 = z + \frac{2}{\sqrt{c}} \mathrm{arctanh}\!\left(\sqrt{\frac{c - 2y}{c}}\right) = C_1,$$
  whose inversion $y(z) = \frac{c}{2}\left(1 - \tanh^2\!\left(\frac{\sqrt{c}}{2}(C_1 - z)\right)\right) = \frac{c}{2}\mathrm{sech}^2\!\left(\frac{\sqrt{c}}{2}(C_1 - z)\right)$ reproduces the explicit traveling-wave formula printed on lines 474 and 484.
- **Formalization (`Papers/arxiv_2507_07112/ParticularCases.lean`)**:
  - Counterexample at $c = 4$, $y = 1$: `Papers.arxiv_2507_07112.kdv_arctan_firstIntegral_counterexample`.
  - Adjusted formulation: `Papers.arxiv_2507_07112.kdv_arctanh_firstIntegral_deriv` and `Papers.arxiv_2507_07112.kdv_arctanh_implicit_solution`.

### 2. Sign Under the Square Root for $c < 0$ in Section 4.3 (`main_arxiv.tex`, line 537)

- **Compiled source statement**: For the power-law gKdV equation $a(u) = \frac{u^n}{n}$ ($n \in \mathbb{N}$, $n \ge 1$) with $C_2 = C_3 = 0$ and $c < 0$, line 537 writes
  $$u(x, t) = \left(\frac{c n (n + 1)(n + 2)}{2 \cos^2\!\left(\frac{n}{2} \sqrt{c} (C_1 - x + c t)\right)}\right)^{\frac{1}{n}}.$$
- **Note**: Because $c < 0$, $\sqrt{c}$ is not a positive real frequency (over $\mathbb{R}$, $\sqrt{c} = 0$ collapses the expression to a constant, while over $\mathbb{C}$, $\sqrt{c} = i\sqrt{-c}$ converts $\cos$ into $\cosh$, matching the $c > 0$ branch on line 532 rather than the oscillatory $c < 0$ branch). Replacing $\sqrt{c}$ with $\sqrt{-c}$ (matching the $c < 0$ KdV branch on lines 479 and 488) yields the non-constant oscillatory traveling-wave solution
  $$u(x, t) = \left(\frac{c n (n + 1)(n + 2)}{2 \cos^2\!\left(\frac{n}{2} \sqrt{-c} (C_1 - x + c t)\right)}\right)^{\frac{1}{n}}$$
  on the regular locus where $\cos\!\left(\frac{n}{2}\sqrt{-c}(C_1 - x + ct)\right) \neq 0$ (for odd $n \ge 1$ over $\mathbb{R}$).
- **Formalization (`Papers/arxiv_2507_07112/NonlinearCases.lean`)**:
  - Counterexample at $n = 1$, $c = -1$, $C_1 = 0$: `Papers.arxiv_2507_07112.powerGKdV_neg_sqrt_c_counterexample`.
  - Adjusted formulation: `Papers.arxiv_2507_07112.powerGKdV_neg_ode_solution` and `Papers.arxiv_2507_07112.powerGKdV_neg_pde_solution`.

## Source & Attribution

- **Title**: *A $\mathcal C^\infty$-structures approach to finding traveling wave solutions of the gKdV equation*
- **Author(s)**: Antonio J. Pan-Collantes
- **Copyright**: Copyright © 2025 Antonio J. Pan-Collantes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.07112 (`arXiv:2507.07112v2`); arXiv `math.AP` (2025-09-19)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, geometric constructions, stepwise Pfaffian integration theorems, traveling-wave PDE–ODE reductions, and explicit traveling-wave solution families in Sections 2–4 of `arXiv:2507.07112` are formalized and proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Two minor formula discrepancies in Section 4 (an $\arctan$ written in place of $\mathrm{arctanh}$ in Section 4.1, and $\sqrt{c}$ written in place of $\sqrt{-c}$ for $c < 0$ in Section 4.3) are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Source Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2507_07112/CInfStructure.lean` | Section 2 (Def. 1, Step 1) | Jet space $J^{m-1}(\mathbb{R}, \mathbb{R})$, smooth constant-rank involutive distributions, exterior calculus and volume form $\boldsymbol{\Omega}$, prolongation–integral-curve equivalence, `IsCInfStructureOn`, Pfaffian $1$-forms $\omega_1, \ldots, \omega_m$, and kernel filtration |
| `Papers/arxiv_2507_07112/PfaffianLocal.lean` | Section 2 (Steps 2–7) | Local Euclidean differential-geometry helpers: Frobenius first integrals, level-set parametrizations, pullback distribution frames, 1D local inverse theorem, $1$-form wedge/pullback criteria, and ODE solution congruence |
| `Papers/arxiv_2507_07112/PfaffianIntegration.lean` | Section 2 (Steps 2–7) | Equivalence of $dI_m \wedge \omega_m = 0$ with the linear homogeneous first-order PDE system, local Frobenius existence of $I_m$ and arbitrary reduction stages $I_k, \iota_k$, inductive `PfaffianReductionChain` construction, pullback annihilation, and general parametric (via local reparametrization) and implicit ODE solution theorems |
| `Papers/arxiv_2507_07112/TravelingWave.lean` | Section 3 | Equivalence between traveling-wave solutions $u(x, t) = y(x - ct)$ of $u_t + u_{xxx} + a(u)u_x = 0$ and the third-order ODE $-c y_1 + y_3 + a(y) y_1 = 0$, Lie symmetry $\partial_z$, determining PDEs for $X_2 = \partial_{y_1} + \eta \partial_{y_2}$, verification of the $\mathcal{C}^\infty$-structure for $\eta = y_1 / y$, explicit $1$-forms $\omega_1, \omega_2, \omega_3$, stepwise integrals $I_3, I_2, I_1$, and implicit/inverse traveling-wave solutions |
| `Papers/arxiv_2507_07112/ParticularCases.lean` | Section 4 (4.1) | First-integral differential-equation verification bridge, explicit $\mathrm{sech}^2$ ($c > 0$) and $\mathrm{sec}^2$ ($c < 0$) traveling-wave families for classical KdV ($a(u) = 6u$), and the counterexample and adjusted formulation for the Subsection 4.1 first-integral formula |
| `Papers/arxiv_2507_07112/NonlinearCases.lean` | Section 4 (4.2–4.5) | Explicit traveling-wave families for power-law gKdV ($a(u) = u^n / n$, including the counterexample and adjusted formulation for $c < 0$), Schamel--KdV ($a(u) = \alpha \sqrt{u} + \beta u$), Gardner ($a(u) = 2\alpha u - \beta u^2$), and modified KdV ($a(u) = u^2$) |
