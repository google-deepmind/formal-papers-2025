# Pitchfork Bifurcations and Symmetry Breaking in the Elliptic Restricted Three-Body Problem

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Haozhe Shu and Mingpei Lin, *Analysis of pitchfork bifurcations and symmetry breaking in the elliptic restricted three-body problem* (`arXiv:2503.17838`, `main.tex`). All formalized definitions and theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Two algebraic/differential equation discrepancies were identified in the compiled LaTeX source (`main.tex`, `arXiv:2503.17838`) during formalization. Both are formalized with compiling counterexamples and exact repairs in `Papers/arxiv_2503_17838/Errata.lean`.

### 1. Omitted `+ z` in Centered `z`-Equation (`main.tex:118`) and `-c_2 z` in Expanded Equations (`main.tex:130, 203, 268`)

- **Compiled source**: Under the coordinate transformation `Z = \gamma_i z` (`main.tex:101–102`) applied to the pulsating-synodic governing equation `Z'' + Z = \partial \Omega / \partial Z` (`main.tex:70`), `main.tex:118` prints
  $$z'' = \frac{1}{\gamma_i^2} \frac{\partial \Omega}{\partial z},$$
  omitting `+ z` on the left-hand side. Carrying this omission into the multipole expansion leads `main.tex:130`, `main.tex:203` (`(7.1)`), and `main.tex:268` (`(7.2)`) to write `-c_2 z (-e)^i \cos^i f` in the first right-hand side series, whereas `main.tex:165` writes the correct linearized term `(1 - c_2) z (-e)^i \cos^i f`.
- **Note**: For any mass ratio `\mu \in (0, 1)`, collinear libration point `L_i`, and eccentricity `|e| < 1`, any trajectory `(X, Y, Z)` solving `\label{ERTBP1}` with non-zero out-of-plane coordinate (`\exists f, Z(f) \neq 0`, including all halo, quasi-halo, vertical Lyapunov, and axial trajectories) satisfies `z'' + z = (1/\gamma_i^2) \partial \Omega / \partial z`, which differs from the printed `z'' = (1/\gamma_i^2) \partial \Omega / \partial z` by `z(f) \neq 0`. Likewise, for `e \neq 0` and `z \neq 0`, the series `\sum_{i \ge 1} (1 - c_2) z (-e)^i \cos^i f` and `\sum_{i \ge 1} (-c_2 z)(-e)^i \cos^i f` differ by `z (-e \cos f)/(1 + e \cos f) \neq 0`.
- **Formalization**: `IsLocalERTBPSolution` (`Model.lean`) and `IsExpandedERTBPSolution` (`LegendreExpansion.lean`) use the exact transformed equation `z'' + z = (1/\gamma_i^2) \partial \Omega / \partial z` and series coefficient `(1 - c_2) z (-e)^i \cos^i f`. In `Errata.lean`, `z_eq_zero_of_isPrintedLocalERTBPSolution`, `not_isPrintedLocalERTBPSolution_of_exists_z_ne_zero`, `printed_expanded_z_rhs_discrepancy`, and `printed_expanded_z_rhs_ne_at_zero` formalize the counterexamples.

### 2. Right-Hand Side Sign of `\Gamma_{ijk-1m}` in Appendix Case 3 (`main.tex:745–778`)

- **Compiled source**: In Appendix Case 1 (`main.tex:668, 674`) and Case 2 (`main.tex:719`), the known `(n - 1)`-th order quadratic frequency convolutions `\Omega_{i-1jkm}` (of `\omega^2`) and `\Lambda_{ij-1km}` (of `\nu^2`) appear with a `+` sign on the right-hand side (`+\Omega_{i-1jkm}`, `+\Lambda_{ij-1km}`). In Appendix Case 3 (`main.tex:745–778`), `\Gamma_{ijk-1m}` is defined as the analogous known `(n - 1)`-th order term of `\lambda^2`, and is likewise written with a `+` sign on the right-hand side (`+\Gamma_{ijk-1m}`, `+\sqrt{-1}\kappa_2 \Gamma_{ijk-1m}`, and `+\eta \kappa_3 \Gamma_{ijk-1m}`).
- **Note**: Because `\theta_3 = \sqrt{-1}\lambda f + \varphi_3`, the second derivative `x''` contains `-\lambda^2 \partial^2 x / \partial \theta_3^2 = +\lambda^2 x_{0010} \cos \theta_3` (`main.tex:617`) with a `+` sign on the left-hand side (opposite to `-\omega^2` in Case 1 and `-\nu^2` in Case 2). Expanding `\lambda^2 = \lambda_0^2 + 2\lambda_0 \lambda_{ijk-1m} + \Gamma_{ijk-1m}` and transferring the known term `+\Gamma_{ijk-1m}` from the left-hand side to the right-hand side therefore produces `-\Gamma_{ijk-1m}` (and `-\sqrt{-1}\kappa_2 \Gamma_{ijk-1m}`, `-\eta \kappa_3 \Gamma_{ijk-1m}`). At order `n = 3` with `\lambda_{0010} = 1`, `\Gamma_{0020} = \lambda_{0010}^2 = 1 \neq -1`.
- **Formalization**: `case3SolY`, `case3SolLambda`, `case3SolZ`, `case3Sol_spec`, and `case3Sol_unique` (`Homological.lean`) use the corrected `-\Gamma_{ijk-1m}` right-hand side. In `Errata.lean`, `case3HyperbolicTermCoeff_eq` and `case3_gamma_sign_counterexample` formalize the polynomial expansion and explicit counterexample.

## Source & Attribution

- **Title**: *Analysis of pitchfork bifurcations and symmetry breaking in the elliptic restricted three-body problem*
- **Author(s)**: Haozhe Shu, Mingpei Lin
- **Copyright**: Copyright © 2025 Haozhe Shu, Mingpei Lin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.17838 (`arXiv:2503.17838v2`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This development formalizes the mathematical framework, equations of motion, symmetry group actions, recurrent Legendre multipole expansion, coupling-modified linearized systems, order-by-order Lindstedt–Poincaré homological solver, and third-order pitchfork bifurcation and critical-surface analyses across Sections 2–4 and the Appendix of `arXiv:2503.17838`:

- **Section 2 (`Model.lean`, `LegendreExpansion.lean`)**: Spatial ERTBP equations in pulsating-synodic coordinates, Klein four-group reflections `S_1, S_2, S_3`, existence and uniqueness of the collinear libration distances `\gamma_1, \gamma_2, \gamma_3` as positive roots of Euler's quintics, equivalence with the libration-centered governing system, positivity `1 < c_2(\mu)` for all `\mu \in (0, 1)`, recurrent homogeneous Legendre polynomials `T_n, R_n`, convergent Keplerian and multipole series, and equivalence with the recurrent series form inside the local convergence ball.
- **Section 3 & Appendix (`LinearModes.lean`, `Homological.lean`)**: Non-autonomous and autonomous linearized systems, linear frequencies `\omega_0, \nu_0, \lambda_0` and eigenvector ratios `\kappa_1, \kappa_2`, complex-trigonometric hyperbolic parametrization `\alpha_3 \in \mathbb{R} \cup i\mathbb{R}`, all three coupling-modified linear systems (`x \to z`, `y \to z`, `z \to y`), constraint recovery `\eta \Delta = 0`, exact symmetry breaking for `\eta \neq 0` and branch exchange under `\eta \mapsto -\eta` (Table 1), formal multi-index trigonometric expansions, and the Appendix homological solver across non-singular harmonics (`\label{eq1}`–`\label{eq2}`, including unconditional non-resonance at order 2) and the three resonant cases `(1,0,0,0)`, `(0,1,0,0)`, and `(0,0,1,0)`.
- **Section 4 (`BifurcationS1.lean`, `BifurcationS2.lean`)**: Third-order pitchfork bifurcation equations for `S_1` (`x \to z`) and `S_2` (`z \to y`, and `y \to z`) symmetry breaking, critical one-sheet/two-sheet hyperboloids and ellipsoids, root-count classifications across Cases 1.1–1.3 and non-transit regimes, center-manifold reductions (`\alpha_3 = 0`), hyperbolic-orbit restrictions (`\alpha_1 = \alpha_2 = 0`), transit orbit branch separation, and formal pitchfork bifurcation points via `PaperLib.Analysis.Bifurcation.Basic`.
- **Source Discrepancies (`Errata.lean`, `## Formalization Notes`)**: Compiling counterexamples and exact repairs for the two algebraic/differential equation discrepancies in `arXiv:2503.17838`.

Numerical trajectory integrations and graphical plots for the Sun–Earth parameters in Figures 1–9 are illustrative numerical visualizations in the source paper rather than formal theorems, and are not numerically simulated here; all algebraic, geometric, and bifurcation statements parameterized by the series coefficients are formalized symbolically.

## Module Map

- `Papers/arxiv_2503_17838.lean` — Root umbrella importing all formalization modules under `namespace Papers.arxiv_2503_17838`.
- `Papers/arxiv_2503_17838/Model.lean` — Pulsating-synodic ERTBP ODEs, symmetries `S_1, S_2, S_3`, collinear libration points `L_1, L_2, L_3`, libration-centered system, and `1 < c_2(\mu)`.
- `Papers/arxiv_2503_17838/LegendreExpansion.lean` — Recurrent Legendre polynomials `T_n, R_n`, convergent multipole series, and equivalence between `\label{ERTBP2}` and `\label{ERTBP3}`.
- `Papers/arxiv_2503_17838/LinearModes.lean` — Linear frequencies, complex hyperbolic parametrization, coupling modifications (`x \to z`, `y \to z`, `z \to y`), and symmetry-breaking theorems.
- `Papers/arxiv_2503_17838/Homological.lean` — Multi-index trigonometric series and order-by-order Lindstedt–Poincaré homological linear solver (non-singular and Cases 1–3).
- `Papers/arxiv_2503_17838/BifurcationS1.lean` — Third-order `S_1` (`x \to z`) bifurcation equation, critical surfaces, center/hyperbolic restrictions, and transit branch separation.
- `Papers/arxiv_2503_17838/BifurcationS2.lean` — Third-order `S_2` (`z \to y` and `y \to z`) bifurcation equations, critical surfaces, and axial/quasi-axial pitchfork bifurcations.
- `Papers/arxiv_2503_17838/Errata.lean` — Compiling counterexamples and exact repairs for source discrepancies in `arXiv:2503.17838`.
- `## Formalization Notes` — Summary of source statement discrepancies and formal repairs.
