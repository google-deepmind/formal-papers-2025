# Improving the Stability and Efficiency of High-Order Operator-Splitting Methods

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical theory in Siqi Wei, Victoria Guenter, and Raymond J. Spiteri, *"Improving the stability and efficiency of high-order operator-splitting methods"* (`arXiv:2501.02310`, submitted January 4, 2025), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Backward-Step Amplification Ordering on the Open Right Half-Plane vs. the Positive Real Ray

- **Source location**: `beat_ruth_thesis.tex`, Section 4.4 (*"Use of explicit Runge--Kutta methods for backward-in-time integration"*), lines 1271–1273 (`arXiv:2501.02310`, submitted January 4, 2025).
- **Note**: The text states that for $z$ values with positive real parts ($\mathrm{Re}(z) > 0$), the linear stability polynomials of Forward Euler ($R_{\mathrm{FE}}(z) = 1 + z$), Heun's method ($R_{\mathrm{Heun}}(z) = 1 + z + \frac{1}{2}z^2$), and Kutta's third-order method ($R_{\mathrm{RK3}}(z) = 1 + z + \frac{1}{2}z^2 + \frac{1}{6}z^3$) satisfy
  $$|R_{\mathrm{FE}}(z)| < |R_{\mathrm{Heun}}(z)| < |R_{\mathrm{RK3}}(z)|.$$
  In the paper's setting of real negative eigenvalues $\lambda < 0$ integrated backward in time with splitting step $\alpha \Delta t < 0$, the scaled argument $x = \alpha \lambda \Delta t > 0$ lies on the positive real ray $(0, \infty)$, where $1 < |R_{\mathrm{FE}}(x)| < |R_{\mathrm{Heun}}(x)| < |R_{\mathrm{RK3}}(x)|$ holds unconditionally. Over the full open right half-plane $\{z \in \mathbb{C} : \mathrm{Re}(z) > 0\}$, however, both inequalities fail when $\mathrm{Im}(z) \ne 0$: for instance at $z_0 = \frac{1}{10} + i$ ($\mathrm{Re}(z_0) = \frac{1}{10} > 0$),
  $$|R_{\mathrm{FE}}(z_0)|^2 = \frac{221}{100} = 2.21 > \frac{63041}{40000} = 1.576025 = |R_{\mathrm{Heun}}(z_0)|^2 > \frac{42792461}{36000000} \approx 1.1887 = |R_{\mathrm{RK3}}(z_0)|^2.$$
- **Lean formalization**:
  - Counterexamples on canonical `ButcherTableau` carriers: `Papers.arxiv_2501_02310.not_norm_stabilityFunction_fe_lt_heun_rightHalfPlane` and `Papers.arxiv_2501_02310.not_norm_stabilityFunction_heun_lt_rk3_rightHalfPlane` in `Papers/arxiv_2501_02310/FSRKStability.lean`.
  - Sharp amended theorem for $x \in (0, \infty)$: `Papers.arxiv_2501_02310.norm_stabilityFunction_fe_lt_heun_lt_rk3_of_pos` in `Papers/arxiv_2501_02310/FSRKStability.lean`.

## Source & Attribution

- **Title**: *Improving the stability and efficiency of high-order operator-splitting methods*
- **Author(s)**: Siqi Wei, Victoria Guenter, Raymond J. Spiteri
- **Copyright**: Copyright © 2025 Siqi Wei, Victoria Guenter, Raymond J. Spiteri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.02310 (`arXiv:2501.02310v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers all theoretical definitions, order conditions, structural obstructions, stability-function identities, and analytical bounds in `arXiv:2501.02310`, built on canonical `TwoSplitMethod` and `ButcherTableau` types in `PaperLib.NumericalAnalysis.TimeIntegration`:

- **Two-split fractional-step schemes, order conditions, and adjoint invariance** (`PaperLib.NumericalAnalysis.TimeIntegration.FractionalStep`): general $s$-stage two-split compositions, Lie–Trotter and Strang methods, adjoint inversion on reversible propagators, Lipschitz flows, strongly continuous groups, and matrix exponentials, Baker–Campbell–Hausdorff order conditions through order $p = 4$, degree-$4$ Lyndon defect functionals $\lambda_{4,1}, \lambda_{4,2}, \lambda_{4,3}$, local error measure $\mathrm{LEM}_3$, and invariance of order and $\mathrm{LEM}_3$ under $\mathcal{M} \mapsto \mathcal{M}^\ast$.
- **Runge–Kutta sub-integrators, FSRK stability functions, and tabulated splitting methods** (`Papers/arxiv_2501_02310/Defs.lean`): three-substep Strang evaluation, Forward Euler, Kutta's explicit third-order method (`RK3`), Nørsett's $A$-stable third-order `SDIRK(2,3)` ($\gamma = (3 + \sqrt{3})/6$), bivariate and single-variable diffusion–reaction ($R_{DR}$) and reaction–diffusion ($R_{RD}$) stability functions, practical stability regions, the tabulated splitting schemes (`Ruth`, `AKS3`, $\mathrm{OS}_2(4,3)7_{\mathrm{minLEM}}$, $\mathrm{OS}_2(4,3)7_{DR\hat{x}}$), and the cardiac monodomain additive decomposition and `MRMS` error metric.
- **Stage and sub-integration lower bounds, backward-step necessity, and method families** (`Papers/arxiv_2501_02310/OrderObstructions.lean`): leading $\mathcal{E}_3$ commutator defect characterization, impossibility of $2$-stage real third-order two-split methods ($s \ge 3$), general lower bound of at least $3$ nonzero weights per operator slot ($f(\mathcal{M}) \ge 6$), Goldman–Kaper cubic sum-of-squares identities and necessity of negative step weights in both operators, uniqueness and $\mathrm{LEM}_3 = \sqrt{10465}/288$ of Ruth's method, algebraic verification of the two one-parameter three-stage third-order families, and verified $\mathrm{LEM}_3$ bounds for the tabulated methods.
- **FSRK operator-ordering duality, pole elimination, and backward-step amplification bounds** (`Papers/arxiv_2501_02310/FSRKStability.lean`): Theorem 2.1 ($R_{DR}^{\mathcal{M}} = R_{RD}^{\mathcal{M}^\ast}$ under stage-reversed sub-integrator correspondence) and its palindromic/Lie–Trotter corollaries, pole-free polynomial stability of explicit Runge–Kutta sub-integrators versus left-half-plane poles of `SDIRK(2,3)` on backward sub-steps, and the repaired positive-real backward-step amplification ordering $1 < |R_{\mathrm{FE}}(x)| < |R_{\mathrm{Heun}}(x)| < |R_{\mathrm{RK3}}(x)|$ ($x > 0$) alongside its open right half-plane counterexample.

Numerical global-search optimization runs (`MATLAB` `GlobalSearch`) and 3D finite-difference PDE benchmarks on the ten Tusscher–Panfilov cardiac monodomain model (Sections 3.1–3.2 and 4.1–4.4) are empirical simulations and are outside the scope of deductive proof, though the exact tabulated coefficients and their algebraic/stability properties are verified.

## Section-to-Module Mapping

| Paper Section | Lean Module(s) |
|:--- |:--- |
| Section 1: Two-split schemes, Lie–Trotter, Strang, FSRK stability | `PaperLib.NumericalAnalysis.TimeIntegration.FractionalStep`, `Papers/arxiv_2501_02310/Defs.lean`, `Papers/arxiv_2501_02310/FSRKStability.lean` |
| Section 2.1–2.2: Order conditions ($p \le 4$), Ruth's method, Lyndon defects, $\mathrm{LEM}(3)$ | `PaperLib.NumericalAnalysis.TimeIntegration.FractionalStep`, `Papers/arxiv_2501_02310/Defs.lean`, `Papers/arxiv_2501_02310/OrderObstructions.lean` |
| Section 2.3: Stage lower bound ($s \ge 3$), $f(\mathcal{M}) \ge 6$, Goldman–Kaper backward steps, $3$-stage families, `AKS3` | `Papers/arxiv_2501_02310/OrderObstructions.lean` |
| Section 2.4: Single-variable $R_{DR}/R_{RD}$, Theorem 2.1, practical stability regions, SDIRK poles | `Papers/arxiv_2501_02310/Defs.lean`, `Papers/arxiv_2501_02310/FSRKStability.lean` |
| Section 3: $\mathrm{OS}_2(4,3)7_{\mathrm{minLEM}}$, `SDIRK(2,3)` and `RK3` stability functions | `Papers/arxiv_2501_02310/Defs.lean`, `Papers/arxiv_2501_02310/OrderObstructions.lean` |
| Section 4: Monodomain split, `MRMS`, $\mathrm{OS}_2(4,3)7_{DR\hat{x}}$, explicit backward-step pole removal and amplification ordering | `Papers/arxiv_2501_02310/Defs.lean`, `Papers/arxiv_2501_02310/OrderObstructions.lean`, `Papers/arxiv_2501_02310/FSRKStability.lean` |
