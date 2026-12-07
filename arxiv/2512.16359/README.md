# Active Flux Methods with Truly Multi-Dimensional Evolution Operators and WENO Reconstruction

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *New Fully Discrete Active Flux Methods with Truly Multi-Dimensional Evolution Operators and WENO Reconstruction*
- **Author(s)**: Amelie Porfetye, Zhuyan Tang, Shaoshuai Chu, Christiane Helzel, Mária Lukáčová-Medvid’ová
- **Copyright**: Copyright © 2026 Amelie Porfetye, Zhuyan Tang, Shaoshuai Chu, Christiane Helzel, Mária Lukáčová-Medvid’ová (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.16359 (`arXiv:2512.16359v1`); DOI: https://doi.org/10.1007/s10915-026-03446-x; Journal of Scientific Computing (Rank #115)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the analytical and numerical-analysis theorems of Porfetye, Tang, Chu, Helzel, and Lukáčová-Medvid'ová (`arXiv:2512.16359v1`) for third-order Active Flux schemes solving the two-dimensional linear acoustic equations. Every theorem is proved in Lean 4 inside `namespace Papers.arxiv_2512_16359` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing canonical circle-quadrature, Simpson quadrature, and CWENO building blocks from `PaperLib`.

- **Formalized mathematical content**:
  - **2D Acoustic System & Exact Benchmarks (Section 2)**: classical solutions of the 2D linear acoustic system, superposition, exact velocity time-integration, vorticity invariance ($\partial_t (\partial_x v - \partial_y u) = 0$) for $C^2$ solutions, verification of the exact analytical benchmarks (Examples 2.1–2.4, including smooth $C^\infty$ joint-hypothesis witness `example2_contDiff_and_sol` and all three Example 2.3 vortex sectors), conservative periodic finite-volume update, and exactness of 9-point space-time Simpson flux quadrature on bicubic polynomials.
  - **Truly Multi-Dimensional Evolution Operators & Quadrature Accuracy (Sections 2–4 & Appendices A–B)**: exact spherical-means $\mathrm{EG2}$ operator, quadrature-modified $\mathrm{EG}^{\mathrm{quad}}$, two-circle stabilized operators $\mathrm{EG2}_\delta$ and $\mathrm{EG2}_{\delta,\nu}$ (Options 1 and 2), fully discrete 8-point periodic trapezoidal operators $\widehat{\mathrm{EG2}}$, $\widehat{\mathrm{EG2}}_\delta$, and $\widehat{\mathrm{EG2}}_{\delta,\nu}$, fourth-order circle-difference error bounds $O(R^4)$ and $O(R^3)$ quadrature error bounds (Lemma 4.1, Remark 4.2, Lemma A.1), and failure of stationary-state preservation on quartic shear flows.
  - **Exactness on Quadratic Plane Waves & Piecewise-Quadratic Riemann Data (Section 3)**: exact solution of the 1D $x$-directional piecewise-quadratic Riemann problem, exact evaluation of $\mathrm{EG}^{\mathrm{quad}}$ on quadratic Riemann data, and exactness of $\mathrm{EG}^{\mathrm{quad}}$ on smooth quadratic plane waves propagating in the $x$- and $y$-directions.
  - **Third-Order Local Truncation Consistency (Sections 2–4 & Appendix B)**: $O(|\Delta t|^3)$ local truncation error bounds on $C^3$ classical solutions for $\mathrm{EG2}$, $\mathrm{EG}^{\mathrm{quad}}$, $\mathrm{EG2}_\delta$, both options of $\mathrm{EG2}_{\delta,\nu}$, and all three fully discrete 8-point trapezoidal operators $\widehat{\mathrm{EG2}}$, $\widehat{\mathrm{EG2}}_\delta$, and $\widehat{\mathrm{EG2}}_{\delta,\nu}$.
  - **2D Cartesian CWENO3 Reconstruction & Spectral Stability Criterion (Sections 4.1 & 5)**: zero-mean property of the five higher-order modal basis polynomials on $[-1, 1]^2$, non-negativity of smoothness indicators, positivity and partition-of-unity property of the nonlinear weights, cell-average conservation, constant-state and affine-state preservation, exact reproduction of arbitrary bivariate quadratic polynomials by the central modal polynomial, third-order local accuracy $O(h^3)$ of the nonlinear CWENO3 reconstruction on $C^3$ functions, and the spectral instability criterion $|\mu| > 1 \implies \sup_n |\mu|^n = \infty$.
- **Numerical simulation outputs**:
  - Floating-point convergence tables, empirical CFL search tables, and simulation plots in Sections 2, 4, 5, and Appendix B are computational experiments rather than mathematical theorems.

## Formalization Notes

None.

## Module Structure

| Module | Source Correspondence | Summary of Formalized Results |
| :--- | :--- | :--- |
| [`Papers/arxiv_2512_16359.lean`](Papers/arxiv_2512_16359/) | Top-level entry point | Exports all six submodules of `Papers.arxiv_2512_16359`. |
| [`AcousticPDE.lean`](Papers/arxiv_2512_16359/AcousticPDE.lean) | Section 2 (`\label{eq:acoustic}`, Examples 2.1–2.4) | `IsClassicalAcousticSolOn`, `IsClassicalAcousticSol`, `acousticVorticity_const_of_contDiff`, exact benchmark solutions `example1`–`example4` (inner, middle, outer vortex sectors, `example2_contDiff_and_sol`), `sum_fvStep_periodic`, `simpsonFlux2D_exact_bicubic`. |
| [`EvolutionOperators.lean`](Papers/arxiv_2512_16359/EvolutionOperators.lean) | Sections 2–4 & Appendix A (`\label{eq:eg2}`, `\label{eq:phiP}`–`\label{eq:vP}`) | `eg2Step`, `egQuadStep`, `eg2DeltaStep`, `eg2DeltaNuStep`, `eg2DeltaNuOpt2Step`, `eg2HatStep`, `eg2DeltaHatStep`, `eg2DeltaNuHatStep`, `twoCirclePointApprox_error_C3`, `twoCirclePointApprox_error_C4`, `trapezoidalQuad4_error_C3`, `trapezoidalQuad8_error_C3`, `approximate_operators_not_stationary_preserving`, `eg2DeltaNu_operators_not_stationary_preserving`. |
| [`QuadraticPlaneWaves.lean`](Papers/arxiv_2512_16359/QuadraticPlaneWaves.lean) | Section 3 (`\label{sec:EGquadra}`, Riemann & quadratic plane waves) | `quadRiemannDataX`, `quadRiemannExactX`, `egQuadStep_quadRiemannDataX_at_zero`, `egQuadStep_smoothQuadWaveX`, `egQuadStep_smoothQuadWaveY`. |
| [`ThirdOrderAccuracy.lean`](Papers/arxiv_2512_16359/ThirdOrderAccuracy.lean) | Sections 2–4 (`O(|\Delta t|^3)` consistency of semi-discrete operators) | `exists_eg2Step_sub_exact_le`, `exists_egQuadStep_sub_exact_le`, `exists_eg2DeltaStep_sub_exact_le`, `exists_eg2DeltaNuStep_sub_exact_le`, `exists_eg2DeltaNuOpt2Step_sub_exact_le`. |
| [`HatOperatorAccuracy.lean`](Papers/arxiv_2512_16359/HatOperatorAccuracy.lean) | Section 4 & Appendix B (`O(|\Delta t|^3)` consistency of 8-point trapezoidal operators) | `exists_eg2HatStep_sub_exact_le`, `exists_eg2DeltaHatStep_sub_exact_le`, `exists_eg2DeltaNuHatStep_sub_exact_le`. |
| [`CWENOReconstruction.lean`](Papers/arxiv_2512_16359/CWENOReconstruction.lean) | Sections 4.1 & 5 | `cwenoBasis`, `refCellAvg_cwenoBasis_pos`, `sum_cwenoWeight_eq_one`, `refCellAvg_cwenoReconPoly`, `cwenoReconPoly_const`, `cwenoCentralPoly_exact_of_quadratic`, `cwenoReconPoly_exact_of_affine`, `exists_cwenoReconPoly_sub_exact_le`, `spectral_instability_of_eigenvalue_gt_one`. |
