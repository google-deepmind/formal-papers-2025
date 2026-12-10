# Superposition Property in Disjoint Variables for the Infinity Laplace Equation (`arXiv:2508.17106v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Superposition Property in Disjoint Variables for the Infinity Laplace Equation*
- **Author(s)**: Qing Liu, Juan J. Manfredi, Xiaodan Zhou
- **Copyright**: Copyright © 2025 Qing Liu, Juan J. Manfredi, Xiaodan Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.17106 (`arXiv:2508.17106v2`); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of `arXiv:2508.17106v2` (source file `2509010Revision.tex`, submitted `2025-09-13`, updated `2025-09-16`) proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or unproved assumptions. All project declarations live inside `namespace Papers.arxiv_2508_17106`.

The formalization builds on canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib`:
- Semijets and elliptic Crandall–Ishii theorem on sums: `TauCeti.PDE.upperSemijet`, `TauCeti.PDE.lowerSemijet`, `TauCeti.PDE.closedUpperSemijet`, `TauCeti.PDE.closedLowerSemijet`, `TauCeti.PDE.ellipticSuperjetClosure`, and `TauCeti.PDE.crandallIshii_elliptic_of_isLocalMax_sub`.
- Differential and extremal operators: `TauCeti.PDE.infinityLaplacian`, `TauCeti.traceCLM`, `TauCeti.hessianOperator`, `TauCeti.PDE.pucciMin`, `TauCeti.PDE.pucciMax`, `TauCeti.PDE.pucciAdmissibleSet`.
- Product/scaled metric spaces and geodesic spaces: `Metric.ProdL1`, `Metric.ProdL2`, `Metric.ScaledMetric`, `TauCeti.IsGeodesicSegment`, `TauCeti.IsGeodesicSpace`.

## Module Map

| Module | Contents & Source Correspondence |
| :--- | :--- |
| `Papers/arxiv_2508_17106.lean` | Umbrella module re-exporting all 10 formalization leaves. |
| `Papers/arxiv_2508_17106/Defs.lean` | Degenerate ellipticity `IsEllipticOpOn` / `IsEllipticOp` (Eq. (3)), viscosity subsolutions/supersolutions/solutions (Definition 1), domain-restricted viscosity subsolutions (`IsDomainViscositySubsolutionOn`), `TFAE` semijet characterizations, and matrix-to-operator semijet closure bridges. |
| `Papers/arxiv_2508_17106/Operators.lean` | `inftyLaplaceOp` (Eq. (2)), `laplaceOp` (Remark 2), `combinedLaplaceOp`, `prodDomain`, `disjointSum`, `euclideanSumEquiv`, and `SatisfiesDisjointSuperposition`. |
| `Papers/arxiv_2508_17106/TheoremOnSums.lean` | `theoremOnSums_matrix` and `theoremOnSums`: matrix-block and Hilbert-space operator forms of the Theorem on Sums (Lemma 1), partial-gradient projections, translation-invariant Hessian vanishing, and non-`C²` joint non-vacuity witnesses (`theoremOnSums_matrix_witness`, `theoremOnSums_witness`). |
| `Papers/arxiv_2508_17106/DisjointSuperposition.lean` | Theorem 2, Remark 1 (Hong–Feng pointwise subsolutions, supersolutions, solutions, and strict inequality `strict_visc_ineq_hongFengU_add_hongFengV`), Remark 2, Remark 3 (`combinedLaplaceOp`), and joint non-vacuity witnesses. |
| `Papers/arxiv_2508_17106/IntroExamples.lean` | Introduction examples (`introExU`, `introExV`, `not_isViscositySolutionOn_introExU_add_introExV`, `isViscositySolutionOn_introExW`, `introExW_apply`), repaired Lindgren perturbation (`lindgrenAux`, `isViscositySolutionOn_lindgrenAux`, `isViscositySolutionOn_lindgrenPerturbation` on `prodDomain U Set.univ`), unconditional directional slope and viscosity-test gradient bounds (`exists_slope_ge_lindgrenPerturbation`, `norm_gradient_ge_of_isLocalMaxOn_lindgrenPerturbation`, `norm_gradient_ge_of_isLocalMinOn_lindgrenPerturbation`), `exists_lindgrenPerturbation_pos_rhs`, and `lindgrenPerturbation_witness`. |
| `Papers/arxiv_2508_17106/CommonVariables.lean` | Section 3.2: Proposition 3, Theorem 4, global and domain-restricted Proposition 5 (`isViscositySubsolutionOn_midpoint_of_convex`, `isDomainViscositySubsolutionOn_midpoint_of_convex`), Caffarelli–Cabré Hessian-only corollaries (`isViscositySubsolutionOn_midpoint_of_convex_hessian`, `isDomainViscositySubsolutionOn_midpoint_of_convex_hessian`), $C^2$ midpoint closure, and joint non-vacuity witnesses. |
| `Papers/arxiv_2508_17106/ConvexOperators.lean` | Non-subadditivity, non-superadditivity, and non-convexity of $-\Delta_\infty$, plus Examples (a)–(b): Hamilton–Jacobi (`hjOp`) and Pucci extremal (`pucciOp`, with `pucciOp_eq_neg_sInf` and attainment) operators and joint non-vacuity witnesses (`hjOp_midpoint_and_add_witness`, `pucciOp_midpoint_and_add_witness`). |
| `Papers/arxiv_2508_17106/InverseCurvature.lean` | Example (c): 1D inverse curvature operator (`invCurvatureOp`, `invCurvatureOp1D`, `invCurvatureDomain1D`), true Hessian `invCurvatureHessian` and `fderiv_fderiv_invCurvatureOp_eq`, normal-velocity/curvature derivation (`invCurvatureOp_eq_neg_of_normalVelocity_eq`, `invCurvatureOp_deriv_eq_neg_of_normalVelocity_eq`, `invCurvatureOp_normalVelocity_witness`), positive definiteness, convexity, full `USC` domain-restricted midpoint closure (`isDomainViscositySubsolutionOn_midpoint_invCurvatureOp1D`), non-`C²` `USC` witness (`invCurvatureOp1D_nonC2_usc_witness`), and negative sharpness theorems. |
| `Papers/arxiv_2508_17106/MetricCones.lean` | Section 4: geodesic and properness permanence for `Metric.ProdL1`, `Metric.ProdL2`, and `Metric.ScaledMetric`; Definition 2; generalized Theorem 6; supplementary scaled $\ell^2 \to \ell^1$ cone-comparison implication (`comparisonWithConesAbove_prodL1_of_scaled_prodL2`); and joint non-vacuity witnesses. |
| `Papers/arxiv_2508_17106/Errata.lean` | Compiling counterexamples on genuine domains for the two remaining compiled-source discrepancies in `arXiv:2508.17106v2` documented below under `## Formalization Notes`. |

## Formalization Notes

During formalization of `2509010Revision.tex` (`arXiv:2508.17106v2`), two mathematical discrepancies remaining in the compiled source text were identified, formalized as `sorry`-free counterexamples in `Papers/arxiv_2508_17106/Errata.lean`, and paired with proved repairs in the main development:

1. **Section 3.2, Example (c) (`2509010Revision.tex:628-631`): diagonal entries transposed in $\nabla^2 L$**
   - *Source text*: For $L(\xi, X) = (1 + \xi^2)^2 / X$ ($\xi \in \mathbb{R}$, $X > 0$), lines 628–631 print
     $$\nabla^2 L(\xi, X) = \begin{pmatrix} 2(1+\xi^2)^2 X^{-3} & -4\xi(1+\xi^2)X^{-2} \\ -4\xi(1+\xi^2)X^{-2} & (4+12\xi^2)X^{-1} \end{pmatrix}.$$
   - *Formalized counterexamples*: `Papers.arxiv_2508_17106.exampleC_hessian_display_counterexample`, `Papers.arxiv_2508_17106.paperExampleCHessianDisplay_00_ne_iteratedDeriv_at_0_2`, `Papers.arxiv_2508_17106.paperExampleCHessianDisplay_11_ne_iteratedDeriv_at_0_2`, `Papers.arxiv_2508_17106.paperExampleCHessianDisplay_ne_invCurvatureHessian_at_0_2`, and `Papers.arxiv_2508_17106.paperExampleCHessianDisplay_eq_invCurvatureHessian_iff` (in `Errata.lean`). At $(\xi, X) = (0, 2)$, the printed $(0, 0)$ entry gives $1/4$ against $\partial_\xi^2 L(0, 2) = 2$, and the printed $(1, 1)$ entry gives $2$ against $\partial_X^2 L(0, 2) = 1/4$ (preserving $\det(\nabla^2 L) = 8(1+\xi^2)^3 X^{-4}$, while disagreeing everywhere off the curve $2 (1 + 3\xi^2) X^2 = (1 + \xi^2)^2$).
   - *Repaired statement*: `Papers.arxiv_2508_17106.invCurvatureHessian`, `Papers.arxiv_2508_17106.fderiv_fderiv_invCurvatureOp_eq`, `Papers.arxiv_2508_17106.posDef_invCurvatureHessian`, and `Papers.arxiv_2508_17106.isDomainViscositySubsolutionOn_midpoint_invCurvatureOp1D` (in `InverseCurvature.lean`).

2. **Introduction (`2509010Revision.tex:133-142`): Lindgren perturbation `+ b` sign discrepancy**
   - *Source text*: With $w(x, y_1, y_2) = u(x) + a y_1 + b y_2^{4/3}$ ($a, b > 0$) and $-\Delta_\infty u = -\langle \nabla^2 u \nabla u, \nabla u \rangle$, lines 133–142 claim $-\Delta_\infty w = g$ in $\Omega' := \Omega \times \mathbb{R}^2$ with $\inf_{\Omega'} g > 0$.
   - *Formalized counterexample*: `Papers.arxiv_2508_17106.isViscositySolutionOn_lindgrenPerturbation_plus` and `Papers.arxiv_2508_17106.lindgren_plus_sign_counterexample` (in `Errata.lean`). Under the paper's sign convention for $-\Delta_\infty$, $+ b |y_2|^{4/3}$ ($b > 0$) satisfies $-\Delta_\infty (a y_1 + b |y_2|^{4/3}) = -\frac{64}{81} b^3 < 0$; on $\Omega = B_1(0) \subset \mathbb{R}^1$ with $u \equiv 0, f \equiv 0$, any RHS $g$ for $w$ evaluates to $-\frac{64}{81} b^3 < 0$ at $(0, (0, 1))$, refuting $\inf_{\Omega'} g > 0$.
   - *Repaired statement*: `Papers.arxiv_2508_17106.lindgrenAux`, `Papers.arxiv_2508_17106.isViscositySolutionOn_lindgrenPerturbation`, `Papers.arxiv_2508_17106.exists_slope_ge_lindgrenPerturbation`, `Papers.arxiv_2508_17106.norm_gradient_ge_of_isLocalMaxOn_lindgrenPerturbation`, `Papers.arxiv_2508_17106.norm_gradient_ge_of_isLocalMinOn_lindgrenPerturbation`, `Papers.arxiv_2508_17106.sq_le_norm_sq_gradient_lindgrenPerturbation`, and `Papers.arxiv_2508_17106.exists_lindgrenPerturbation_pos_rhs` (in `IntroExamples.lean`), using $- b |y_2|^{4/3}$ to obtain $-\Delta_\infty w = f(x) + \frac{64}{81} b^3$ on $\Omega \times \mathbb{R}^2$ alongside both unconditional neighborhood-slope/viscosity-gradient lower bounds and differentiability-point gradient bounds.

### Additional Formalization & Generalization Notes

- **Theorem 6**: `comparisonWithConesAbove_prodL1`, `comparisonWithConesBelow_prodL1`, and `comparisonWithConesOn_prodL1` generalize Theorem 6 by omitting unused `IsGeodesicSpace` hypotheses on `X` and `Y` (requiring only `[MetricSpace]` and `[ProperSpace]`) while `properSpace_prodL1` and `isGeodesicSpace_prodL1` verify permanence on `Metric.ProdL1`.
- **Supplementary scaled $\ell^2 \to \ell^1$ cone-comparison implication**: `comparisonWithConesAbove_prodL1_of_scaled_prodL2` is a supplementary scaled $\ell^2 \to \ell^1$ result complementing `2509010Revision.tex:747-750`; it holds for arbitrary subsets `W ⊆ X × Y` on which `w` is continuous and explicitly handles the coordinate-aligned degenerate cases `zHat.fst = z₀.fst` (`zHat.snd ≠ z₀.snd`) and `zHat.snd = z₀.snd` (`zHat.fst ≠ z₀.fst`).
- **Remaining minor editorial slips in `2509010Revision.tex`**:
  - Line 200 (Definition 1): `"(resp., local minimum)"` inside the subsolution clause is an editorial slip (supersolutions are defined cleanly on lines 204–207).
  - Line 294 (Section 2, disjoint superposition definition): $\mathcal{U} \times \mathcal{V} \subset \mathbb{R}^m \times \mathbb{R}^n$ writes $\mathbb{R}^m \times \mathbb{R}^n$ for $\mathbb{R}^n \times \mathbb{R}^m$ (relative to $\mathcal{U} \subset \mathbb{R}^n$, $\mathcal{V} \subset \mathbb{R}^m$ on line 284).
  - Line 391 (Remark 2): $-\Delta v \le g(y)$ in $\mathcal{U}$ writes "in $\mathcal{U}$" for "in $\mathcal{V}$".
- **Natural parameter generalizations in Examples (b) and (c)**:
  - Line 620 (Example (b)): Pucci ellipticity and `sInf` representation are formalized at the natural generality `lam ≤ Lam` (and `0 ≤ lam ≤ Lam` for ellipticity), generalizing $0 < \lambda \le \Lambda$.
  - Lines 622–637 (Example (c)): `isDomainViscositySubsolutionOn_midpoint_invCurvatureOp1D` proves full `USC` domain-restricted viscosity subsolution midpoint closure for `invCurvatureOp1D ≤ c` with arbitrary threshold `c : ℝ` (since $(1 + \xi^2)^2 / X > 0$ on $X > 0$ admits no solutions at `c ≤ 0`, proved in `not_exists_contDiffOn_invCurvatureOp1D_subsolution_nonpos`), witnessed non-vacuously at `c = 2` on `Metric.ball 0 (1 / 4)` by non-$C^2$ functions in `invCurvatureOp1D_nonC2_usc_witness`.

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
```

## Related formalizations

- [https://github.com/na0b/superposition-lean](https://github.com/na0b/superposition-lean) — Independent Lean 4 formalization referencing arXiv:2508.17106.
