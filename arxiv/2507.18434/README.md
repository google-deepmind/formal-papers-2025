# Guessing sequences of eigenvectors for LMPs defining spectrahedral relaxations of Eulerian rigidly convex sets

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Alejandro González Nevado, *Guessing sequences of eigenvectors for LMPs defining spectrahedral relaxations of Eulerian rigidly convex sets* (`arXiv:2507.18434v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no extra axioms or conditional hypotheses.

## Formalization Notes

This section records two compiled formalization notes identified during the Lean 4 formalization of Alejandro González Nevado, *Guessing sequences of eigenvectors for LMPs defining spectrahedral relaxations of Eulerian rigidly convex sets* (`arXiv:2507.18434v1`). In both cases, the downstream theorems of the paper use the mathematically correct expressions and remain unaffected.

### 1. Sign of $a_i a_{ij}$ in Computation 4.5 ($L$-form for degree up to three)

- **Source location**: `main.tex`, line 309 (Section 4, Computation 4.5, *$L$-form for degree up to three*, in `arXiv:2507.18434v1`).
- **Printed statement**: For a polynomial $p$ with $p(0) = 1$ and degree-$\le 3$ truncation
  $$1 + \sum_i a_i x_i + \sum_{i \le j} a_{ij} x_i x_j + \sum_{i \le j \le k} a_{ijk} x_i x_j x_k,$$
  the printed identity for $i < j$ states
  $$L_p(x_i^2 x_j) = a_{iij} + a_i a_{ij} - a_j a_{ii} + a_i^2 a_j.$$
- **Counterexample**: Take the bivariate real-zero polynomial
  $$p(x_0, x_1) = (1 + x_0)^2 (1 + x_1) = 1 + 2 x_0 + x_1 + x_0^2 + 2 x_0 x_1 + x_0^2 x_1,$$
  which satisfies $p(0, 0) = 1$ and has coefficients $a_0 = 2$, $a_1 = 1$, $a_{00} = 1$, $a_{01} = 2$, $a_{001} = 1$. Since $-\log p(-x_0, -x_1) = -2 \log(1 - x_0) - \log(1 - x_1)$ has no mixed terms, the true $L$-form value is $L_p(x_0^2 x_1) = 0$. The printed formula with $+ a_0 a_{01}$ instead evaluates to $1 + 2 \cdot 2 - 1 \cdot 1 + 2^2 \cdot 1 = 8 \neq 0$.
  - Formalized in `Papers/arxiv_2507_18434/RelaxationAndLForms.lean`: `erratumLFormPoly`, `isRealZero_erratumLFormPoly`, `erratumLForm_counterexample`, `erratumLForm_paper_formula_eq`, and `erratumLForm_paper_formula_ne`.
- **Corrected formula**: The coefficient of $a_i a_{ij}$ is negative:
  $$L_p(x_i^2 x_j) = a_{iij} - a_i a_{ij} - a_j a_{ii} + a_i^2 a_j.$$
  Proved in full generality as `MvPolynomial.schweighoferLForm_X_sq_mul_X` in `PaperLib/Optimization/Conic/SchweighoferLForm.lean`. Note that Computation 6.4 (items 6–7) in Section 6 of `arXiv:2507.18434v1` uses the corrected sign and holds verbatim (`eulerianLForm_X_sq_mul_X_lt`, `eulerianLForm_X_sq_mul_X_gt`).

### 2. Missing `+` operator at a line break in Proposition 12.1 (expression for $D$)

- **Source location**: `main.tex`, lines 610–611 (Section 12, Proposition 12.1, in `arXiv:2507.18434v1`).
- **Printed statement**: Across the line break in the displayed formula for $D$, the term $+ 2^{-4+2m} m^2$ is immediately followed by $(-3 + 2^{-1+m} + 2^{1+m} - 2^{2+m} + 2^{2+2m} - 2m - 2^{-1+m} m) y$ without an intervening `+` sign, so read literally the displayed expression contains the product
  $$2^{-4+2m} m^2 (-3 + 2^{-1+m} + 2^{1+m} - 2^{2+m} + 2^{2+2m} - 2m - 2^{-1+m} m) y$$
  rather than the sum of the constant term $2^{-4+2m} m^2$ and the linear $y$-term.
- **Counterexample**: At $m = 2$ (degree $n = 4$), the actual quadratic form $v^\top M_{4, 0} v$ evaluated on the structured guess vector $v = (y, 0, \tfrac{1}{2}, 1, 1)$ differs from the literal multiplicative reading both at $y = 0$ (by $2^{-4+4} \cdot 2^2 = 4$) and at $y = 1$.
  - Formalized in `Papers/arxiv_2507_18434/StructuredBoundLinearization.lean`: `erratum2PrintedD`, `erratum2_counterexample_at_zero`, and `erratum2_counterexample_at_one`.
- **Corrected formula**: Restoring the omitted `+` sign between $+ 2^{-4+2m} m^2$ and $(-3 + 2^{-1+m} + 2^{1+m} - 2^{2+m} + 2^{2+2m} - 2m - 2^{-1+m} m) y$ yields `newD m y`, which matches $v^\top M_{2m, 0} v$ identically for all $m \ge 1$ and $y \in \mathbb{R}$ (`dotProduct_structuredGuessVector_constMatrix` in `Papers/arxiv_2507_18434/StructuredBoundLinearization.lean`).

## Source & Attribution

- **Title**: *Guessing sequences of eigenvectors for LMPs defining spectrahedral relaxations of Eulerian rigidly convex sets*
- **Author(s)**: Alejandro González Nevado
- **Copyright**: Copyright © 2025 Alejandro González Nevado (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.18434 (`arXiv:2507.18434v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

The paper studies Schweighofer's spectrahedral relaxation of the rigidly convex sets of multivariate Eulerian polynomials $A_n(x_1, \dots, x_n)$ and extracts lower bounds on the magnitude $|q_1^{(n)}|$ of the leftmost root of the univariate Eulerian polynomial $A_n(x)$ along the diagonal $x_1 = \dots = x_n = x$. Whereas a previous linearization using $(y, 1, -1, \dots, -1)$ improves on the optimal univariate spectrahedral bound $\mathrm{un}(n)$ only by a vanishing gap $\sim \frac{1}{2}(3/4)^n \to 0$, the structured dyadic sequence of approximate generalized eigenvectors $(y, (-2^{m-i})_{i=3}^m, (0, \tfrac{1}{2}), (1)_{i=1}^m)$ at even degree $n = 2m$ achieves an exponentially growing improvement $\mathrm{mult}_{v(2m)}(2m) - \mathrm{un}(2m) \sim \frac{3}{8}(9/8)^m \to +\infty$.

Every mathematical definition, construction, computation, lemma, proposition, theorem, and corollary in `arXiv:2507.18434v1` is formalized and proved under standard Lean axioms. Exploratory numerical plotting and computer-algebra heuristic remarks (Experiment 10.5 / `eigenvectors.png` and Procedure 11.4 Mathematica workflow notes) are non-theorem heuristics and are outside formal proof scope.

## Shared Background Modules

Reusable, paper-independent real-zero polynomial and Schweighofer relaxation foundations were contributed to `PaperLib`:

- `PaperLib/Optimization/Conic/RealZeroPolynomial.lean`: real-zero polynomials (`MvPolynomial.IsRealZero`), smooth real-zero polynomials (`MvPolynomial.IsSmoothRealZero`), open/closed rigidly convex sets (`MvPolynomial.openRigidlyConvexSet`, `MvPolynomial.rigidlyConvexSet`), degree-$d$ homogenization bridge to hyperbolicity cones, and determinantal spectrahedra.
- `PaperLib/Optimization/Conic/RealZeroStability.lean`: complex-ray characterization and closure properties of real-zero polynomials, directional hyperbolicity (`MvPolynomial.IsHyperbolicInDir`), upper-half-plane stability vs. positive-orthant hyperbolicity, projective dehomogenization, connected-component identification of rigidly convex sets, and bivariate half-plane stability along nonvanishing rays (`MvPolynomial.isHalfPlaneStable_bivariate_of_realZero_ray`).
- `PaperLib/Optimization/Conic/SchweighoferLForm.lean`: logarithmic $L$-form (`MvPolynomial.schweighoferLForm`) from the multivariate formal power series logarithm, scaling invariance, exact degree-$\le 3$ closed formulas, and the adjoint linear pullback identity.
- `PaperLib/Optimization/Conic/SchweighoferRelaxation.lean`: degree-one mold matrix, Schweighofer constant/coordinate/pencil matrices, spectrahedral relaxation (`MvPolynomial.schweighoferSpectrahedron`), and a complete proof of Schweighofer's relaxation theorem (`MvPolynomial.IsRealZero.rigidlyConvexSet_subset_schweighoferSpectrahedron`) via bivariate pullback and the Pick–Markov second-moment inequality.

## Paper Module Map (`Papers/arxiv_2507_18434/`)

- `Papers/arxiv_2507_18434.lean`: public entry point re-exporting all paper modules.
- `Papers/arxiv_2507_18434/EulerianPolynomials.lean`: Section 1 — polynomialization, Pascal and Eulerian triangles, univariate/bivariate/multivariate Eulerian polynomials, Borcea–Brändén real stability, real hyperbolicity, and palindromic root inversion (`leftmostEulerianRoot_eq_inv_rightmostEulerianRoot`).
- `Papers/arxiv_2507_18434/DescentTopCounting.lean`: Sections 1 & 6 — exact descent-top finsets $R(n, S)$, value-insertion permutation bijections, and the combinatorial expansion of `eulerianMultivariateHom` and `eulerianMultivariate` over $\mathfrak{S}_{n+1}$.
- `Papers/arxiv_2507_18434/DescentTopFormulas.lean`: Section 6 — Corollary 6.2 (both complement and subset-deletion inclusion-exclusion formulas for $|R(n, X)|$, gap tuples, and hat-factorials) and Computation 6.3 (explicit $|X| \in \{1, 2, 3\}$ counts and squarefree Eulerian coefficients).
- `Papers/arxiv_2507_18434/RelaxationAndLForms.lean`: Sections 1, 4–7 — Pascal orthant rigidly convex set, real-zero property of $A_n(\mathbf{x}, \mathbf{1})$ (Corollary 5.3), spectrahedral inclusion, all eight degree-$\le 3$ Eulerian $L$-form values (Computation 6.4), diagonal LMP and root-bounding procedure (Algorithm 7.3), shared diagonal $K$-sum formulas, and the compiling counterexample for Note 1.
- `Papers/arxiv_2507_18434/BoundExpressions.lean`: Sections 8–10 & 12–13 — asymptotic comparison characterizations (`IsEquivalent`, `IsLittleO`), univariate Rayleigh supremum (`univariateRelaxationBound`), previous sign-pattern guess vector (`prevGuessVector`, `prevD`, `prevN`, `prevOptY`, `prevMultBound`), and structured dyadic guess vector (`structuredGuessVector`, `newD`, `newN`, `suboptY`, `newMultBound`).
- `Papers/arxiv_2507_18434/RadicalAsymptotics.lean`: Sections 9, 11 & 13 — radical-conjugation identities, strict positivity of `prevD`/`prevN` at `prevOptY` (`2 ≤ n`), and single-radical asymptotic expansions of `univariateRelaxationBound`, `prevOptY`, and `suboptY`.
- `Papers/arxiv_2507_18434/AsymptoticExplosion.lean`: Sections 9, 13 & 14 — Proposition 13.1 (`newD_suboptY_pos`, `newN_suboptY_pos`), vanishing gap for the previous bound (`prevMultBound n - univariateRelaxationBound n ~ (1/2) * (3/4)^n`), Lemma 13.2 (`newMultBound m - univariateRelaxationBound (2 * m) ~ (3/8) * (9/8)^m`), and Corollary 14.1 (exponential divergence to $+\infty$).
- `Papers/arxiv_2507_18434/PreviousBoundLinearization.lean`: Section 9 — Worpitzky coefficients of `eulerianUnivariate`, univariate spectrahedral root bound (`univariateRelaxationBound_le_abs_leftmostEulerianRoot`), and Lemma 9.1 matrix quadratic-form identities for `prevGuessVector`.
- `Papers/arxiv_2507_18434/StructuredBoundLinearization.lean`: Section 12 — Proposition 12.1 matrix quadratic-form identities for `structuredGuessVector`, general linearized root bounds, and the compiling counterexamples for Note 2.
- `Papers/arxiv_2507_18434/MainBounds.lean`: end-to-end assembly of the headline root bounds and exponential asymptotic improvement (`exponential_improvement_eulerian_root_bounds`).
- [Formalization Notes](#formalization-notes): record of two formalization notes in `arXiv:2507.18434v1` with compiling Lean counterexamples and amended theorems.
