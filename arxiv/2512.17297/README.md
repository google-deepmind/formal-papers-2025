# A Representation for the Integral Kernel of the Composition of Multivariate Bernstein–Durrmeyer Operators

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ulrich Abel, Ana Maria Acu, Margareta Heilmann, and Ioan Rașa,
*A representation for the integral kernel of the composition of multivariate Bernstein–Durrmeyer
operators* (`arXiv:2512.17297`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

Ulrich Abel, Ana Maria Acu, Margareta Heilmann, and Ioan Rașa, *A representation for the integral
kernel of the composition of multivariate Bernstein–Durrmeyer operators* (`arXiv:2512.17297`).

### Section 3 Display-Equation Typo (`AAHR-Kernel-representations-multivariate-arXiv.tex:380–382`)

In the proof of the Main Theorem (`AAHR-Kernel-representations-multivariate-arXiv.tex`, lines
376–383, `arXiv:2512.17297`), the intermediate reduction of the shifted multinomial sum writes
$$\sum_{\substack{|\beta| = m \\ \beta \ge \ell}} \binom{m - |\ell|}{\beta - \ell} \mathbf{x}^\beta
  = \sum_{|\beta| = m - |\ell|} \binom{m - |\ell|}{\beta} \mathbf{x}^{\beta + \ell}
  = \mathbf{x}^\ell \sum_{|\beta| = m - |\ell|} \binom{m - |\ell|}{\beta} B_\beta(x)
  = \mathbf{x}^\ell.$$
Because $B_\beta(x) = \binom{|\beta|}{\beta} \mathbf{x}^\beta$ already includes the multinomial
coefficient $\binom{m - |\ell|}{\beta}$, the third expression duplicates that factor and does not
equal $\mathbf{x}^\ell$ in general. Under all standing hypotheses of the paper ($d = 1 > 0$,
$m = 2 > 0$, $\ell = (0, 0)$ with $|\ell| = 0 \le m$, and $x = (1/2) \in \mathbb{S}^1$), the third
expression evaluates to $\frac{3}{2} \ne 1 = \mathbf{x}^\ell$.

- **Formalized counterexample (standard Lean axioms)**:
  `Papers.arxiv_2512_17297.sum_multinomial_mul_simplexBernsteinEval_counterexample_val` and
  `Papers.arxiv_2512_17297.not_forall_sum_multinomial_mul_simplexBernsteinEval_eq_pow` in
  `Papers/arxiv-2512.17297/CompositionKernel.lean`.
- **Adjusted formulation and downstream results**: Dropping the duplicated multinomial coefficient gives
  $\mathbf{x}^\ell \sum_{|\beta| = m - |\ell|} B_\beta(x) = \mathbf{x}^\ell$, which holds for all
  $d, m \in \mathbb{N}$, $|\ell| \le m$, and $x \in \mathbb{R}^d$ (proved in
  `Papers.arxiv_2512_17297.sum_multinomial_sub_mul_pow`). The Main Theorem and all downstream
  corollaries hold without modification.

## Source & Attribution

- **Title**: *A representation for the integral kernel of the composition of multivariate Bernstein-Durrmeyer operators*
- **Author(s)**: Ulrich Abel, Ana Maria Acu, Margareta Heilmann, Ioan Rasa
- **Copyright**: Copyright © 2025 Ulrich Abel, Ana Maria Acu, Margareta Heilmann, Ioan Rasa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.17297v1 (`arXiv:2512.17297v1`); arXiv math.CA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All definitions, intermediate algebraic identities, and theorems in Sections 1–3 of
`arXiv:2512.17297` are formalized in Lean 4 under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) inside the namespace `Papers.arxiv_2512_17297`:

- **Standard simplex and Bernstein basis (`SimplexBasis.lean`)**: coordinatewise characterization
  of the $d$-dimensional standard simplex $\mathbb{S}^d \subset \mathbb{R}^d$
  (`TauCeti.fullSimplex d`), barycentric coordinates $\mathbf{x} = (1 - \sum_{i=1}^d x_i, x_1,
  \dots, x_d)$, integer-indexed multinomial coefficients vanishing at negative entries, real
  binomial coefficients $\binom{s}{m}$, and $d$-variate Bernstein basis polynomials
  $B_\alpha(x) = \binom{|\alpha|}{\alpha} \mathbf{x}^\alpha$.
- **Simplex inner product and Bernstein–Durrmeyer operators (`DurrmeyerOperator.lean`)**:
  unweighted $L^2(\mathbb{S}^d)$ pairing $\langle f, g \rangle = \int_{\mathbb{S}^d} f(x) g(x)\,
  \mathrm{d}x$, exact inductive evaluation $\int_{\mathbb{S}^d} \mathbf{x}^\alpha\,\mathrm{d}x
  = \alpha! / (|\alpha| + d)!$, normalization $\langle \mathbf{1}, B_\alpha \rangle = |\alpha|! /
  (|\alpha| + d)!$, Gram matrix formula for $\langle B_\alpha, B_\beta \rangle$, degree-$n$
  operator $M_n$ and symmetric kernel $K_n(x, y)$, and domain inclusions $L^p(\mathbb{S}^d),
  C(\mathbb{S}^d) \subseteq L^1(\mathbb{S}^d)$.
- **Composition kernel and Section 3 reductions (`CompositionKernel.lean`)**: multivariate
  composition kernel $K_{m,n}(x, y)$ of $M_m \circ M_n$, kernel convolution
  $K_{m,n}(x, y) = \int_{\mathbb{S}^d} K_m(x, t) K_n(t, y)\,\mathrm{d}t$, integral-kernel action
  $((M_m \circ M_n) f)(x) = \int_{\mathbb{S}^d} f(y) K_{m,n}(x, y)\,\mathrm{d}y$ on
  $L^1(\mathbb{S}^d)$, $L^p(\mathbb{S}^d)$, and $C(\mathbb{S}^d)$, factorial double-sum
  expansion, inner-sum expansion over $|\alpha| = n$, shifted multinomial sum identities, and a
  counterexample to a minor display-equation typo in Section 3 (see `## Formalization Notes`).
- **Main diagonal representation and corollaries (`MainRepresentation.lean`)**: finite-support,
  `Summable`, and `HasSum` guards for the series over $\ell \in \mathbb{N}_0^{d+1}$, diagonal
  representation of $K_{m,n}(x, y)$ in finite-sum, `tsum`, and `Ring.choose` forms for all
  $d, m, n \in \mathbb{N}$ and $x, y \in \mathbb{R}^d$, commutativity $M_m \circ M_n = M_n \circ M_m$
  on $L^1(\mathbb{S}^d)$, expansion of $M_m \circ M_n$ as a linear combination of
  $M_0, \dots, M_{\min(m, n)}$, and an explicit non-degenerate $d = 2$ witness on $\mathbb{S}^2$.
- **Univariate $r = 2$ and $r = 3$ kernel identities (`UnivariateKernels.lean`)**: built directly on
  Mathlib's `bernsteinPolynomial` and `PaperLib`'s `Polynomial.bernsteinDurrmeyerKernel`,
  `Polynomial.bernsteinDurrmeyer`, and `Polynomial.shiftedLegendreRodrigues`, bridging them to the
  $d = 1$ simplex definitions, verifying the integral-operator action of $M_m \circ M_n$ and
  $M_{n_3} \circ M_{n_2} \circ M_{n_1}$, and proving the two-operator ($r = 2$) Bernstein and
  shifted-Legendre kernel representations, linear-combination decomposition, and three-operator
  ($r = 3$) kernel representation from Section 1.

## Module Map

- `Papers/arxiv-2512.17297.lean` — Top-level module re-exporting the five formalization modules.
- `Papers/arxiv-2512.17297/SimplexBasis.lean` — Standard simplex characterization, barycentric
  coordinates, integer-indexed multinomials, real binomial coefficients, and multivariate
  Bernstein basis polynomials.
- `Papers/arxiv-2512.17297/DurrmeyerOperator.lean` — Simplex inner product, Dirichlet monomial
  integrals, Bernstein basis Gram formula, multivariate Bernstein–Durrmeyer operator $M_n$,
  kernel $K_n$, and $L^p(\mathbb{S}^d), C(\mathbb{S}^d) \subseteq L^1(\mathbb{S}^d)$ inclusions.
- `Papers/arxiv-2512.17297/CompositionKernel.lean` — Composition kernel $K_{m,n}(x, y)$,
  convolution and operator composition identities, Section 3 algebraic reductions, and
  counterexample to the Section 3 display-equation typo documented in `## Formalization Notes`.
- `Papers/arxiv-2512.17297/MainRepresentation.lean` — Main diagonal representation of
  $K_{m,n}(x, y)$, commutativity, linear-combination decomposition, and $d = 2$ witness.
- `Papers/arxiv-2512.17297/UnivariateKernels.lean` — Univariate ($d = 1$) Bernstein–Durrmeyer
  bridge, operator-composition action, $r = 2$ Bernstein and shifted-Legendre representations,
  linear-combination expansion, and $r = 3$ composition kernel representation.

## Key Formalized Results

| Preprint Reference (`arXiv:2512.17297`) | Lean Declaration (`Papers.arxiv_2512_17297`) |
|:--- |:--- |
| Section 1, univariate operator & $d = 1$ simplex bridge | `eval_bernsteinPolynomial_eq_simplexBernsteinEval`, `bernsteinDurrmeyerKernel_eq_simplexDurrmeyerKernel`, `bernsteinDurrmeyer_eq_simplexDurrmeyerOp` |
| Section 1, Theorem 1 (univariate $r = 2$ composition kernel) | `bernsteinDurrmeyer_comp_apply`, `univariateCompKernel2_eq_sum`, `univariateCompKernel2_comm`, `bernsteinDurrmeyer_comp_eq_sum` |
| Section 1, shifted-Legendre kernel representation | `univariateCompKernel2_eq_sum_legendre` |
| Section 1, Theorem 2 (univariate $r = 3$ composition kernel) | `bernsteinDurrmeyer_comp3_apply`, `univariateCompKernel3_eq_sum` |
| Section 2, standard simplex & barycentric coordinates | `mem_fullSimplex_iff_bounds`, `barycentricCoords`, `barycentricCoords_mem_simplexDomain_iff` |
| Section 2, integer multinomials & real binomials | `intMultinomial`, `ringChoose_real_eq_prod_div_factorial` |
| Section 2, multivariate Bernstein basis $B_\alpha(x)$ | `simplexBernsteinEval`, `sum_simplexBernsteinEval`, `simplexBernsteinEval_mul` |
| Section 2, inner product & operator $M_n$ | `simplexInner`, `simplexDurrmeyerOp`, `simplexDurrmeyerKernel`, `simplexDurrmeyerOp_eq_setIntegral` |
| Section 3, Dirichlet & Bernstein inner products | `setIntegral_fullSimplex_prod_barycentricCoords_pow`, `simplexInner_one_simplexBernsteinEval`, `simplexInner_simplexBernsteinEval` |
| Section 3, composition kernel & operator composition | `simplexDurrmeyerCompKernel`, `simplexDurrmeyerCompKernel_eq_setIntegral`, `simplexDurrmeyerOp_comp_apply` |
| Section 3, intermediate factorial & shifted-sum identities | `simplexDurrmeyerCompKernel_eq_double_sum_factorial`, `sum_simplexBernsteinEval_mul_factorial_div`, `sum_multinomial_sub_mul_pow`, `sum_intMultinomial_sub_mul_pow` |
| Section 3, display-equation formalization note (lines 380–382; see `## Formalization Notes`) | `sum_multinomial_mul_simplexBernsteinEval_counterexample_val`, `not_forall_sum_multinomial_mul_simplexBernsteinEval_eq_pow` |
| Section 3, Main Theorem (diagonal representation of $K_{m,n}(x, y)$) | `simplexDurrmeyerCompKernel_eq_sum`, `simplexDurrmeyerCompKernel_eq_tsum`, `simplexDurrmeyerCompKernel_eq_tsum_ringChoose` |
| Section 1 & Section 3, commutativity & linear-combination expansion | `simplexDurrmeyerCompKernel_comm`, `simplexDurrmeyerOp_comp_comm`, `simplexDurrmeyerOp_comp_eq_sum` |
