# $d$-Orthogonal Polynomials, Fuss-Catalan Matrices and Lattice Paths (`arXiv:2505.16718v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Paul Barry**, *$d$-orthogonal polynomials, Fuss-Catalan matrices and
lattice paths*, `arXiv:2505.16718v1` (<https://arxiv.org/abs/2505.16718>, 2025-05-22).

## Scope

All nine sections of `arXiv:2505.16718v1` — Propositions 1–5, Examples 6–7, Theorem 8, Examples
9–12, Propositions 13–18, Examples 19–21, Proposition 22, Corollary 23, Figures 1–2, and all
displayed recurrences, concrete matrix tables, Hankel transforms, and cubic resolvents of Sections
1–9 — are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
zero imported megatheorems and zero unproven conjecture hypotheses. Minor convention clarifications
and typographical slips in displayed formulas and numerical tables of `arXiv:2505.16718v1` are
documented with compiling counterexample witnesses and amended statements in
`## Formalization Notes`.

## Section-to-Module Mapping

The formalization is exported by `Papers/arxiv_2505_16718.lean` and organized into thirteen modules
under `namespace Papers.arxiv_2505_16718`:

| Source section | Lean module | Mathematical contents |
|:--- |:--- |:--- |
| Section 1 (`FCR.tex`, lines 73–153) | `GeneralizedCatalan.lean` | Generalized Fuss-Catalan series $g_r(X) = 1 + X g_r(X)^r$ for all $r \in \mathbb{Z}$, initial expansions for $r = -4, \dots, 4$, Raney lattice-path enumeration (Proposition 1), compositional reversions of $X g_r(X)$ and $X g_r(X)^r$ (Propositions 2–3), and $(A, Z)$-series of $(g_r(X), X g_r(X))$ and $(g_r(X), X g_r(X)^r)$ (Propositions 4–5). |
| Section 2 (`FCR.tex`, lines 173–194, 197–234) | `RiordanCharacterization.lean` | Bivariate generating functions, row and diagonal sum series, matrix rectification and downshift (Examples 6–7), right multiplication by $\mathbf{B}^T$, lower-triangular inverses, production matrices, and Riordan $(A, Z)$-sequence characterization. |
| Section 2 (`FCR.tex`, lines 195–196, 235–265) | `AlmostRiordanAndMerliniHe.lean` | Order-$m$, first-order, and second-order almost-Riordan groups and Riordan subgroup embedding (lines 195–196), Merlini–He matrix recurrence characterization (Theorem 8), and colored lattice-path quadratic functional equation. |
| Section 3 (`FCR.tex`, lines 266–337) | `DOrthogonalPolynomials.lean` | Monic degree-graded polynomial coefficient and moment matrices, constant-coefficient $d$-orthogonal polynomial sequences, almost-Riordan coefficient representations, $(d + 2)$-diagonal moment production matrices, and Riordan reduction criteria for $d = 1, 2, 3$. |
| Section 4 (`FCR.tex`, lines 340–428) | `SpecialFussCatalanPolynomials.lean` | Special $(r - 1)$-orthogonal Fuss-Catalan polynomials $P_n^{(r)}(X)$ whose coefficient array is $(g_r(X), X g_r(X)^r)^{-1}$, general $(r + 1)$-term recurrence, and explicit radical/trigonometric specializations for $r = 1, 2, 3, 4$ (Examples 9–12). |
| Sections 5–7 (`FCR.tex`, lines 430–801) | `FussCatalanMatrices.lean` | Lagrange-inversion closed forms for $(g_r(X), X g_r(X)^r)$ (Proposition 13), Fuss-Catalan matrices via rectification and right multiplication by $\mathbf{B}^T$ (Propositions 14–17), Riordan factorizations, and general closed forms and numerical tables for $r = 0, \dots, 4$. |
| Section 8 (`FCR.tex`, lines 802–1193) | `FussCatalanPaths.lean` | Planar lattice-path models `FCPath` (step set $\{(0, 1), (1, 1 - r)\}$) and `FCRPath` (step set $\{(1, 1), (2 - r, 1 - r)\}$), planar shear bijection, step recurrences, closed-form path counts, and exact grid tables for Figures 1 and 2. |
| Section 9 (`FCR.tex`, lines 1235–1268) | `HankelTransforms.lean` | General Hankel determinants `hankelMatrix` / `hankelTransform`, Riordan invariance of Hankel transforms (`hankelTransform_eq_det_riordanHankelCongr`), diagonal-difference characterization of rational series, and banded unit-lower-triangular $U J U^T$ determinant theorem. |
| Section 9, Example 19 (`FCR.tex`, lines 1237–1244) | `CubicHankelEx16.lean` | Radical formulas for $(t(X^3), X(1 + X t(X^3)))^{-1}$ over commutative rings with $2$ invertible, integer first-column sequence `ex16InvGInt`, and period-$3$ Hankel transform $1, 0, -1, 2, 0, -2, 3, 0, -3, \dots$. |
| Section 9, Example 20 (`FCR.tex`, lines 1258–1265) | `CubicHankelEx17A.lean` | Even-Catalan convolution series $a(X)$ for $(f(X)/X, X(1 + f(X)))^{-1}$ in the $4$-banded $1$-entry case, radical formulas, and all four associated Hankel transforms (`hankelTransform_ex17ASeq`, `_add_one`, `_add_two`, `_prepend_zero`). |
| Section 9, Example 20 (`FCR.tex`, lines 1265–1268) | `CubicHankelEx17G.lean` | Period-$6$ quasi-polynomial Hankel transform $1, -1, -2, 3, 0, -3, 4, -1, -5, 6, 0, -6, \dots$ of `ex17GSeq` and its rational generating function $(1 - X^2) / ((1 - X + X^2)(1 + X + X^2)^2)$. |
| Section 9 (`FCR.tex`, lines 1197–1327) | `FurtherDirections.lean` | $s$-parameterized Fuss-Catalan matrix and $r = 2$ Riordan rectification, right-binomial-downshift identities (Propositions 18 and 22, Corollary 23), Bell-inverse family, Examples 19–21 (Motzkin-bordered production matrix, radical formulas, trigonometric cubic resolvents), and general $(a, b, c)$ $3$-banded case. |
| Section 9, Example 21 (`FCR.tex`, lines 1293–1296) | `CubicResolventEx18.lean` | Analytic convergence (`Summable`) on $\lvert x\rvert \le 1/8$ and exact `tsum` identities equating the convergent real generating series of `(ex18NewRiordan ℝ).g` and `.f` to `ex18RealG` and `ex18RealF` on $(0, 1/8)$. |

## Formalization Notes

The notes below record minor convention clarifications and typographical or algebraic slips observed
in the compiled LaTeX source of Paul Barry, *$d$-orthogonal polynomials, Fuss-Catalan matrices and
lattice paths*, `arXiv:2505.16718v1` (<https://arxiv.org/abs/2505.16718>), together with the
corresponding Lean 4 theorems and counterexample witnesses in `Papers/arxiv_2505_16718/`.

---

### 1. Section 3 (`FCR.tex`, lines 267–279; Section 4, lines 387–396) — $Z$-series of the pre-Fuss-Catalan moment array (`arXiv:2505.16718v1`)

- **Compiled source text**: Lines 267–268 state that the Riordan array $(g(x), x g_r(x))$ has
  production matrix generated by $Z(x) = (1 - x)^{r+1}$ and $A(x) = (1 + x)^r$, followed on lines
  270–279 (and lines 387–396) by the $7 \times 7$ leading submatrix for $r = 3$ with column $0$
  beginning $1, 2, 1, 0, \dots$.
- **Note**: The displayed $7 \times 7$ production matrix is the production matrix of the
  pre-Fuss-Catalan-Riordan moment array $(g_r(x), x g_r(x)^r)$, which by Proposition 5 has
  $Z(x) = (1 + x)^{r-1}$ and $A(x) = (1 + x)^r$. At $r = 3$, $Z(x) = (1 + x)^2 = 1 + 2x + x^2$
  (matching column $0$ directly), whereas $(1 - x)^4 = 1 - 4x + 6x^2 - 4x^3 + x^4$ has linear
  coefficient $-4 \neq 2$.
- **Lean counterexample witness**: `Papers.arxiv_2505_16718.erratum_lines_267_279_int`
  (`Papers/arxiv_2505_16718/SpecialFussCatalanPolynomials.lean`).
- **Amended Lean theorems**: `Papers.arxiv_2505_16718.zSeries_preFussCatalanRiordan` and
  `Papers.arxiv_2505_16718.aSeries_preFussCatalanRiordan`
  (`Papers/arxiv_2505_16718/GeneralizedCatalan.lean`), and
  `Papers.arxiv_2505_16718.preFussCatalanRiordan_three_table`
  (`Papers/arxiv_2505_16718/SpecialFussCatalanPolynomials.lean`).

---

### 2. Section 3 (`FCR.tex`, lines 300, 313, 326, and 330) — $(1, 0)$- and $(5, 2)$-entries of the moment production matrices (`arXiv:2505.16718v1`)

- **Compiled source text**: In the displayed production matrices of the moment arrays of the
  constant-coefficient $d$-orthogonal polynomial sequences for $d = 2$ and $d = 3$ (lines 300, 313,
  and 326), entry $(1, 0)$ is printed as $\alpha(\beta - \alpha)$ (or $a\alpha$ under
  $\beta - \alpha = a$). In addition, row $5$ of the displayed $7 \times 7$ moment production matrix
  for $d = 3$ (line 330) is printed as `0 & 0 & 0 & c & b & a & 1` (with `0` at entry $(5, 2)$).
- **Note**: From $P_0(x) = 1$, $P_1(x) = x - \alpha$, and $P_2(x) = x^2 - \beta x - \gamma$, we
  have $x^2 = P_2(x) + \beta P_1(x) + (\alpha\beta + \gamma) P_0(x)$ and
  $x P_1(x) = P_2(x) + (\beta - \alpha) P_1(x) + (\alpha(\beta - \alpha) + \gamma) P_0(x)$. Thus
  the initial moments are $\mu_0 = 1$, $\mu_1 = \alpha$, and $\mu_2 = \alpha\beta + \gamma$, so
  entry $(1, 0)$ of the moment production matrix equals
  $\mu_2 - \alpha\mu_1 = \alpha(\beta - \alpha) + \gamma$. On the $r = 3$ Fuss-Catalan
  specialization ($a = 3, b = 3, c = 1, \alpha = 1, \beta = 4, \gamma = -1$), entry $(1, 0)$ is
  $1 \cdot 3 + (-1) = 2 \neq 3$; on the $r = 4$ specialization ($a = 4, b = 6, c = 4, d = 1,
  \alpha = 1, \beta = 5, \gamma = -1, \rho = 9, \sigma = -15, \tau = 1$), entry $(1, 0)$ is
  $3 \neq 4$ and entry $(5, 2)$ of the $d = 3$ moment production matrix is the subdiagonal constant
  $d = 1 \neq 0$ (matching `d` on lines 328, 329, and 331).
- **Lean counterexample witnesses**: `Papers.arxiv_2505_16718.erratum_lines_300_313_326_int` and
  `Papers.arxiv_2505_16718.erratum_lines_326_330_int`
  (`Papers/arxiv_2505_16718/DOrthogonalPolynomials.lean`).
- **Amended Lean theorems**:
  `Papers.arxiv_2505_16718.productionMatrix_momentMatrix_dOrthOneSeq`,
  `Papers.arxiv_2505_16718.productionMatrix_momentMatrix_dOrthTwoSeq`, and
  `Papers.arxiv_2505_16718.productionMatrix_momentMatrix_dOrthThreeSeq`
  (`Papers/arxiv_2505_16718/DOrthogonalPolynomials.lean`).

---

### 3. Section 3 (`FCR.tex`, lines 320 and 334) — Riordan generating functions for $d = 2$ and $d = 3$ (`arXiv:2505.16718v1`)

- **Compiled source text**: When the polynomial coefficient array reduces to a proper Riordan array,
  line 320 ($d = 2$) prints the first component as
  $\frac{1 - (a - \alpha)x - (b - a\alpha)x^2}{1 + ax + bx^2 + cx^2}$, and line 334
  ($d = 3$) prints a quartic numerator ending in $-\gamma x^4$.
- **Note**: For $d = 2$ (under $\beta - \alpha = a$), the Riordan array is
  $\left(\frac{1 + (a - \alpha)x + (b - a\alpha - \gamma)x^2}{1 + ax + bx^2 + cx^3},
  \frac{x}{1 + ax + bx^2 + cx^3}\right)$ (cubic denominator $cx^3$, plus signs, and $-\gamma$ in the
  $x^2$ numerator coefficient). For $d = 3$ (under $\beta - \alpha = a$, $\rho - \beta = a$, and
  $\beta(\rho - \beta) - \gamma + \sigma = b$), the numerator of $g(x)$ is the cubic
  $1 + (a - \alpha)x + (b - a\alpha - \gamma)x^2 + (c - b\alpha - a\gamma - \tau)x^3$ over
  $1 + ax + bx^2 + cx^3 + dx^4$.
- **Lean counterexample witnesses**: `Papers.arxiv_2505_16718.erratum_line_320_int` and
  `Papers.arxiv_2505_16718.erratum_line_334_int`
  (`Papers/arxiv_2505_16718/DOrthogonalPolynomials.lean`).
- **Amended Lean theorems**:
  `Papers.arxiv_2505_16718.polyCoeffMatrix_dOrthTwoSeq_eq_riordan_of_sub_eq` and
  `Papers.arxiv_2505_16718.polyCoeffMatrix_dOrthThreeSeq_eq_riordan`
  (`Papers/arxiv_2505_16718/DOrthogonalPolynomials.lean`).

---

### 4. Section 6 (`FCR.tex`, line 621) — Exponent in prose before Proposition 17 (`arXiv:2505.16718v1`)

- **Compiled source text**: Line 621 writes $\left(\frac{1}{1+x}, \frac{x}{(1+x)^{r+1}}\right)^{-1}$
  for the Riordan array whose product on the right by $\mathbf{B}^T$ gives the Fuss-Catalan matrix,
  whereas line 622 and Proposition 17 (line 623) use the exponent $r$:
  $\left(\frac{1}{1+x}, \frac{x}{(1+x)^r}\right)^{-1} = (g_r(x), x g_r(x)^r)$.
- **Note**: At $r = 3$, multiplying $\left(\frac{1}{1+x}, \frac{x}{(1+x)^4}\right)^{-1}$ on
  the right by $\mathbf{B}^T$ yields $(2, 0)$-entry $4$, whereas the ternary Fuss-Catalan matrix
  has $(2, 0)$-entry $3$ (both $(1, 0)$-entries equal $1$).
- **Lean counterexample witness**:
  `Papers.arxiv_2505_16718.mulPascalTranspose_preFussCatalanRiordan_four_ne_three`
  (`Papers/arxiv_2505_16718/FussCatalanMatrices.lean`).
- **Amended Lean theorems**: `Papers.arxiv_2505_16718.mulPascalTranspose_preFussCatalanRiordan`
  and `Papers.arxiv_2505_16718.mulPascalTranspose_inv_invPreFussCatalanRiordan`
  (`Papers/arxiv_2505_16718/FussCatalanMatrices.lean`).

---

### 5. Section 9 (`FCR.tex`, line 1205) — $(3, 0)$-entry of the $s$-parameterized Catalan matrix (`arXiv:2505.16718v1`)

- **Compiled source text**: In the displayed $4 \times 4$ leading submatrix of the $s$-parameterized
  Fuss-Catalan matrix at $r = 2$ (line 1205), row $3$ is printed as
  `5s^2 & 5s^3 + 9s^2 & 5s^3 + 18s^2 + 5s & 5s^3 + 27s^2 + 15s + 1`.
- **Note**: By the defining sum on line 1198, entry $(3, 0)$ ($j = 0$ term for $n = 3, r = 2$)
  is $\frac{1}{4}\binom{6}{3} s^3 = 5s^3$ rather than $5s^2$ (matching the leading $5s^3$ term in
  columns $1, 2, 3$ of row $3$). At $s = 2$, entry $(3, 0)$ is $40 \neq 20$.
- **Lean counterexample witness**:
  `Papers.arxiv_2505_16718.paramFussCatalanMatrix_two_three_zero_ne_sq`
  (`Papers/arxiv_2505_16718/FurtherDirections.lean`).
- **Amended Lean theorem**: `Papers.arxiv_2505_16718.paramFussCatalanMatrix_two_table`
  (`Papers/arxiv_2505_16718/FurtherDirections.lean`).

---

### 6. Section 9, Example 19 (`FCR.tex`, lines 1236–1237) — Downshift argument and quadratic discriminant sign (`arXiv:2505.16718v1`)

- **Compiled source text**: Starting from $D = \left(\frac{1}{1+x^3}, \frac{x}{1+x^3}\right)^{-1} =
  (t(x^3), x t(x^3))$, line 1236 writes the downshifted right-binomial product as
  $(t(x^3), x(1 + t(x^3)))$ (missing the factor $x$ before $t(x^3)$), and line 1237 prints the
  second component of its inverse as $\frac{2x^2}{1 + 3x - \sqrt{1 + 2x + 3x^2}}$.
- **Note**: Because $D$ has multiplier $f(x) = x t(x^3)$, Proposition 18 (line 1214) yields
  $(g(x), x(1 + f(x))) = (t(x^3), x(1 + x t(x^3)))$ (with $[x^1] = 1$, whereas $x(1 + t(x^3))$ has
  $[x^1] = 2$). Moreover, the quadratic discriminant of the inverse is $1 + 2x - 3x^2$ (as printed
  in the first component on line 1237 and on line 1240), rather than $1 + 2x + 3x^2$.
- **Lean counterexample witnesses**: `Papers.arxiv_2505_16718.erratum_line_1236_int`
  (`Papers/arxiv_2505_16718/FurtherDirections.lean`) and
  `Papers.arxiv_2505_16718.erratum_line_1237_rat`
  (`Papers/arxiv_2505_16718/CubicHankelEx16.lean`).
- **Amended Lean theorems**: `Papers.arxiv_2505_16718.ex16RightBinom_eq_mul` and
  `Papers.arxiv_2505_16718.ex16RightBinom_inv_components`
  (`Papers/arxiv_2505_16718/FurtherDirections.lean`), and
  `Papers.arxiv_2505_16718.ex16InvFSeries_mul_radical_sub`
  (`Papers/arxiv_2505_16718/CubicHankelEx16.lean`).

---

### 7. Section 9, Example 20 (`FCR.tex`, line 1259) — First component inside the Riordan inverse (`arXiv:2505.16718v1`)

- **Compiled source text**: Line 1259 writes the right-binomial-downshifted Riordan array of
  Example 20 as
  $\left(\frac{x}{1+x+x^2+x^3}, \frac{x}{1+x+x^2+x^3}\right)^{-1} \cdot \left(1, \frac{x}{1+x^2}\right)$.
- **Note**: A formal power series pair $(g(x), f(x))$ belongs to the Riordan group only when
  $[x^0]g(x)$ is a unit; $\frac{x}{1+x+x^2+x^3}$ has constant term $0$. As introduced on line 1246,
  the intended left factor has numerator $1$ in its first component:
  $\left(\frac{1}{1+x+x^2+x^3}, \frac{x}{1+x+x^2+x^3}\right)^{-1} \cdot \left(1, \frac{x}{1+x^2}\right)$.
- **Lean counterexample witness**:
  `Papers.arxiv_2505_16718.ex17_typo_first_component_not_isUnit`
  (`Papers/arxiv_2505_16718/FurtherDirections.lean`).
- **Amended Lean theorem**: `Papers.arxiv_2505_16718.ex17RightBinom_eq_mul`
  (`Papers/arxiv_2505_16718/FurtherDirections.lean`).

---

### 8. Numerical Table and TikZ Label Slips (`FCR.tex`, lines 547, 754–755, and 1165–1166) (`arXiv:2505.16718v1`)

- **Section 6, line 547** ($r = 4$ Fuss-Catalan matrix, row $6$, columns $2$–$3$): printed as
  `7752` and `32890` instead of $\frac{3}{27}\binom{27}{6} = 32890$ and
  $\frac{4}{28}\binom{28}{6} = 53820$. Witnessed in
  `Papers.arxiv_2505_16718.erratum_lines_547_754_int` and repaired in
  `Papers.arxiv_2505_16718.ternary_and_quaternary_matrix_tables`
  (`Papers/arxiv_2505_16718/FussCatalanMatrices.lean`).
- **Section 7, lines 754–755** ($r = 4$ pre-Fuss-Catalan array, column $1$, rows $3$–$4$): printed
  as `10` and `20` instead of $\frac{5}{11}\binom{12}{2} = 30$ and $\frac{5}{14}\binom{16}{3} = 200$
  (compare the $7 \times 7$ $r = 4$ moment table on lines 409–410, which prints `30` and `200`).
  Witnessed in `Papers.arxiv_2505_16718.erratum_lines_547_754_int` and repaired in
  `Papers.arxiv_2505_16718.preFussCatalanRiordan_leadPrincipal_tables`
  (`Papers/arxiv_2505_16718/FussCatalanMatrices.lean`).
- **Section 8, Figure 2 (lines 1165–1166)**: two stray TikZ `\node` commands place duplicate `1`
  labels near $(1, 1)$ and $(2, 2)$ alongside the vertex path counts `2` and `12` at lines 1176 and
  1182. Witnessed in `Papers.arxiv_2505_16718.erratum_lines_1165_1166_card` and repaired in
  `Papers.arxiv_2505_16718.ternary_fcPath_table`
  (`Papers/arxiv_2505_16718/FussCatalanPaths.lean`).

---

### 9. Section 2, Theorem 8 (`FCR.tex`, lines 236–240) — Explicit `IsUnit (M 0 0)` hypothesis for proper Riordan arrays (`arXiv:2505.16718v1`)

- **Compiled source text**: Theorem 8 states that a lower-triangular array
  $(t_{n,k})_{0 \le n,k \le \infty}$ is a Riordan array if and only if there exists an array
  $A = (a_{i,j})_{i,j \in \mathbb{N}_0}$ with $a_{0,0} \ne 0$ and a sequence
  $(\rho_j)_{j \in \mathbb{N}_0}$ satisfying the Merlini–He matrix recurrence.
- **Note**: Because the recurrence only constrains entries $t_{n+1, k+1}$ with $n, k \ge 0$, the
  zero matrix $M = 0$ satisfies the recurrence for any $(A, \rho)$, yet is not a proper Riordan
  array (whose definition requires $g_0 = t_{0,0}$ to be a unit). In the formalization over an
  arbitrary commutative ring $R$, this implicit proper-Riordan convention is stated explicitly as
  the hypothesis `IsUnit (M 0 0)` (together with `IsUnit (A 0 0)` in place of $a_{0,0} \ne 0$).
- **Lean theorems**: `Papers.arxiv_2505_16718.exists_riordanArray_iff_hasMatrixRecurrence` and
  `Papers.arxiv_2505_16718.riordanArray_hasMatrixRecurrence_iff`
  (`Papers/arxiv_2505_16718/AlmostRiordanAndMerliniHe.lean`).

## Source & Attribution

- **Title**: *$d$-orthogonal polynomials, Fuss-Catalan matrices and lattice paths*
- **Author / Creator**: Paul Barry
- **Source**: <https://arxiv.org/abs/2505.16718> (`arXiv:2505.16718v1`, 2025-05-22)
- **Copyright**: Copyright © 2025 Paul Barry (retained by the original author under the license below).
- **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical
  summary at <https://creativecommons.org/licenses/by/4.0/> and full legal code at
  <https://creativecommons.org/licenses/by/4.0/legalcode>.
- **Disclaimer of Warranties**: The original work is provided without warranties of any kind, as
  set forth in Section 5 of the CC BY 4.0 license
  (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation / Modification Notice**: The Lean 4 source files in `Papers/arxiv_2505_16718/`, the
  umbrella module `Papers/arxiv_2505_16718.lean`, and this `README.md` constitute an AI-generated
  formalization adapted and translated into Lean 4 from `arXiv:2505.16718v1`.
- **Non-Endorsement Notice**: Nothing in this formalization implies any endorsement, sponsorship,
  or approval by Paul Barry or any affiliated institution.
