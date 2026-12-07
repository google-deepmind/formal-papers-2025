# Formalization of *Homogeneity* (`arXiv:2509.25227v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records compiled mathematical statement discrepancies encountered while formalizing
Martin Himmel, *Homogeneity* (`arXiv:2509.25227v2`, `Homogeneity.tex`)
under standard Lean axioms. For each item below, the formalization includes both a concrete
counterexample to the literal display formula under the paper's standing hypotheses and the
corresponding amended theorem.

1. **Chebyshev polynomial argument for $\cos(tx)$ (`Homogeneity.tex`, Section 2.6, line 1049)**
   - *Source statement*: For integer $t \in \mathbb{N}_0$ and $T_t(x) = \cos(t \arccos x)$, the
     display on line 1049 writes $\cos(tx) = T_t(x)$.
   - *Discrepancy*: At $t = 1$ and $x = 0$, $\cos(1 \cdot 0) = 1 \neq 0 = T_1(0)$
     (`Papers.arxiv_2509_25227.cos_mul_ne_chebyshev_T_self` in `ExamplesAndMeans.lean`).
   - *Repair*: Evaluating $T_t$ at $\cos x$ gives the classical identity
     $\cos(tx) = T_t(\cos x)$ and $\textsc{m}_{\cos}(x, t) = T_t(\cos x) / \cos x$ for
     $\cos x \neq 0$ (`cos_int_mul_eq_chebyshev_T`, `cos_nat_mul_eq_chebyshev_T`,
     `mulHom_cos_int_eq_chebyshev_T`, and `mulHom_cos_nat_eq_chebyshev_T`).

2. **Additive homogeneity of the harmonic mean (`Homogeneity.tex`, Section 3.2 line 1126 and Section 3.4 line 1176)**
   - *Source statements*: For $H(x, y) = \frac{2xy}{x+y}$ and $x, y, t > 0$, line 1126 writes
     $\textsc{a}_H(x, y, t) = \frac{t[(x-y)^2 + t(x+y)]}{(x+y+2t)(x+y)}$ and line 1176 writes
     $\textsc{a}_H(x, y, t) = \frac{t(x^2+y^2) + t^2(x+y)}{(x+y+2t)(x+y)}$.
   - *Discrepancy*: At $x = y = t = 1 > 0$, $\textsc{a}_H(1, 1, 1) = H(2, 2) - H(1, 1) = 1$
     (matching the diagonal formula $\textsc{a}_H(x, x, t) = t$ on line 1185), whereas line 1126
     gives $1/4$ and line 1176 gives $1/2$
     (`bivarAddHom_harmonicMean_line1126_counterexample` and
     `bivarAddHom_harmonicMean_line1176_counterexample` in `ExamplesAndMeans.lean`).
   - *Repair*: Retaining the factor of $2$ from $A(x, y) = (x + y)/2$ yields
     $\textsc{a}_H(x, y, t) = \frac{2t(x^2 + y^2) + 2t^2(x + y)}{(x + y + 2t)(x + y)}
     = \frac{t[(x - y)^2 + (x + y)(x + y + 2t)]}{(x + y + 2t)(x + y)}
     = t + \frac{t(x - y)^2}{(x + y + 2t)(x + y)}$
     (`bivarAddHom_harmonicMean`, `bivarAddHom_harmonicMean_disparity`, and
     `bivarAddHom_harmonicMean_eq_add_sq_sub`).

3. **Multiplicative homogeneity of $\max$ and rescaled internality inequality (`Homogeneity.tex`, Section 4, lines 1234 and 1252–1253)**
   - *Source statements*: Line 1234 writes
     $\textsc{m}_{\max}(x, y, t) = \frac{t(x+y) + |t||x-y|}{x + y - |x - y|}$, and lines 1252–1253
     pass from $\min(tx, ty) \le M(tx, ty) \le \max(tx, ty)$ to
     $\frac{\textsc{m}_{\min}(x,y,t)}{\min(x,y)} \le \frac{\textsc{m}_M(x,y,t)}{M(x,y)} \le
     \frac{\textsc{m}_{\max}(x,y,t)}{\max(x,y)}$.
   - *Discrepancy*: At $x = 1, y = 3, t = 1 > 0$, $\textsc{m}_{\max}(1, 3, 1) = 1$, whereas
     line 1234 evaluates to $6 / 2 = 3$ (`bivarMulHom_max_line1234_counterexample`); and for the
     arithmetic mean $M = A$ on $(0, +\infty)$, lines 1252–1253 evaluate to
     $1 \le 1/2 \le 1/3$ (`internalMean_div_bounds_counterexample` in `ExamplesAndMeans.lean`),
     because $M(tx, ty) = \textsc{m}_M(x, y, t) \cdot M(x, y)$ rather than
     $\textsc{m}_M(x, y, t) / M(x, y)$.
   - *Repair*: Using $2 \max(x, y) = x + y + |x - y|$ in the denominator gives `bivarMulHom_max`
     (matching the piecewise display on lines 1236–1239, `bivarMulHom_max_ite`), and multiplying by
     $\min(x, y)$, $M(x, y)$, and $\max(x, y)$ gives `IsInternalMean.bivarMulHom_mul_bounds`.

4. **Scale-invariance across $0$ when $0 \in I$ and $0 \notin T$ (`Homogeneity.tex`, Section 1.4.4 Remark 11(3) line 687 and Section 6 Remarks 14 & 16 lines 1768–1779, 1823–1834)**
   - *Source statements*: For non-empty real intervals $I, T$ with $T \cdot I \subset I$, Remark 14
     concludes from $\textsc{m}_f = \textsc{m}_g$ on $I \times T$ ($f, g : I \to (0, +\infty)$)
     that $f = c g$ on $I$ for some $c > 0$, and Remark 16 (analogously Remark 11(3)) concludes
     from $\textsc{l}_f = \textsc{l}_g$ on $I \times T$ that $f = c + g$ on $I$ for some
     $c \in \mathbb{R}$, by arguing that a $0$-homogeneous function $h(tx) = h(x)$ on $I$ is
     constant.
   - *Discrepancy*: On the open intervals $I = (-1, 1)$ and $T = (0, 1)$, $T$ is a multiplicative
     semigroup satisfying $T \cdot I = (-1, 1) \subset I$, yet positive scalings preserve
     $(-1, 0)$, $\{0\}$, and $(0, 1)$ separately. Taking $f = 1 + \mathbf{1}_{(0,1)}$ and $g = 1$
     gives $\textsc{m}_f = \textsc{m}_g = 1$ on $I \times T$ without $f = c g$
     (`mulHom_eq_not_proportional_counterexample` in `EqualityAndCauchy.lean`), and taking
     $f = \mathbf{1}_{(0,1)}$ and $g = 0$ gives $\textsc{l}_f = \textsc{l}_g = 0$ (and dual
     multiplicativity $\textsc{l}_{fg} = \textsc{l}_f \bar{\textsc{l}}_g$) on $I \times T$ without
     $f = c + g$ or $f = c g$ (`logHom_eq_not_add_const_counterexample` and
     `logHom_dualMul_counterexample`; see also `mulHom_cleared_add_counterexample` and
     `mulHom_add_eq_mul_counterexample` in `AlgebraicProperties.lean`).
   - *Repair*: Adding either the domain condition $0 \notin I \lor 0 \in T$ (`eq_mul_of_mulHom_eq`,
     `eq_add_const_of_logHom_eq`, `logHom_dualMul_iff`) or continuity of $f / g$ (respectively
     $f - g$) at $0 \in I$ (`eq_mul_of_mulHom_eq_of_continuousWithinAt_zero`,
     `eq_add_const_of_logHom_eq_of_continuousWithinAt_zero`) restores constancy across $I$.

5. **Exponential-logarithmic conjugate of $f(x) = a^x$ (`Homogeneity.tex`, Section 9.4, lines 2391–2397)**
   - *Source statements*: For $f(x) = a^x$ ($a > 0$) and $g := \exp \circ f \circ \log$ on
     $(0, +\infty)$, lines 2391–2397 write $g(u) = e^{a^{\log u}} = u^{\log a}$,
     $g_{me}(u) = \sqrt{e^{u + 1/u}}$, and $g_{mo}(u) = \sqrt{e^{u - 1/u}}$.
   - *Discrepancy*: Since $a^{\log u} = u^{\log a}$, applying the outer exponential yields
     $g(u) = \exp(u^{\log a})$ rather than $u^{\log a}$, and the displayed $g_{me}, g_{mo}$
     formulas hold specifically at base $a = e$. At $a = 1, u = 2 > 0$,
     $g(2) = e \neq 1 = 2^{\log 1}$, $g_{me}(2) = e \neq \sqrt{e^{5/2}}$, and
     $g_{mo}(2) = 1 \neq \sqrt{e^{3/2}}$ (`expLogConj_const_rpow_ne_rpow_log`,
     `mulEvenPart_expLogConj_const_rpow_ne`, and `mulOddPart_expLogConj_const_rpow_ne` in
     `DecompositionAndWeights.lean`).
   - *Repair*: For general $a > 0$ and $u > 0$, $g(u) = \exp(u^{\log a})$,
     $g_{me}(u) = \sqrt{\exp(u^{\log a} + u^{-\log a})}$, and
     $g_{mo}(u) = \sqrt{\exp(u^{\log a} - u^{-\log a})}$ (`expLogConj_const_rpow`,
     `mulEvenPart_expLogConj_const_rpow`, `mulOddPart_expLogConj_const_rpow`), specializing at
     $a = e$ to $g(u) = e^u$ and $\sqrt{e^{u \pm 1/u}}$ (`expLogConj_exp`,
     `mulEvenPart_expLogConj_exp`, `mulOddPart_expLogConj_exp`).

6. **Shift relation between exponential beta-type weight and harmonic mean weight (`Homogeneity.tex`, Section 11, lines 2513–2516)**
   - *Source statement*: For an exponential generator $f$, where $\lambda_f(x, y) = \frac{1 - y}{x - y}$
     ($x \neq y$), line 2515 states $\lambda_f(x, y) = \lambda_f(x + 1 - 2y, 1 - y)$ as a relation
     with the harmonic mean weight $\lambda_H(u, v) = \frac{v}{u + v}$.
   - *Discrepancy*: At $f = \exp$ and $(x, y) = (3, 0)$ (so $x + 1 - 2y = 4 > 0$, $1 - y = 1 > 0$,
     and $4 \neq 1$), $\lambda_f(3, 0) = 1/3$, whereas $\lambda_f(4, 1) = 0$ and
     $\lambda_H(4, 1) = 1/5$ (`meanWeight_betaType_exp_shift_self_ne` and
     `meanWeight_betaType_exp_shift_harmonic_ne` in `DecompositionAndWeights.lean`).
   - *Repair*: Solving $v = 1 - y$ and $u + v = x - y$ gives $u = (x - y) - (1 - y) = x - 1$, so
     $\lambda_f(x, y) = \frac{1 - y}{(x - 1) + (1 - y)} = \lambda_H(x - 1, 1 - y)$ for $x \neq y$
     (with $x + y \neq 2$ so $(x - 1, 1 - y)$ lies off the diagonal of `harmonicMean`; see
     `meanWeight_betaType_eq_harmonic_rational_shifted` and
     `meanWeight_betaType_eq_meanWeight_harmonicMean_shifted`).

### Additional Minor Typographical Notes

- **Section 1.4.3, Remark 10(2) (`Homogeneity.tex`, lines 575–582)**: In the proof that $\textsc{m}$
  is homogeneous of order $q$ only for $\lambda = 1$, $\lambda^{-q} = 1$ for real $\lambda \neq 0$
  forces $\lambda = 1$ when $\lambda > 0$ (`mulHom_smul_eq_rpow_mul_iff`) or when $q$ is an odd
  integer such as $q = 1$ (`mulHom_smul_eq_mul_iff`), whereas even integer exponents such as $q = 2$
  also admit $\lambda = -1$.
- **Section 1.4.3, Remark 10(4) proof (`Homogeneity.tex`, lines 613 and 658–667)**: The operator
  symbol $\textsc{e}$ is printed in place of $\textsc{m}$ while evaluating $\textsc{m}_{f+g}$,
  $\textsc{m}_f$, and $\textsc{m}_g$ at $(x, t)$.
- **Section 2.2, Remark 12 (`Homogeneity.tex`, line 866)**: The second display prints
  $\textsc{l}_{id}(x, t) = \frac{f(tx)}{f(x)} = t$ in place of
  $\textsc{m}_{id}(x, t) = \frac{f(tx)}{f(x)} = t$ (`mulHom_id` in `ExamplesAndMeans.lean`).
- **Section 5, Theorem 4 (`Homogeneity.tex`, line 1576)**: Writing $f(x) = C e^{kx}$ with
  $C, k \in \mathbb{R}$ omits the sign constraint $C > 0$ forced by $f : I \to (0, +\infty)$
  (`expHom_indep_x_iff_exp_linear` in `SingleVariable.lean`).
- **Decomposition section (`Homogeneity.tex`, lines 2288–2300 and line 2397)**: Transitional
  displays between equations (2279) and (2306) print $\cot$, $\cdot$, and $+$ in place of $+$ and
  $\cdot$ (`expLogConj_eq_sqrt_exp_add_mul_sqrt_exp_sub`), and line 2397 prints $g_{me}(u)$ in
  place of $g_{mo}(u)$ for the multiplicative odd part.

## Source & Attribution

- **Title**: *Homogeneity*
- **Author(s)**: Martin Himmel
- **Copyright**: Copyright © 2025 Martin Himmel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.25227 (`arXiv:2509.25227v2`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the definitions, remarks, examples, propositions, and theorems of Martin
Himmel, *Homogeneity* (`arXiv:2509.25227v2`, compiled from
`Homogeneity.tex`) inside `namespace Papers.arxiv_2509_25227`.

All declarations are verified under standard Lean axioms, with several minor display-formula and
boundary discrepancies in the preprint (such as scale-invariance across $0$ when $0 \in I$ and
$0 \notin T$) documented with both explicit counterexamples and amended theorems in
`## Formalization Notes`.

## Module Map

- `Papers/arxiv_2509_25227.lean`: top-level umbrella module re-exporting all modules below.
- `Papers/arxiv_2509_25227/Defs.lean`: Section 1–1.3 core definitions (`IsHomogeneousOn`,
  `IsTranslativeOn`, `IsMulHomogeneousWith`, `IsAddHomogeneousWith`, `IsExpHomogeneousWith`,
  `IsLogHomogeneousWith`, `addHom`, `mulHom`, `expHom`, `logHom`, dual homogeneity functions,
  `expLogConj`, bivariable homogeneity operators, classical means, `IsInternalMean`, Cauchy
  functional equations, $k$-variable Cauchy quotients, additive/multiplicative even and odd parts,
  `meanWeight`, `betaType`), exponential-logarithmic conjugation equivalences, symmetry
  characterizations, and interval shift/scale constancy lemmas.
- `Papers/arxiv_2509_25227/AlgebraicProperties.lean`: Section 1.4 algebraic properties of
  homogeneity functionals (Remarks 6–11: linearity of `addHom` and `logHom`, dual multiplicativity
  characterizations, multiplicativity and additivity obstructions of `expHom` and `mulHom`,
  Möbius-transform characterization of exponential `mulHom`, and Section 1.4.5 generator
  inversion).
- `Papers/arxiv_2509_25227/ExamplesAndMeans.lean`: Section 2 homogeneity functions of linear,
  power, identity (Remark 12), exponential, logarithmic, sine, and cosine generators (including
  Chebyshev polynomial identities via `Polynomial.Chebyshev.T`), Section 3 bivariable homogeneity
  of the harmonic mean, and Section 4 homogeneity of `min`, `max`, and positive internal means.
- `Papers/arxiv_2509_25227/SingleVariable.lean`: Section 5 Theorems 1–5 characterizing
  differentiable and continuous generators whose multiplicative, additive, exponential, or
  logarithmic homogeneity function is independent of $x$ or $t$ (power laws, affine functions,
  exponentials, logarithms, and constants).
- `Papers/arxiv_2509_25227/SingleVariableCauchy.lean`: Section 5 Remark 13 regularity-free
  reductions of single-variable homogeneity functions (and Pexider equations) to constancy and
  normalized solutions of the four classical Cauchy functional equations, together with classical
  homogeneity/translativity bridges and non-degenerate witnesses.
- `Papers/arxiv_2509_25227/EqualityAndCauchy.lean`: Section 6 equality problem for homogeneity
  functions (Remarks 14–17), Section 7 characterizations of the four Cauchy equations via
  homogeneity functions (Remarks 18–21), and Section 8 scaling and translation identities for
  $k$-variable Cauchy quotients (`addCauchyQuotient`, `mulCauchyQuotient`, `expCauchyQuotient`,
  `logCauchyQuotient`).
- `Papers/arxiv_2509_25227/DecompositionAndWeights.lean`: additive and multiplicative even/odd
  decompositions and uniqueness, Section 9 classical parity and conjugate examples, and
  Sections 10–11 linear-space mean weight reconstructions, $k$-variable slice weights (Remark 22),
  three-variable conditional-diagonality counterexample (Remark 23), and beta-type, harmonic, and
  exponential mean weights.
