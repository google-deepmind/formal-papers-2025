# Formalization of *New Type Degenerate Simsek Numbers and Related Aspects* (`arXiv:2508.11720v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Lahcen Oussi, *"New type degenerate Simsek numbers and related aspects"* (`arXiv:2508.11720v2`). Every definition, explicit expansion, generating function, recurrence relation, differential and integral identity, Boyadzhiev series transformation, numerical table, and parameter curve in the paper is formalized and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following discrepancies were identified when formalizing Lahcen Oussi, *"New type degenerate Simsek numbers and related aspects"* (`arXiv:2508.11720v2`, source file `New_type__Simsek-Numbers_Arxiv.tex`). Each item below includes a compiling Lean 4 counterexample refuting the un-amended formula under the paper's hypotheses together with a formal proof of the corrected statement.

### 1. Index Typo in the Expansion via New-Type Degenerate Stirling Numbers $S_2^*$

- **Source location**: `arXiv:2508.11720v2`, Section 2 (`New_type__Simsek-Numbers_Arxiv.tex`, lines 301–314, label `\label{ntsnntsn}`).
- **Note**: The displayed theorem states
  $$y_{1, \alpha}^*(n, k; \lambda) = \frac{1}{k!} \sum_{j=0}^{k} \binom{k}{j} j!\, \lambda^j (\lambda + 1)_{k - j, \alpha}\, S_2^*\!\left(n, k \;\middle|\; \frac{\alpha}{\lambda}\right),$$
  writing the fixed outer index $k$ as the second argument of $S_2^*$ instead of the summation index $j$ (as used in the penultimate line of the proof on line 311, where $\lambda^j$ is also printed twice around $j!$), and omitting the non-vanishing hypothesis $\lambda \neq 0$ required for $\alpha / \lambda$.
- **Counterexample**: `Papers.arxiv_2508_11720.not_forall_degSimsek_eq_sum_degStirlingSecondStar_right` in [`Numbers.lean`](Papers/arxiv_2508_11720/Numbers.lean) refutes the un-repaired $k$-indexed formula at $(n, k, \alpha, \lambda) = (0, 1, 1, 1) \in \mathbb{N}^2 \times \mathbb{Q}^2$, where the left-hand side equals $y_{1, 1}^*(0, 1; 1) = 2$ while the right-hand side equals $0$ (since $S_2^*(0, 1 \mid 1) = 0$).
- **Formalized statement**: `Papers.arxiv_2508_11720.degSimsek_eq_sum_degStirlingSecondStar` in [`Numbers.lean`](Papers/arxiv_2508_11720/Numbers.lean) proves the corrected $j$-indexed identity
  $$y_{1, \alpha}^*(n, k; \lambda) = \frac{1}{k!} \sum_{j=0}^{k} \binom{k}{j} j!\, \lambda^j (\lambda + 1)_{k - j, \alpha}\, S_2^*\!\left(n, j \;\middle|\; \frac{\alpha}{\lambda}\right)$$
  over every field $K$ of characteristic zero for all $\lambda \neq 0$.

### 2. Missing $(1 + \alpha)$ Denominator and Parameter Shift in the Apostol–Euler Integral Formula

- **Source location**: `arXiv:2508.11720v2`, Section 2 (`New_type__Simsek-Numbers_Arxiv.tex`, lines 483–497, label `\label{integphi}`).
- **Note**: Integrating $e_\alpha^{\lambda e^t + 1}(y) = (1 + \alpha y)^{(\lambda e^t + 1)/\alpha}$ with respect to $y$ increases the exponent by $1$, so
  $$\int_0^x e_\alpha^{\lambda e^t + 1}(y)\,dy = \frac{1}{\lambda e^t + 1 + \alpha}\Bigl((1 + \alpha x) e_\alpha^{\lambda e^t + 1}(x) - 1\Bigr)$$
  rather than $\frac{1}{\lambda e^t + 1}\bigl((1 + \alpha x) e_\alpha^{\lambda e^t + 1}(x) - 1\bigr)$ (line 486). Factoring out $1 + \alpha$ gives $\frac{1}{1 + \alpha} \cdot \frac{1}{\frac{\lambda}{1 + \alpha} e^t + 1}$, so the Apostol–Euler parameter becomes $\frac{\lambda}{1 + \alpha}$ instead of $\lambda$ and both right-hand terms acquire an extra factor of $(1 + \alpha)^{-1}$ (under $1 + \alpha \neq 0$ and $\lambda + 1 + \alpha \neq 0$).
- **Counterexample**: `Papers.arxiv_2508_11720.not_forall_integral_tsum_degSimsek_unrepaired` in [`GeneratingTransform.lean`](Papers/arxiv_2508_11720/GeneratingTransform.lean) refutes the un-amended formula on the convergent series $\sum_{k=0}^{\infty} y_{1, \alpha}^*(n, k; \lambda) y^k$ at $(n, \alpha, \lambda, x) = (1, 1, 1, 1/2)$, where the true integral equals $\frac{9}{8}\log(3/2) - \frac{19}{72}$ whereas the un-repaired expression equals $\frac{27}{16}\log(3/2) - \frac{19}{32}$.
- **Amended statements**: `Papers.arxiv_2508_11720.integral_realDegSimsekPolyFun` and `Papers.arxiv_2508_11720.integral_tsum_degSimsek_mul_pow_real` in [`GeneratingTransform.lean`](Papers/arxiv_2508_11720/GeneratingTransform.lean) establish the corrected integral formula for all $n \in \mathbb{N}$:
  $$\int_0^x \phi_n^*(y \mid \alpha, \lambda)\,dy = \frac{1 + \alpha x}{2(1 + \alpha)} \sum_{\ell=0}^{n} \binom{n}{\ell} \mathfrak{E}_{n - \ell}\!\left(\frac{\lambda}{1 + \alpha}\right) \phi_\ell^*(x \mid \alpha, \lambda) - \frac{1}{2(1 + \alpha)} \mathfrak{E}_n\!\left(\frac{\lambda}{1 + \alpha}\right).$$

### 3. Denominator Typo in the Intermediate Higher-Derivative Formula for $e_\alpha^{\lambda e^t + 1}(x)$

- **Source location**: `arXiv:2508.11720v2`, Section 2 (`New_type__Simsek-Numbers_Arxiv.tex`, lines 507–510, proof of the Boyadzhiev transformation, label `\label{kderiv}`).
- **Note**: The intermediate display writes
  $$\left(\frac{d}{dx}\right)^k e_\alpha^{\lambda e^t + 1}(x) = \frac{(\lambda e^t + 1)_{k, \alpha}}{(1 + \alpha x)_{k, \alpha}} e_\alpha^{\lambda e^t + 1}(x)$$
  with a degenerate falling factorial $(1 + \alpha x)_{k, \alpha}$ in the denominator, whereas repeated differentiation of $(1 + \alpha x)^{c / \alpha}$ yields the ordinary power $(1 + \alpha x)^k$ in the denominator (as used on line 513 and in the final theorem statement on line 504).
- **Counterexample**: `Papers.arxiv_2508_11720.not_forall_iteratedDeriv_degenerateExp_unrepaired` in [`GeneratingTransform.lean`](Papers/arxiv_2508_11720/GeneratingTransform.lean) refutes the $(1 + \alpha x)_{k, \alpha}$ denominator at $(k, \alpha, c, x) = (2, 1, 2, 1)$, where the true second derivative of $e_1^2(x) = (1 + x)^2$ at $x = 1$ equals $2$, while $\frac{(2)_{2, 1}}{(2)_{2, 1}} \cdot 4 = 4$.
- **Amended statements**: `Papers.arxiv_2508_11720.iteratedDeriv_degenerateExp_right` and `Papers.arxiv_2508_11720.iteratedDeriv_realDegSimsekPolyFun` in [`GeneratingTransform.lean`](Papers/arxiv_2508_11720/GeneratingTransform.lean) establish the exact $(1 + \alpha x)^k$ denominator identities.

### 4. Unsigned vs. Signed Stirling Numbers of the First Kind in Tables 1–3 and Figures 1–2

- **Source location**: `arXiv:2508.11720v2`, Subsection 2.1 (`New_type__Simsek-Numbers_Arxiv.tex`, lines 532–746, Tables `\label{tab:alphafree_lambda1}`, `\label{tab:alpha1_lambda1}` and Figures `\label{fig:4comparison_panel}`).
- **Note**: Throughout Section 1 and Section 2, $S_1(k, l)$ denotes the signed Stirling numbers of the first kind $s(k, l)$ satisfying $(x)_k = \sum_{l=0}^k s(k, l) x^l$ (Eq. `\eqref{SNFK}`), so $y_{1, \alpha}^*(n, k; \lambda) = \frac{1}{k!} \sum_{l=0}^k \sum_{j=0}^l \binom{l}{j} \alpha^{k - l} s(k, l) \lambda^j j^n$ (Eq. `\eqref{expforntsn}`). However, all 75 entries of Tables 1–3 and all plotted curves in Figures 1–2 were computed using the unsigned Stirling numbers $\lvert s(k, l) \rvert = (-1)^{k - l} s(k, l)$, which equals `unsignedDegSimsek n k α lam = degSimsek n k (-α) lam` (`Papers.arxiv_2508_11720.unsignedDegSimsek_eq_degSimsek_neg`).
- **Counterexamples**:
  - `Papers.arxiv_2508_11720.not_forall_reportedTable1_eq_degSimsek`, `Papers.arxiv_2508_11720.not_forall_reportedTable2_eq_degSimsek`, and `Papers.arxiv_2508_11720.not_forall_reportedTable3_eq_degSimsek` in [`Tables.lean`](Papers/arxiv_2508_11720/Tables.lean) refute the reported tables at $(n, k, \alpha, \lambda) = (0, 2, 1, 1)$, where the tables report $3$ instead of $y_{1, 1}^*(0, 2; 1) = 1$.
  - `Papers.arxiv_2508_11720.fig1b_sign_discrepancy` and `Papers.arxiv_2508_11720.fig2b_sign_discrepancy` in [`Tables.lean`](Papers/arxiv_2508_11720/Tables.lean) exhibit concrete parameter points where $y_{1, \alpha}^*(n, k; \lambda)$ is strictly negative while the plotted unsigned curves are positive, including $y_{1, 3}^*(1, 3; 1) = -1 < 0$ (plotted as $11$), $y_{1, 3}^*(3, 3; 1) = -3 < 0$ (plotted as $27$), $y_{1, 1}^*(3, 5; 1) = -13 / 60 < 0$ (plotted as $909 / 20$), and $y_{1, 2}^*(3, 6; 1) = -17 / 5 < 0$ (plotted as $5159 / 15$).
- **Amended statements**: `Papers.arxiv_2508_11720.degSimsek_table1_entry`, `Papers.arxiv_2508_11720.degSimsek_table1_repaired_entry`, `Papers.arxiv_2508_11720.degSimsek_table2_entry`, `Papers.arxiv_2508_11720.degSimsek_table3_entry`, `Papers.arxiv_2508_11720.fig1_panel_curves_eq`, and `Papers.arxiv_2508_11720.fig2_panel_curves_eq` in [`Tables.lean`](Papers/arxiv_2508_11720/Tables.lean) establish the exact values of all 75 table entries and all 12 parameter curves under both the signed and unsigned definitions.

## Source & Attribution

- **Title**: *New type degenerate Simsek numbers and related aspects*
- **Author(s)**: Lahcen Oussi
- **Copyright**: Copyright © 2026 Lahcen Oussi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.11720 (`arXiv:2508.11720v2`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Generality**: Algebraic identities are formalized over arbitrary commutative $\mathbb{Q}$-algebras $R$ (and fields $K$ of characteristic zero where division by parameters such as $\alpha$, $\lambda$, or $1 + \alpha$ is required), while analytic generating series, differentiation, integration, and Boyadzhiev series transformations are proved over $\mathbb{R}$ and $\mathbb{C}$.
- **Statement Repairs & Counterexamples**: Four statement/computational discrepancies identified in `arXiv:2508.11720v2` are documented in `## Formalization Notes`, together with compiling counterexamples refuting the un-amended statements and full proofs of the corrected identities.

## Module Map

### Paper Modules (`Papers/arxiv_2508_11720/`)

- [`Papers/arxiv_2508_11720.lean`](Papers/arxiv_2508_11720/) (`Papers.arxiv_2508_11720`): top-level export module re-exporting all four paper modules.
- [`Numbers.lean`](Papers/arxiv_2508_11720/Numbers.lean) (`Papers.arxiv_2508_11720.Numbers`): definition of the new type degenerate Simsek numbers $y_{1, \alpha}^*(n, k; \lambda)$, formal and convergent real/complex exponential generating functions $F_k(t; \alpha, \lambda) = \frac{(\lambda e^t + 1)_{k, \alpha}}{k!}$, higher-order Bernoulli polynomial and number representations, degenerate Stirling inversion, expansions in terms of $S_{2, \alpha}$, classical Simsek numbers $y_1$, and Kim's new-type degenerate Stirling numbers $S_2^*$, and column and row recurrences.
- [`Generating.lean`](Papers/arxiv_2508_11720/Generating.lean) (`Papers.arxiv_2508_11720.Generating`): formal power series and closed-form real generating functions $\phi_n^*(x \mid \alpha, \lambda) = \sum_{k=0}^{\infty} y_{1, \alpha}^*(n, k; \lambda) x^k$, bivariate exponential generating function $\sum_{n=0}^{\infty} \phi_n^*(x \mid \alpha, \lambda) \frac{t^n}{n!} = e_\alpha^{\lambda e^t + 1}(x)$, reduction to $\phi_n^*\!\left(\frac{\log(1 + \alpha x)}{\alpha} \;\middle|\; 0, \lambda\right)$, recurrence formula for $\phi_{n+1}^*$, first-order differential equation, and Apostol–Euler differential relation.
- [`GeneratingTransform.lean`](Papers/arxiv_2508_11720/GeneratingTransform.lean) (`Papers.arxiv_2508_11720.GeneratingTransform`): denominator-free integral recurrence and repaired Apostol–Euler integral formula for $\int_0^x \phi_n^*(y \mid \alpha, \lambda)\,dy$, $k$-th derivative formulas for $e_\alpha^c(x)$ and $\phi_n^*(x \mid \alpha, \lambda)$, and formal and real-analytic Boyadzhiev power-series transformations.
- [`Tables.lean`](Papers/arxiv_2508_11720/Tables.lean) (`Papers.arxiv_2508_11720.Tables`): closed-form polynomial/exponential formulas for columns $k = 2, 3, 4, 5$ and row $n = 3$ ($0 \le k \le 6$), complete 25-entry formalization ($0 \le n, k \le 4$) of Tables 1–3, exact 7-point parameter curves for Figures 1–2, and sign-inversion theorems explaining the unsigned-Stirling convention used in the paper's numerical tables and plots.

### Reusable Library Prerequisites (`PaperLib/`)

- `PaperLib/Combinatorics/Enumerative/SimsekNumber.lean`: classical Simsek numbers $y_1(n, k; \lambda)$, column recurrence, Stirling inversion, and formal/real/complex exponential generating functions.
- `PaperLib/Combinatorics/Enumerative/DegenerateStirlingStar.lean`: H. K. Kim's new-type degenerate Stirling numbers of the second kind $S_2^*(n, k \mid \lambda)$, formal exponential generating series, and boundary/superdiagonal evaluations.
- `PaperLib/Combinatorics/Enumerative/BoyadzhievTransform.lean`: formal power-series and real/complex-analytic Boyadzhiev derivative transformation formulas.
- `PaperLib/NumberTheory/BernoulliPolynomial/HigherOrderBridge.lean`: higher-order Bernoulli polynomial falling-factorial representation $(x)_k = B_k^{(k+1)}(x + 1)$, Milne–Thomson order-increment recurrence, and Lagrange–Bürmann Stirling–Bernoulli closed form.

## Main Formalized Results

- **Definition & Exponential Generating Function**: `degSimsek`, `factorial_smul_degSimsekGenSeries`, `degSimsekGenSeries_eq`, `hasSum_degSimsek_div_factorial_real`, `hasSum_degSimsek_div_factorial_complex`, `realDegSimsekGenFun_eq_higherOrderBernoulli`, `complexDegSimsekGenFun_eq_higherOrderBernoulli`.
- **Stirling Inversion & Explicit Expansions**: `realDegSimsekGenFun_functional_eq`, `sum_deg_stirlingFirst_mul_pow_eq_sum_degSimsek`, `degSimsek_eq_sum`, `degSimsek_eq_sum_alt`, `degSimsek_eq_sum_higherOrderBernoulli`, `degSimsek_eq_sum_degenerateStirlingSecond_simsekNumber`, `degSimsek_eq_sum_degStirlingSecondStar`.
- **Recurrences**: `degSimsek_succ_right` (recurrence in $k$) and `degSimsek_succ_left` (recurrence in $n$).
- **Generating Functions $\phi_n^*$ & Differential/Integral Identities**: `degSimsekPolySeries_eq`, `hasSum_degSimsek_mul_pow_real`, `degSimsekPolySeries_egf`, `hasSum_degSimsekPolyFun_div_factorial_real`, `realDegSimsekPolyFun_eq_zero_deg_log_div`, `realDegSimsekPolyFun_succ`, `hasDerivAt_realDegSimsekPolyFun`, `sum_choose_apostolEulerNumber_mul_deriv_realDegSimsekPolyFun`, `integral_realDegSimsekPolyFun`, `integral_tsum_degSimsek_mul_pow_real`.
- **Higher Derivatives & Boyadzhiev Transformations**: `one_add_C_mul_X_pow_mul_iterate_derivative_degSimsekPolySeries`, `iteratedDeriv_realDegSimsekPolyFun`, `degSimsekPolySeries_boyadzhievTransform`, `hasSum_degSimsek_mul_poly_pow_real`, `hasSum_degSimsek_mul_fun_pow_real`, `hasSum_degSimsek_mul_fun_pow_real_sum`.
- **Tables, Parameter Curves & Non-Vacuity Witnesses**: `degSimsek_table1_entry`, `degSimsek_table1_repaired_entry`, `degSimsek_table2_entry`, `degSimsek_table3_entry`, `fig1_panel_curves_eq`, `fig2_panel_curves_eq`, `exists_degSimsek_numbers_witness`, `exists_degSimsek_generating_witness`, `exists_degSimsek_tables_witness`.
