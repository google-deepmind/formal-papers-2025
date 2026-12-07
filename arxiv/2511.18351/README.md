# Explicit Formulas and Combinatorial Interpretation of Triangular Arrays (`arXiv:2511.18351`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Voalaza Mahavily Romuald Aubert and Benjamin
Randrianirina, *Explicit Formulas and Combinatorial Interpretation of Triangular Arrays*
(`arXiv:2511.18351`, `arXiv:2511.18351v4`, submitted 2026-03-21).

## Source & Attribution

- **Title**: *Explicit Formulas and Combinatorial Interpretation of Triangular Arrays*
- **Author(s)**: Voalaza Mahavily Romuald Aubert, Benjamin Randrianirina
- **Copyright**: Copyright © 2026 Voalaza Mahavily Romuald Aubert, Benjamin Randrianirina (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.18351 (`arXiv:2511.18351v4`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalization of every compiled definition, lemma, theorem, corollary,
  generating-series differential equation, transition-matrix equivalence and inversion,
  closed-form expansion, and combinatorial sequence application in
  `Explicit_Formulas_for_Triangular_Arrays_via_Weighted_Paths.tex`
  (excluding commented-out draft fragments), reusing canonical `PaperLib` carriers
  (`Combinatorics.nonnegLatticePathSet`, `Combinatorics.nonnegLatticePathFinset`,
  `Combinatorics.weakCompositions`, `Combinatorics.generalizedStirling`,
  `degenerateDescFactorial`, `degenerateDescPochhammer`, `Nat.signedStirlingFirst`).
  Eight typographical and indexing discrepancies in compiled formulas are repaired in the main
  statements and accompanied by compiling counterexamples under the paper's standing hypotheses in
  `## Formalization Notes` and `ErrataCounterexamples.lean`.

## Module Structure

| Module | Paper Coverage | Main Formalized Declarations |
| :--- | :--- | :--- |
| [`Papers/arxiv_2511_18351.lean`](Papers/arxiv_2511_18351/) | Public umbrella | Re-exports all eight modules below |
| [`Defs.lean`](Papers/arxiv_2511_18351/Defs.lean) | Core definitions & specializations | `IsTriangularInit`, `IsTriangularRec`, `triangularArray`, `gkpCoeff`, `gkpArray`, `gkpUnitArray`, `rWhitneyFirst`, `lambdaMR`, `eulerianOrder`, `rWhitneyEulerian`, `rWhitneySecond`, `capLambdaMRS`, `rWhitneyLah`, `rLah`, `tauMR`, `enStepSet`, `enPathSet`, `enPathFinset`, `enPathHeight`, `enPathWeight`, `enTotalPathWeight`, `IncreasingSeq`, `rowGenPoly`, `colGenSeries`, `invOneSubCmulX`, `prodAffPoly` |
| [`LatticePaths.lean`](Papers/arxiv_2511_18351/LatticePaths.lean) | Section 2 weighted paths, Lemma 2.1, Theorem 2.4–Corollary 2.7, Applications 2.8 | `card_enPathFinset`, `enTotalPathWeight_isTriangularRec`, `enTotalPathWeight_eq_triangularArray`, `figSaryresauexPath`, `increasingSeqEquivPowersetCard`, `enPathFinsetEquivIncreasingSeq`, `increasingSeqComplement`, `princitheo`, `cor11`, `cor1`, `cor1_b1_zero`, `cor1_b0_zero`, `corrnerw`, `generalizedStirling_eq_gkpUnitArray`, `generalizedStirling_eq_sum`, `rWhitneyFirst_eq_sum`, `rWhitneySecond_eq_sum`, `lambdaMR_eq_sum`, `capLambdaMRS_eq_sum`, `rWhitneyLah_eq_sum`, `rLah_eq_sum`, `tauMR_eq_sum` |
| [`WeakCompositions.lean`](Papers/arxiv_2511_18351/WeakCompositions.lean) | Section 2 Lemma 2.9, Theorem 2.10, Applications 2.11, Theorem 2.12 | `weakCompEquivIncreasingSeq`, `increasingSeqEquivWeakComp`, `abc`, `theocontr`, `eulerianOrder_succ_succ`, `eulerianOrder_eq_sum`, `rWhitneyEulerian_succ_succ`, `rWhitneyEulerian_eq_sum`, `theocontr2` |
| [`GeneratingSeries.lean`](Papers/arxiv_2511_18351/GeneratingSeries.lean) | Section 2 & Section 4.1 generating series | `coeff_rowGenPoly`, `rowGenPoly_succ_ode`, `colGenSeries_succ_ode`, `colGenSeries_zero_ode`, `rowGenPoly_eq_prod_of_a1_b1_zero`, `colGenSeries_eq_of_a2_b2_zero`, `colGenSeries_mul_prod_eq_of_a2_b2_zero`, `rowGenPoly_rWhitneyFirst`, `colGenSeries_rWhitneySecond`, `colGenSeries_rWhitneySecond_mul_prod`, `rowGenPoly_b_one_ode`, `colGenSeries_b_one_ode`, `colGenSeries_b_one_zero_ode` |
| [`TransitionMatrix.lean`](Papers/arxiv_2511_18351/TransitionMatrix.lean) | Section 3 transition matrices on $R[X]$ (Theorem 3.1, Theorem 3.4) | `ascPochGenPolyBasis`, `descPochGenShiftedBasis`, `theopass_poly`, `theopass_eval`, `genStirling_pochhammer`, `rWhitneyFirst_pochhammer`, `rWhitneySecond_pochhammer`, `lambdaMR_pochhammer`, `capLambdaMRS_pochhammer`, `tauMR_pochhammer`, `gkpUnitArray_inverse_poly`, `inverse_orthog_left`, `inverse_orthog_right`, `inverse_unique_iff`, `inverse_poly_iff` |
| [`ClosedFormulasA1NeZero.lean`](Papers/arxiv_2511_18351/ClosedFormulasA1NeZero.lean) | Section 4.1 (`a₁ ≠ 0`) & Theorem 4.8 (`a₁ ≠ 0` case) | `descPochBasis`, `descPochCoeff`, `lem11_ring`, `lem11`, `lem22_ring`, `lem22`, `ffromgram_ring`, `ffromgram`, `generalizedStirling_closed`, `rWhitneySecond_closed`, `lambdaMR_closed`, `capLambdaMRS_closed`, `rWhitneyLah_closed`, `rLah_closed`, `tauMR_closed`, `tauMR_closed_natCast`, `b_one_a2_zero_closed`, `tnkn_of_a1_ne_zero` |
| [`ClosedFormulasStirling.lean`](Papers/arxiv_2511_18351/ClosedFormulasStirling.lean) | Section 4.2 (`a₁ = 0`, Corollary 4.7) & Section 4.3 Stirling formulas | `a1zero_poly`, `a1zero`, `rWhitneyFirst_closed_stirling`, `b_one_a2_zero_inverse_closed`, `tonerw2`, `tonerw2_double_sum`, `tnk2_of_a1_eq_zero`, `t_closed_stirling_sum` |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2511_18351/ErrataCounterexamples.lean) | Compiled-source discrepancy counterexamples | `erratum_lambdaMR_rec_counterexample`, `erratum_equamezo2_standing_counterexample`, `erratum_lambdaMR_closed_standing_counterexample`, `erratum_capLambdaMRS_closed_standing_counterexample`, `erratum_tnk2_standing_counterexample`, `compiled_errata_counterexamples_all` |

## Formalization Notes

Eight typographical and indexing discrepancies in the compiled source
(`Explicit_Formulas_for_Triangular_Arrays_via_Weighted_Paths.tex`, `arXiv:2511.18351v4`) are repaired
in the main statements and witnessed by explicit standing-assumption counterexamples under
$a_{n,k} \neq 0$, $b_{n,k} \neq 0$, and the triangular initial conditions:

1. **Section 2, Applications 2.8, Item 2 — Recurrence for $\lambda_{m,r}(n,k)$ (Equation (15), `Explicit_Formulas_for_Triangular_Arrays_via_Weighted_Paths.tex:462`, `arXiv:2511.18351v4`)**:
   - **Discrepancy**: Equation (15) writes
     $\lambda_{m,r}(n,k) = \lambda_{m,r}(n,k-1) + (m(n-1)+k+r)\lambda_{m,r}(n,k)$,
     omitting `- 1` on the row index $n$ in both right-hand terms. The intended recurrence uses
     $\lambda_{m,r}(n-1,k-1)$ and $\lambda_{m,r}(n-1,k)$, matching the parameters
     $a_0 = -m + r, a_1 = 1, a_2 = m$ and path-sum formula (16).
   - **Counterexample**: `Papers.arxiv_2511_18351.erratum_lambdaMR_rec_counterexample`
     (`ErrataCounterexamples.lean`) shows that for $m = 1, r = 2$ ($a_{n,k} = n + k + 1 \neq 0$,
     $b_{n,k} = 1 \neq 0$), no array $T$ with $T(0,0)=1$ and $T(1,0)=2$ satisfies the unshifted
     right-hand side at $n = 1, k = 0$.
   - **Repaired formalization**: `Papers.arxiv_2511_18351.lambdaMR`,
     `Papers.arxiv_2511_18351.lambdaMR_succ_succ`, and `Papers.arxiv_2511_18351.lambdaMR_eq_sum`.

2. **Section 2, Corollary 2.14 — Product formula when $a_2 = b_2 = 0$ (`Explicit_Formulas_for_Triangular_Arrays_via_Weighted_Paths.tex:657`, `arXiv:2511.18351v4`)**:
   - **Discrepancy**: Corollary 2.14 writes
     $\overline{T}_k(y) = \frac{1}{1 - a_0 y} \prod_{i=1}^k \frac{(b_1 k + b_0) y}{1 - (a_1 k + a_0) y}$,
     repeating the fixed upper index $k$ inside the product instead of the running index $i$.
   - **Counterexample**: `Papers.arxiv_2511_18351.erratum_a2_b2_zero_counterexample`
     (`GeneratingSeries.lean`) exhibits $a_0 = a_1 = b_0 = b_1 = 1, a_2 = b_2 = 0$
     ($a_{n,k} = b_{n,k} = k + 1 \neq 0$) at $k = 2$, where the $y^3$ coefficient of
     $\overline{T}_2(y)$ is $36$ rather than $63$.
   - **Repaired formalization**: `Papers.arxiv_2511_18351.colGenSeries_eq_of_a2_b2_zero` and
     `Papers.arxiv_2511_18351.colGenSeries_mul_prod_eq_of_a2_b2_zero`.

3. **Section 2, Generating-Series Examples, Item 2 — Column series for $W_{m,r}(n,k)$ (`Explicit_Formulas_for_Triangular_Arrays_via_Weighted_Paths.tex:668`, `arXiv:2511.18351v4`)**:
   - **Discrepancy**: The displayed identity writes
     $\sum_{n \ge 0} W_{m,r}(n,k) y^k = \prod_{i=0}^k \frac{y}{1 - (mk + r)y}$,
     writing $y^k$ instead of $y^n$ on the left, $k+1$ factors of $y$ instead of $y^k$, and fixed
     $mk + r$ instead of $mi + r$. The exact identity is
     $\sum_{n \ge k} W_{m,r}(n,k) y^n = y^k \prod_{i=0}^k \frac{1}{1 - (mi + r)y}$.
   - **Counterexample**: `Papers.arxiv_2511_18351.erratum_rWhitneySecond_counterexample`
     (`GeneratingSeries.lean`) shows for $m = 2, r = 3, k = 2$ ($a_{n,k} = 2k + 3 \neq 0$,
     $b_{n,k} = 1 \neq 0$) that the $y^3$ coefficient of $\overline{T}_2(y)$ is $15$, whereas the
     printed right-hand product has $y^3$ coefficient $1$.
   - **Repaired formalization**: `Papers.arxiv_2511_18351.colGenSeries_rWhitneySecond` and
     `Papers.arxiv_2511_18351.colGenSeries_rWhitneySecond_mul_prod`.

4. **Section 3, Applications 3.2, Item 1 — Transition identity for $W_{m,r}(n,k)$ (`Explicit_Formulas_for_Triangular_Arrays_via_Weighted_Paths.tex:720`, `arXiv:2511.18351v4`)**:
   - **Discrepancy**: The displayed $W_{m,r}$ transition identity in Applications 3.2, Item 1 writes
     $x^n = \sum_{k=0}^n W_{m,r}(n,k) \prod_{i=0}^{n-k} (x - r - im)$,
     using the upper product limit $n - k$ instead of $k - 1$.
   - **Counterexample**: `Papers.arxiv_2511_18351.erratum_equamezo2_standing_counterexample`
     (`ErrataCounterexamples.lean`) verifies for $m = 1, r = 1$ ($a_{n,k} = k + 1 \neq 0$,
     $b_{n,k} = 1 \neq 0$) at $n = 1, x = 2$ that $2^1 = 2$ while the printed sum evaluates to $1$.
   - **Repaired formalization**: `Papers.arxiv_2511_18351.rWhitneySecond_pochhammer` and
     `Papers.arxiv_2511_18351.rWhitneySecond_pochhammer_poly`.

5. **Section 4.1, Applications 4.4, Item 2 — Closed formula for $\lambda_{m,r}(n,k)$ (`Explicit_Formulas_for_Triangular_Arrays_via_Weighted_Paths.tex:825`, `arXiv:2511.18351v4`)**:
   - **Discrepancy**: The closed formula writes $\prod_{l=1}^n (r + j + ml)$ instead of
     $\prod_{l=0}^{n-1} (r + j + ml)$ (since $a_0 + a_1 j + l a_2 = (-m + r) + j + lm = r + j + (l - 1) m$).
   - **Counterexample**: `Papers.arxiv_2511_18351.erratum_lambdaMR_closed_standing_counterexample`
     (`ErrataCounterexamples.lean`) shows over $\mathbb{Q}$ for $m = 1, r = 2$
     ($a_{n,k} = n + k + 1 \neq 0, b_{n,k} = 1 \neq 0$) at $n = 1, k = 0$ that
     $\lambda_{1,2}(1,0) = 2$, whereas the printed product evaluates to $3$.
   - **Repaired formalization**: `Papers.arxiv_2511_18351.lambdaMR_closed`.

6. **Section 4.1, Applications 4.4, Item 3 — Closed formulas for $\Lambda_{m,r,s}$, $\Lambda_{m,r,r}$, and $\Lambda_{1,r,r}$ (`Explicit_Formulas_for_Triangular_Arrays_via_Weighted_Paths.tex:829,833,838`, `arXiv:2511.18351v4`)**:
   - **Discrepancy**: All three formulas write the product lower limit as $l = j$ instead of
     $l = j + 1$, giving $n + 1$ factors instead of $n$.
   - **Counterexample**: `Papers.arxiv_2511_18351.erratum_capLambdaMRS_closed_standing_counterexample`
     (`ErrataCounterexamples.lean`) shows over $\mathbb{Q}$ for $m = r = s = 1$
     ($a_{n,k} = n + k + 2 \neq 0, b_{n,k} = 1 \neq 0$) at $n = 0, k = 0$ that
     $\Lambda_{1,1,1}(0,0) = 1$, whereas the printed product with $l = j$ evaluates to $2$.
   - **Repaired formalization**: `Papers.arxiv_2511_18351.capLambdaMRS_closed`,
     `Papers.arxiv_2511_18351.rWhitneyLah_closed`, and `Papers.arxiv_2511_18351.rLah_closed`.

7. **Section 4.1, Unit-step column generating-series equation (`Explicit_Formulas_for_Triangular_Arrays_via_Weighted_Paths.tex:863`, `arXiv:2511.18351v4`)**:
   - **Discrepancy**: Line 863 rewrites line 859 as
     $(1 - (a_0 + a_1 k + a_0)) \overline{F}_k(y) = y \overline{F}_{k-1}(y) + a_2 y^2 \overline{F}_k'(y)$,
     omitting $a_2$ (printing $a_0$ twice) and omitting the factor $y$ on $(a_2 + a_1 k + a_0)$
     (and line 848 writes $y^k$ in place of $y^n$ in the defining sum for $\overline{F}_k(y)$).
     The exact equation is
     $(1 - (a_2 + a_1 k + a_0) y) \overline{F}_k(y) = y \overline{F}_{k-1}(y) + a_2 y^2 \overline{F}_k'(y)$.
   - **Counterexample**: `Papers.arxiv_2511_18351.erratum_b_one_ode_counterexample`
     (`GeneratingSeries.lean`) verifies for $a_2 = 2, a_1 = 1, a_0 = 1$ ($a_{n,k} = 2n + k + 1 \neq 0$,
     $b_{n,k} = 1 \neq 0$) at $k = 1$ that the printed equation fails at the coefficient of $y^1$.
   - **Repaired formalization**: `Papers.arxiv_2511_18351.colGenSeries_b_one_ode`.

8. **Section 4.3, Theorem 4.8, Case $a_1 = 0$ (`Explicit_Formulas_for_Triangular_Arrays_via_Weighted_Paths.tex:976`, `arXiv:2511.18351v4`)**:
   - **Discrepancy**: Theorem 4.8 (case $a_1 = 0$) writes
     $T(n,k) = (b_0 + b_1 \mid b_1)^{(\overline{k})} \sum_{j=k}^n a_2^{n-j} c(n,j) \binom{j}{k} a_0^{j-k}$,
     printing $a_0^{j-k}$ instead of $(a_0 + a_2)^{j-k}$.
   - **Counterexample**: `Papers.arxiv_2511_18351.erratum_tnk2_standing_counterexample`
     (`ErrataCounterexamples.lean`) shows for $a_2 = 1, a_0 = 1, b_1 = 2, b_0 = 1$
     ($a_{n,k} = n + 1 \neq 0, b_{n,k} = 2k + 1 \neq 0$) at $n = 2, k = 1$ that $T(2,1) = 15$,
     whereas the formula with $a_0^{j-k}$ evaluates to $9$.
   - **Repaired formalization**: `Papers.arxiv_2511_18351.tnk2_of_a1_eq_zero`.
