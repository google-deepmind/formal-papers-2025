# Partial Deranged Bell Numbers and Their Combinatorial Properties (`arXiv:2507.21643v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the combinatorics and generating-function paper *"Partial Deranged Bell
Numbers and Their Combinatorial Properties"* by Yahia Djemmada, Levent Kargın, and Mümün Can
(`arXiv:2507.21643v1`).

## Source & Attribution

- **Title**: *Partial Deranged Bell Numbers and Their Combinatorial Properties*
- **Author(s)**: Yahia Djemmada, Levent Kargın, Mümün Can
- **Copyright**: Copyright © 2025 Yahia Djemmada, Levent Kargın, Mümün Can (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.21643 (`arXiv:2507.21643v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** Wilf's complementary Bell nonvanishing conjecture ($\tilde{\phi}_n \neq 0$ for all $n \neq 2$, discussed in Section 1.2, Section 1.3, and Section 2) is defined as the `Prop` predicate `Nat.WilfBellConjecture` in `PaperLib/Combinatorics/Enumerative/TouchardPolynomial.lean`, and its equivalences with $\tilde{w}_{n, 0} \neq \tilde{w}_{n, 1}$ (`wilfBellConjecture_iff_partialDerangedBell_zero_ne_one`) and $\tilde{w}_{n - 1, 0} \neq 2\tilde{w}_{n - 1, 2}$ (`wilfBellConjecture_iff_partialDerangedBell_zero_ne_two_mul_two`) are proved under standard Lean axioms in [`BellInfiniteSeries.lean`](Papers/arxiv_2507_21643/BellInfiniteSeries.lean).

## Formalization Notes

All definitions, intermediate lemmas, propositions, theorems, corollaries, and remark identities in `arXiv:2507.21643v1` are formalized inside `namespace Papers.arxiv_2507_21643`. For the real exponential generating function in Lemma 5 (`MellinGenerating.lean`), the exact radius of convergence of $\sum_{n \ge 0} \tilde{w}_{n, r} t^n / n!$ around $t = 0$ is $|t| < \log 2$ due to the pole at $e^t = 2$, and the domain $n : \mathbb{N}$ is made explicit. Four minor sign, index, and typographical discrepancies in compiled statements and displays of `arXiv:2507.21643v1` were identified, witnessed by explicit counterexamples under all standing hypotheses, and proved in their repaired forms:

1. **Sign at $x = -1$ in Remark 7 (`DKC-.tex:513–529`, eq. `(14)`) and summary displays (`DKC-.tex:60–63`, `DKC-.tex:230–233`, `arXiv:2507.21643v1`)**:
   Remark 7 quotes $\sum_{k=0}^n \binom{n}{k} \phi_k(x) = \phi_{n+1}(x)$ and evaluates at $x = -1$ to write $\tilde{w}_{n,1} - 2\tilde{w}_{n,2} = \tilde{\phi}_{n+1} - \tilde{\phi}_n$ and $\tilde{w}_{n,0} - 2\tilde{w}_{n,2} = \tilde{\phi}_{n+1}$ (restated as $\tilde{\phi}_n = \tilde{w}_{n-1,0} - 2\tilde{w}_{n-1,2}$ in the Abstract and Section 1.3). Since Touchard's recurrence carries a leading factor $x$, $\phi_{n+1}(x) = x \sum_{k=0}^n \binom{n}{k} \phi_k(x)$ (`Polynomial.eval_touchard_succ`), evaluating at $x = -1$ reverses the sign of $\tilde{\phi}_{n+1}$, giving $\tilde{w}_{n,1} - 2\tilde{w}_{n,2} = -\tilde{\phi}_{n+1} - \tilde{\phi}_n$ and $\tilde{w}_{n,0} - 2\tilde{w}_{n,2} = -\tilde{\phi}_{n+1}$ (and $\tilde{\phi}_n = 2\tilde{w}_{n-1,2} - \tilde{w}_{n-1,0}$ for $n \ge 1$). Counterexamples at $n = 2$ (and shifted $n = 3$): `Papers.arxiv_2507_21643.counterexample_remark_one_first`, `Papers.arxiv_2507_21643.counterexample_remark_one_second`, and `Papers.arxiv_2507_21643.counterexample_abstract_shifted_sign`. Repaired identities: `Papers.arxiv_2507_21643.partialDerangedBell_one_sub_two_mul_two`, `Papers.arxiv_2507_21643.partialDerangedBell_zero_sub_two_mul_two`, and `Papers.arxiv_2507_21643.complementaryBell_eq_two_mul_partialDerangedBell_two_sub_zero` in [`BellInfiniteSeries.lean`](Papers/arxiv_2507_21643/BellInfiniteSeries.lean). The qualitative equivalence with Wilf's conjecture ($\tilde{\phi}_n \neq 0 \iff \tilde{w}_{n-1,0} \neq 2\tilde{w}_{n-1,2}$ for $n \ge 1$) is unaffected.

2. **Transposed parameters $m$ and $r$ in Corollary 11 (`DKC-.tex:726–733`, `arXiv:2507.21643v1`)**:
   Substituting eq. `(19)` into eq. `(21)` (Theorem 10, `DKC-.tex:718`) transposed $m$ and $r$ inside the Stirling factor and partial derangement denominator, printing ${n-k \brace m}$ and $d_{j-r, r}$ in place of ${n-k \brace r}$ and $d_{j-r, m}$ (or equivalently, keeping ${n-k \brace m}$ with shift $j - m$ and denominator $d_{j-m, r}$). At $(n, j, m, r) = (6, 5, 2, 1)$ (where $0 < r < m < r + m < j - r < j < n$, $d_{4, 1} = 8 > 0$, and $d_{4, 2} = 6 > 0$), the printed LHS is $15$ while the printed RHS is $225 / 4$ (`Papers.arxiv_2507_21643.counterexample_corollary_one_printed`). Repaired division-free and divided forms: `Papers.arxiv_2507_21643.rencontreNumber_mul_sum_stirlingSecond`, `Papers.arxiv_2507_21643.sum_choose_stirlingSecond_eq_div_rencontreNumber`, and `Papers.arxiv_2507_21643.sum_choose_stirlingSecond_eq_div_rencontreNumber_symm` in [`PolynomialRecurrence.lean`](Papers/arxiv_2507_21643/PolynomialRecurrence.lean).

3. **Omitted $(r - 1)!$ prefactor in the second identity of Corollary 14 (`DKC-.tex:802–805`, `arXiv:2507.21643v1`)**:
   Clearing the $\frac{1}{(r - 1)!}$ prefactor from eq. `(23)` (`DKC-.tex:782–789`) when shifted from $r$ to $r - 1$ introduces a factor $(r - 1)!$ on the RHS: $\sum_{i=0}^{r-1} (-1)^i \binom{r-1}{i} {n+i \brace j-(r-1-i)}_i = (-1)^j (r - 1)! {n \brace j} (d_{j, r-1} - r d_{j, r})$ (agreeing with the printed formula for $r \in \{1, 2\}$). At $(n, r, j) = (2, 3, 2)$, the LHS equals $2$ while the unscaled printed RHS equals $1$ (`Papers.arxiv_2507_21643.counterexample_cor5_second_printed`); the repaired identity is `Papers.arxiv_2507_21643.cor5_second` in [`ExponentialPolynomials.lean`](Papers/arxiv_2507_21643/ExponentialPolynomials.lean).

4. **Variable typo $e^z - 1$ for $e^t - 1$ in eq. `(25)` (`DKC-.tex:823–827`, `arXiv:2507.21643v1`)**:
   Factoring $e^{(z-1)y(e^t-1)} = e^{zy(e^t-1)} e^{-y(e^t-1)}$ in eq. `(24)` keeps $t$ rather than $z$ in the second factor $\frac{e^{-y(e^t-1)}}{1 - y(e^t-1)}$. At $(t, y, z) = (0, 1, \log(3/2))$, the LHS evaluates to $1$ while the printed RHS with $e^z - 1$ evaluates to $2 e^{-1/2} \neq 1$ (`Papers.arxiv_2507_21643.counterexample_dgf1_printed`). Repaired formal and real-analytic factorizations: `Papers.arxiv_2507_21643.bivariatePartialDerangedBellSeries_eq_touchardSeries_mul_deranged` and `Papers.arxiv_2507_21643.hasSum_bivariate_partialDerangedBellPoly_factored` in [`GeometricPolynomials.lean`](Papers/arxiv_2507_21643/GeometricPolynomials.lean). Proposition 15 (eq. `(26)`, `DKC-.tex:837–849`) already uses the intended $e^t - 1$ factorization.

## Module Map

All paper-specific definitions, lemmas, propositions, theorems, corollaries, and remark identities
reside inside `namespace Papers.arxiv_2507_21643` and are re-exported by
[`Papers/arxiv-2507.21643.lean`](Papers/arxiv_2507_21643/):

- [`Defs.lean`](Papers/arxiv_2507_21643/Defs.lean): Ordered block partitions (`OrderedBlockPartition`), $r$-partial deranged
  and deranged block partitions (`partialDerangedPartitions`, `derangedPartitions`), $r$-partial
  deranged Bell numbers (`partialDerangedBell`), deranged Bell numbers (`derangedBell`), truncated
  ordered Bell numbers (`truncatedOrderedBell`), the 3-block partition table on $\{1, 2, 3, 4, 5\}$,
  double-counting enumeration (`partialDerangedBell_eq_sum`, Proposition 2), and the $r$-partial
  deranged Bell polynomials (`partialDerangedBellPoly`, `derangedBellPoly`).
- [`CombinatorialIdentities.lean`](Papers/arxiv_2507_21643/CombinatorialIdentities.lean): Canonical minimum-element block
  ordering (`minOrderedBlockEquiv`), combinatorial fixed-block union bijection and binomial–Stirling
  identity (Theorem 3), and inclusion–exclusion formula in terms of truncated ordered Bell numbers
  (Theorem 4).
- [`MellinGenerating.lean`](Papers/arxiv_2507_21643/MellinGenerating.lean): Mellin derivative (`Real.eulerDeriv`) operator
  calculus, classical evaluations at $x = 1$, formal and convergent real exponential generating
  functions on $|t| < \log 2$, and the Mellin derivative representation of $\tilde{w}_{n, r}$
  (Lemma 5).
- [`BellInfiniteSeries.lean`](Papers/arxiv_2507_21643/BellInfiniteSeries.lean): Complementary Bell difference identities
  (Theorem 6), sign-repaired $r = 1$ identities and counterexamples (Remark 7), equivalences with
  `Nat.WilfBellConjecture`, ordered Bell convolution recurrence (Theorem 8), and Dobinski–Gross
  infinite series via `Nat.shiftedOrderedBell` and `Nat.complementaryRBell` (Theorem 9).
- [`PolynomialRecurrence.lean`](Papers/arxiv_2507_21643/PolynomialRecurrence.lean): Formal and convergent real exponential
  generating functions of $\tilde{w}_{n, r}(y)$, additive parameter-shift recurrence (Theorem 10),
  and repaired Stirling–rencontre coefficient convolutions with a strictly positive counterexample
  (Corollary 11).
- [`ExponentialPolynomials.lean`](Papers/arxiv_2507_21643/ExponentialPolynomials.lean): Adjacent difference identities via
  Touchard polynomials (Theorem 12) and $r$-Touchard polynomials (Corollary 13), together with
  Stirling and Broder $r$-Stirling coefficient extractions and `(r - 1)!` scaling counterexample
  (Corollary 14).
- [`GeometricPolynomials.lean`](Papers/arxiv_2507_21643/GeometricPolynomials.lean): Formal and convergent real bivariate
  exponential generating functions (with repaired second factor and counterexample),
  Touchard–Fubini and Touchard–deranged Bell convolutions (Proposition 15), and specializations at
  $z \in \{0, 1\}$ and $y \in \{1, -1\}$ (Corollary 16 and Remark 17).
- [`BernoulliConvolutions.lean`](Papers/arxiv_2507_21643/BernoulliConvolutions.lean): Alternating derangement moment
  identity via Laplace integration on $(0, \infty)$ and parity-split subfactorial coefficient
  extraction (Corollary 18), first-moment Fubini polynomial sum for $n \ge 1$ (Corollary 19), and
  higher-order Nörlund Bernoulli convolutions and Stirling–Bernoulli corollaries (Theorem 20 and
  Corollary 21).

### Reusable `PaperLib` Prerequisites Added

- `PaperLib/Combinatorics/Derangements/Generating.lean`: Formal and real-analytic exponential
  generating series for derangement and rencontre numbers, adjacent rencontre linear differences,
  and parity-split subfactorial convolution.
- `PaperLib/Combinatorics/Enumerative/TouchardPolynomial.lean`: Mező's $r$-Touchard polynomials,
  Touchard binomial recurrence, Mező's shift identity, vertical Stirling convolution, Touchard
  binomial addition formula, double-exponential generating series, complementary Bell and $r$-Bell
  numbers, Dil–Kurt shifted ordered Bell numbers (`Nat.shiftedOrderedBell`), and
  `Nat.WilfBellConjecture`.
- `PaperLib/Combinatorics/Enumerative/FubiniConvolution.lean`: Fubini geometric polynomial
  specializations at $1$ and $-1$, formal exponential generating series, Kargın's symmetric product
  identity, Boyadzhiev's Laplace–Gamma integral, and Dil–Kurt dyadic series for shifted ordered Bell
  numbers.
- `PaperLib/NumberTheory/Bernoulli/HigherOrder.lean`: Nörlund's higher-order Bernoulli numbers,
  formal and complex/real generating series on $|z| < 2\pi$, and Stirling convolutions.
