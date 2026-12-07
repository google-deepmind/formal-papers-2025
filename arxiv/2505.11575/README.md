# On Some Series Involving the Central Binomial Coefficients (`arXiv:2505.11575v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Kunle Adegoke, Robert Frontczak, and Taras Goy**, *"On Some Series
Involving the Central Binomial Coefficients"*, `arXiv:2505.11575v1` (16 May 2025).

## Formalization Notes

The items below record mathematical discrepancies observed in the compiled LaTeX source
`ARXIV-KA-RF-TG-On-some-series-involving.tex` of Kunle Adegoke, Robert Frontczak, and Taras Goy,
*"On Some Series Involving the Central Binomial Coefficients"*, `arXiv:2505.11575v1` (16 May 2025).
Each item is accompanied inside `namespace Papers.arxiv_2505_11575` by a compiling Lean 4
counterexample on the paper's mathematical carriers together with the sharp amended statement.

### 1. Endpoint divergence at $|x| = 1$ for the weighted series in Theorem 3 and Example 6

- **Source location (`arXiv:2505.11575v1`)**: Section 2, Theorem 3 (p. 3,
  lines 167–186, final two displays) and Example 6 (p. 5, line 270).
- **Note**: Theorem 3 states the uniform domain $|x| \le 1$ for all six series identities,
  and Example 6 (line 270) evaluates the two weighted series with denominator $2^{2n}$ (which
  corresponds to setting $x = 1$ in the final two displays of Theorem 3). Moreover, Example 6's
  introductory sentence lists parameter choices $x = 1 / 2$, $x = \sqrt{2} / 4$, and $x = 1 / 4$
  (corresponding to an $x / 2$ scaling); under the normalization of Theorem 3 (`(2.3)`–`(2.8)`),
  the displayed formulas correspond to setting $x = 1$, $x = 1 / \sqrt{2}$, and $x = 1 / 2$ in
  `(2.3)`–`(2.4)` and setting $x = 1$, $x = 1 / 2$, and $x = 1 / 4$ in `(2.5)`–`(2.8)`. While
  `(2.3)`–`(2.4)` converge unconditionally on $[-1, 1]$ and `(2.5)`–`(2.6)` converge on $(-1, 1)$
  and conditionally as ordered partial sums on $[-1, 1]$ (being non-summable unconditionally at
  $x = \pm 1$), the weighted summands
  $(-1)^{\lceil n/2 \rceil} \binom{2n}{n} n x^n / 2^{2n}$ and
  $(-1)^{\lfloor n/2 \rfloor} \binom{2n}{n} n x^n / 2^{2n}$ have magnitude at least $\sqrt{n} / 2$
  for $|x| = 1$ and $n \ge 1$, so their partial sums do not converge.
- **Lean counterexamples**:
  `not_tendsto_sum_Icc_ceil_mul_centralBinom_of_abs_eq_one` and
  `not_tendsto_sum_Icc_floor_mul_centralBinom_of_abs_eq_one` (`MainSeries.lean`), specialized at
  $x = 1$ in `not_tendsto_sum_Icc_ceil_mul_centralBinom_div_two_pow_two_mul`,
  `not_tendsto_sum_Icc_floor_mul_centralBinom_div_two_pow_two_mul`,
  `not_summable_ceil_centralBinom_div_two_pow_two_mul`, and
  `not_summable_floor_centralBinom_div_two_pow_two_mul` (`NumericalExamples.lean`).
- **Amended statements**:
  `tendsto_sum_ceil_centralBinom_div_two_pow_two_mul` and
  `tendsto_sum_floor_centralBinom_div_two_pow_two_mul` (`NumericalExamples.lean`) prove ordered
  partial-sum convergence at $x = 1$ for `(2.5)`–`(2.6)`, `hasSum_ceil_mul_centralBinom` and
  `hasSum_floor_mul_centralBinom` (`MainSeries.lean`) establish the weighted identities on
  $|x| < 1$, and `tendsto_abel_ceil_mul_centralBinom_div_two_pow_two_mul` and
  `tendsto_abel_floor_mul_centralBinom_div_two_pow_two_mul` (`NumericalExamples.lean`) recover the
  stated Example 6 values $-\sqrt{\delta} / 4$ and $-1 / (4\sqrt{\delta})$ as left-hand Abel radial
  limits as $x \to 1^-$.

### 2. Upper summation limit in the second-moment convolution of Remark 5

- **Source location (`arXiv:2505.11575v1`)**: Section 2, Remark 5 (p. 4, line 244).
- **Note**: The second-moment identity is printed with upper summation limit $n - 1$,
  $$\sum_{k=0}^{n-1} k^2 \binom{2k}{k} \binom{2(n-k)}{n-k} = n(3n+1) 2^{2n-3},$$
  omitting the $k = n$ summand $n^2 \binom{2n}{n}$. At $n = 2$, summing over $0 \le k \le 1$ gives
  $4$, whereas $n(3n+1) 2^{2n-3} = 28$.
- **Lean counterexample**: `sum_range_sq_mul_centralBinom_mul_real_ne_range_two`
  (`CombinatorialIdentities.lean`).
- **Amended statements**: `sum_range_sq_mul_centralBinom_mul_real` (for all $n \in \mathbb{N}$)
  and `sum_range_sq_mul_centralBinom_mul_nat` (for $n \ge 2$) in `CombinatorialIdentities.lean`,
  summing over $0 \le k \le n$.

### 3. Factor of $1/2$, endpoint divergence, and radical grouping in Theorem 7 and Example 8

- **Source location (`arXiv:2505.11575v1`)**: Section 2, Theorem 7 (p. 5,
  lines 289–293) and Example 8 (p. 6, lines 298 and 310).
- **Discrepancies**:
  1. In the fifth display of Theorem 7 (line 289), the right-hand side
     $$\frac{1 + 2\sin\varphi}{\sqrt{2\cos\varphi}} \sin 2\varphi \sin\!\Big(\frac{\varphi}{2} - \frac{\pi}{4}\Big)$$
     is twice the value of the series on $(-\pi/4, \pi/4) \setminus \{0\}$ (for instance, at
     $\varphi = \pi/6$ it evaluates to $-\sqrt{\sqrt{3}}/2$, whereas the series — and Example 8,
     line 307 — equals $-\sqrt{\sqrt{3}}/4$). In addition, both weighted trigonometric series
     (lines 289–291) diverge at the endpoints $\varphi = \pm \pi/4$, where $|\tan\varphi| = 1$.
  2. In Example 8, line 298 prints $\sin(\pi/8) = \sqrt{(2 - \sqrt{2})/2}$ and
     $\cos(\pi/8) = \sqrt{(2 + \sqrt{2})/2}$ with denominator $2$ rather than $4$ under the
     square root, and line 310 prints $\sqrt{\sqrt{\sqrt{8}}\delta}$ in place of
     $\sqrt{\sqrt{\sqrt{8}\delta}}$ in the denominator of the sixth series.
- **Lean counterexamples** (`TrigonometricSeries.lean`):
  `tsum_ceil_mul_centralBinom_tan_pi_div_six_ne`,
  `not_tendsto_sum_Icc_ceil_mul_centralBinom_tan_of_abs_eq`,
  `not_tendsto_sum_Icc_floor_mul_centralBinom_tan_of_abs_eq`,
  `sin_pi_div_eight_ne_sqrt_div_two`,
  `cos_pi_div_eight_ne_sqrt_div_two`, and
  `tsum_ceil_mul_centralBinom_four_mul_silverRatio_ne`.
- **Amended statements** (`TrigonometricSeries.lean`):
  `hasSum_ceil_mul_centralBinom_tan` (with factor $1/2$ on $|\varphi| < \pi/4$),
  `hasSum_floor_mul_centralBinom_tan` (on $|\varphi| < \pi/4$),
  `sin_pi_div_eight`, `sin_pi_div_eight_eq_sqrt_div_four`, `cos_pi_div_eight`,
  `cos_pi_div_eight_eq_sqrt_div_four`, and `hasSum_ceil_mul_centralBinom_four_mul_silverRatio`.

### 4. Parameter bound, conjugate branch, and $t^\pm$ pairing in Theorem 10

- **Source location (`arXiv:2505.11575v1`)**: Section 3, Theorem 10 (pp. 7–8,
  lines 328–371).
- **Discrepancies**:
  1. Theorem 10 assumes $p \ge 4\alpha^m$ for arbitrary integers $m, s$. When $m < 0$, the Binet
     conjugate satisfies $|\beta^m| = \alpha^{-m} = \alpha^{|m|} > \alpha^m$, so $p \ge 4\alpha^m$
     does not keep $|4\beta^m / p| \le 1$ (at $m = -1, s = 0, p = 5$, one has $5 \ge 4\alpha^{-1}$
     while $|4\beta^{-1}/5| = 4\alpha/5 > 1$ and the series diverges). Moreover, the four weighted
     series in lines 363–367 require strict inequality $p > 4\alpha^{|m|}$ and diverge at the
     boundary $p = 4\alpha^{|m|}$.
  2. In Equations `(3.1)`–`(3.4)` (lines 331–342), substituting $x = 2\sqrt{z^m / p}$ produces the
     prefactor $z^s / \sqrt{z^m}$ rather than $z^{s - m/2}$ at $z = \beta < 0$. Even for positive
     even $m \equiv 2 \pmod{4}$ (such as $m = 2, s = 0, p = 16$), $\sqrt{\beta^2} = |\beta| =
     -\beta$, so $\beta^s / \sqrt{\beta^m}$ has the opposite sign to $\beta^{s - m/2}$ (consistent
     with Example 13, line 431); for odd $m$, $\beta^m < 0$ places the principal square root on
     $i\mathbb{R}$ and exchanges $\arctan$ and $\mathrm{artanh}$ on the $\beta$ term (consistent
     with Example 11).
  3. In the final four weighted displays (lines 363–367), the auxiliary expressions $t^-$ and $t^+$
     defined in line 370 are interchanged: the $(-1)^{\lfloor n/2 \rfloor}$ series evaluate with
     $t^+$ and the $(-1)^{\lceil n/2 \rceil}$ series evaluate with $t^-$.
- **Lean counterexamples** (`FibonacciLucasExamples.lean`):
  `four_mul_goldenRatio_zpow_neg_one_le_five`,
  `not_summable_ceil_centralBinom_div_odd_fib_neg`,
  `not_tendsto_sum_ceil_centralBinom_div_odd_fib_neg`,
  `tsum_ceil_centralBinom_div_odd_fib_m_two_ne_literal`,
  `not_tendsto_sum_Icc_floor_mul_centralBinom_fib_four`,
  `not_tendsto_sum_Icc_ceil_mul_centralBinom_fib_four`, and
  `tsum_floor_mul_centralBinom_fib_eight_ne_printed`.
- **Amended statements** (`FibonacciLucasSeries.lean`):
  `hasSum_ofReal_ceil_centralBinom_div_odd_fib` through
  `hasSum_ofReal_floor_centralBinom_div_odd_lucas` (unified principal-branch complex forms on
  $p \ge 4\alpha^{|m|}$), `hasSum_ceil_centralBinom_div_odd_fib_even` / `_odd` and Lucas/floor
  counterparts (explicit real forms on $p \ge 4\alpha^{|m|}$), `hasSum_ceil_centralBinom_fib` and
  `tendsto_sum_ceil_centralBinom_fib` (and Lucas/floor counterparts), and
  `hasSum_floor_mul_centralBinom_fib` / `hasSum_ceil_mul_centralBinom_fib` (and Lucas counterparts,
  pairing $\lfloor n/2 \rfloor$ with `fibLucasTPos` and $\lceil n/2 \rceil$ with `fibLucasTNeg` on
  $p > 4\alpha^{|m|}$).

### 5. Sign in the odd-index bisection identity of Lemma 14

- **Source location (`arXiv:2505.11575v1`)**: Section 4, Lemma 14 (p. 9,
  line 457).
- **Note**: The second identity writes $+2 \sum_{n=0}^\infty (-1)^n f_{2n+1}$ on the
  right-hand side. For odd indices $2n + 1$,
  $(-1)^{\lceil (2n+1)/2 \rceil} - (-1)^{\lfloor (2n+1)/2 \rfloor} = (-1)^{n+1} - (-1)^n =
  -2(-1)^n$, yielding $-2 \sum_{n=0}^\infty (-1)^n f_{2n+1}$.
- **Lean counterexample**: `tsum_ceil_sub_floor_mul_single_one_ne` (`AdditionalSeries.lean`).
- **Amended statements**: `hasSum_ceil_sub_floor_mul_iff` and `tsum_ceil_sub_floor_mul`
  (`AdditionalSeries.lean`).

### 6. Parity mod $4$ and sign of $r$ in Equations `(4.2)` and `(4.3)` of Theorem 16

- **Source location (`arXiv:2505.11575v1`)**: Section 4, Theorem 16 (p. 10,
  lines 482–487, Equations `(4.2)` and `(4.3)`).
- **Discrepancies**:
  1. Equation `(4.2)` is stated for every even integer $r$. When $r \equiv 2 \pmod{4}$ (so $r / 2$
     is odd, e.g. $r = 2$), $\sqrt{\beta^r} = |\beta|^{r/2} = -\beta^{r/2}$, so
     $\alpha^{r/2} + |\beta|^{r/2} = \sqrt{5}\,|F_{r/2}| \ne L_{r/2}$.
  2. Equation `(4.3)` is stated for every nonzero even integer $r$. For negative even $r < 0$
     (e.g. $r = -2$, where $F_{-2} = -1 < 0$), all summands on the left-hand side are strictly
     positive while the printed right-hand side $\sqrt{5\alpha^r L_r} / (5 F_r)$ is negative (and
     has $\alpha^r$ rather than $\alpha^{|r|}$ under the radical).
- **Lean counterexamples** (`AdditionalSeries.lean`):
  `tsum_choose_four_mul_intLucas_div_two_ne` and
  `tsum_choose_four_mul_div_intLucas_sq_neg_two_ne`.
- **Amended statements** (`AdditionalSeries.lean`):
  `hasSum_choose_four_mul_intLucas_div_of_four_dvd` (verbatim `(4.2)` for $4 \mid r$),
  `hasSum_choose_four_mul_intLucas_div` (unified `(4.2)` for all even $r \in \mathbb{Z}$),
  `hasSum_choose_four_mul_div_intLucas_sq_of_pos` (verbatim `(4.3)` for even $r > 0$), and
  `hasSum_choose_four_mul_div_intLucas_sq` (unified `(4.3)` for all nonzero even $r \in \mathbb{Z}$
  with $\sqrt{5\alpha^{|r|} L_r} / (5 |F_r|)$).

## Source & Attribution

- **Title**: *On Some Series Involving the Central Binomial Coefficients*
- **Author(s)**: Kunle Adegoke, Robert Frontczak, Taras Goy
- **Copyright**: Copyright © 2025 Kunle Adegoke, Robert Frontczak, Taras Goy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.11575 (`arXiv:2505.11575v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, corollaries, remarks, and worked examples across Sections 1–4 of
`arXiv:2505.11575v1` are formalized inside `namespace Papers.arxiv_2505_11575` and proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, no
imported megatheorems, and no open-conjecture hypotheses.

Several statements in `arXiv:2505.11575v1` involve subtle boundary convergence questions, principal
square-root branch signs at negative arguments, or minor factor/summation-limit discrepancies (such
as endpoint divergence of the weighted $n\binom{2n}{n} / 2^{2n}$ series at $|x| = 1$, the upper
summation limit in Remark 5, factor and radical-grouping refinements in Theorem 7 and Example 8,
negative-$m$ bounds, conjugate-branch prefactors, and $t^\pm$ pairing in Theorem 10, the odd-index
sign in Lemma 14, and parity/sign conditions in Theorem 16). In each case, the formalization proves
both a compiling counterexample to the literal statement and the sharp amended theorem; full
details are documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper section (`arXiv:2505.11575v1`) | Module | Contents |
|:--- |:--- |:--- |
| Section 1 (Catalan & Binet `(1.1)`) and Section 2 (Lemmas 1–2, Theorem 3 `(2.3)`–`(2.9)`, Corollary 9) | [`MainSeries.lean`](Papers/arxiv_2505_11575/MainSeries.lean) | Special functions (`silverRatio`, `arccot`, `arccoth`, `complexArcsin`, `complexArtanh`), Catalan/Binet relations, complex $\arcsin((1+i)x)$ split, radical derivatives, primary ceiling/floor central-binomial power series, endpoint behavior, and four-step corollaries |
| Section 2 (Corollary 4 `(2.10)`–`(2.13)`, Remark 5) | [`CombinatorialIdentities.lean`](Papers/arxiv_2505_11575/CombinatorialIdentities.lean) | Central-binomial convolutions, parity vanishing, alternating central-binomial convolution, Gould's polynomial identity, and first/second central-binomial moments |
| Section 2 (Example 6) | [`NumericalExamples.lean`](Papers/arxiv_2505_11575/NumericalExamples.lean) | Eighteen closed-form numerical series in terms of the silver ratio $\delta$, golden ratio $\alpha$, and $\sqrt{17}$, including conditional partial-sum limits and left-hand Abel radial limits |
| Section 2 (Theorem 7, Example 8) | [`TrigonometricSeries.lean`](Papers/arxiv_2505_11575/TrigonometricSeries.lean) | Six trigonometric central-binomial series families on $\lvert\varphi\rvert \le \pi/4$ and $\lvert\varphi\rvert < \pi/4$, exact radical values of $\sin/\cos$ at $\pi/8, \pi/16, \pi/12$, and six special-angle series |
| Section 3 (Theorem 10 `(3.1)`–`(3.8)` and weighted series) | [`FibonacciLucasSeries.lean`](Papers/arxiv_2505_11575/FibonacciLucasSeries.lean) | Twelve parameterized two-sided Fibonacci and Lucas central-binomial series identities (`Int.fib`, `Int.lucas`) in both principal-branch complex and explicit real forms |
| Section 3 (Theorem 10 counterexamples, Examples 11–13) | [`FibonacciLucasExamples.lean`](Papers/arxiv_2505_11575/FibonacciLucasExamples.lean) | Parameter/branch/pairing counterexamples for Theorem 10 and all twenty golden-ratio Fibonacci and Lucas series in Examples 11, 12, and 13 |
| Section 4 (Lemma 14, Theorems 15–17 `(4.1)`–`(4.6)`) | [`AdditionalSeries.lean`](Papers/arxiv_2505_11575/AdditionalSeries.lean) | Even/odd sign-pattern bisection identities over `[RCLike 𝕜]`, $\binom{4n}{2n}$ and $\binom{4n+2}{2n+1}$ generating series, Lucas ratio series, logarithmic integrals, and the harmonic central-binomial series `(4.6)` |
