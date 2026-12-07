# Powers of the Arcsine and Infinite Classes of Series Involving Central Binomial Coefficients

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Self-contained, `sorry`-free Lean 4 formalization of `arXiv:2511.18032v1` in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`), covering all nine compiled sections of the
preprint with zero external axiomatized assumptions or unformalized sections.

## Source & Attribution

- **Title**: *Powers of the arcsine and infinite classes of series involving central binomial
  coefficients*
- **Authors**: Karl Dilcher, Christophe Vignat
- **Copyright**: Copyright © 2025 Karl Dilcher, Christophe Vignat (retained under the source paper
  license below)
- **Source**: https://arxiv.org/abs/2511.18032 (`arXiv:2511.18032v1`, submitted 2025-11-22; compiled
  TeX source `arcsin11a.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided under `CC BY 4.0` without warranties
  of any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0 International
  Public License (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: All Lean 4 files under `Papers/arxiv_2511_18032/`, the
  umbrella module `Papers/arxiv_2511_18032.lean`, and the companion documentation in `README.md`
  are an AI-generated formalization adapted from `arXiv:2511.18032v1`, translating the paper's
  mathematical definitions, theorems, corollaries, and proofs into machine-checked Lean 4
  declarations (with routine power-series convergence domains made explicit and minor typographical
  discrepancies documented and repaired in [Formalization Notes](#formalization-notes)). No
  endorsement by, or affiliation with, Karl Dilcher or Christophe Vignat is implied.

## Mathematical Scope

Every theorem, lemma, corollary, and numbered identity in compiled `arcsin11a.tex`
(`arXiv:2511.18032v1`, Sections 1–9) is formalized in `namespace Papers.arxiv_2511_18032` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **General power-series moment transformation (Section 2)**: For any power series
  $f(x) = \sum_{k=1}^\infty a_k \frac{x^k}{k}$ convergent on $(-R, R)$, we prove
  $\sum_{k=1}^\infty a_k \frac{x^{k+n}}{k+n} = f(x)x^n - n\int_0^x t^{n-1} f(t)\,dt$ (Theorem 2.1)
  and its unified even/odd parity specialization (Corollary 2.2), together with the generating
  series for $(\arcsin x)^m$ ($1 \le m \le 4$) on $[-1, 1]$ and the odd/even reciprocal-square sums
  $G(k) = \sum_{j=0}^{k-1} \frac{1}{(2j+1)^2}$ and $H(k) = \sum_{j=1}^{k-1} \frac{1}{(2j)^2}$.
- **Differential operator $\mathcal{D}$ (Section 4)**: The first-order linear differential operator
  $(\mathcal{D}F)(x) = xF(x) + (x^2 - 1)F'(x)$, its kernel $c / \sqrt{x^2 - 1}$ and logarithmic
  inverse of $1$ on $(1, \infty)$, the polynomial identity $\mathcal{D}(g_\nu^{(1)}) = f_\nu^{(1)}$
  on $\mathbb{R}$, and the solution characterizations of $\mathcal{D}F = x^{2\ell+1}$ and
  $\mathcal{D}F = x^{2\ell+2}$ (Lemma 4.1).
- **Moment integrals and infinite classes of central-binomial series for $(\arcsin x)^m$,
  $1 \le m \le 4$ (Sections 3, 5, 6, 7)**: Exact closed forms for
  $I_\nu^{(m)}(x) = \int_0^x t^\nu (\arcsin t)^m\,dt$ on $[-1, 1]$, infinite classes of even-$n$
  and odd-$n$ power series on $[-1, 1] \setminus \{0\}$, specializations at $x = 1$ (including the
  unified Gamma-binomial evaluation
  $\sum_{k=0}^\infty \frac{\binom{2k}{k}}{4^k(2k+n+1)} = \binom{n}{n/2}_\Gamma \frac{\pi}{2^{n+1}}$
  via `Real.gammaChoose` and Legendre's duplication formula) and at $x = 1/2$, and power-series tail
  transformations on $(-1, 1)$.
- **Asymptotic and compact-uniform limit expressions (Section 8)**: Asymptotic limits for $\pi$,
  $\pi^2$, $\pi^3$, and $\pi^4$ as $n \to \infty$ (Corollary 8.1), sharp two-sided central-binomial
  bounds $\frac{7}{8}\frac{4^k}{\sqrt{\pi k}} \le \frac{4^k}{\sqrt{\pi k}}(1 - \frac{1}{8k}) < \binom{2k}{k} < \frac{4^k}{\sqrt{\pi k}}$
  for $k \ge 1$, and convergence uniform on compact subsets of $(-1, 1)$ to $(1 - x^2)^{-1/2}$ and
  $\arcsin x / \sqrt{1 - x^2}$ (Corollary 8.2).
- **Hypergeometric identities (Section 9)**: Identifications with Mathlib's
  `ordinaryHypergeometric` (${}_2F_1$) and `Hypergeometric.generalized` (${}_3F_2$), the quadratic
  ${}_2F_1$ identity Corollary 9.1 on $|x| < 1$, Pfaff's transformation, and the ${}_3F_2$ linear
  combination / ${}_2F_1$ product identity Corollary 9.2 on the simultaneous power-series
  convergence domain $-1 < x < 1/2$, together with explicit logical equivalences to the even-$n$
  central-binomial series identities.

Six minor typographical or algebraic discrepancies in compiled displays (and their repaired
statements and counterexample witnesses) are documented in
[Formalization Notes](#formalization-notes) below.

## Section-to-Module Mapping

| Section | Mathematical Content | Lean 4 Module |
|:--- |:--- |:--- |
| Sections 1–2 | Generating series (1.1), (3.14)–(3.16), (6.1), (7.1); Theorem 2.1, Corollary 2.2; binomial identities (2.6) | `Papers/arxiv_2511_18032/PowerSeriesTransform.lean` |
| Section 3 (Lemma 3.1) & Section 4 | Moment integral $I_\nu^{(1)}(x)$ (Lemma 3.1); differential operator $\mathcal{D}$ and Lemma 4.1 | `Papers/arxiv_2511_18032/DifferentialOperator.lean` |
| Section 3 | First power $\arcsin x$: Theorem 3.2, Corollaries 3.3–3.5 | `Papers/arxiv_2511_18032/FirstPower.lean` |
| Section 5 | Second power $(\arcsin x)^2$: Lemma 5.1, Theorem 5.2, Corollaries 5.3–5.6 | `Papers/arxiv_2511_18032/SecondPower.lean` |
| Section 6 | Third power $(\arcsin x)^3$: Lemma 6.1, Theorem 6.2, Corollary 6.3 | `Papers/arxiv_2511_18032/ThirdPower.lean` |
| Section 7 | Fourth power $(\arcsin x)^4$: Lemma 7.1, Theorem 7.2, Corollary 7.3 | `Papers/arxiv_2511_18032/FourthPower.lean` |
| Section 8 | Limit expressions for $\pi, \pi^2, \pi^3, \pi^4$ (Corollary 8.1), central-binomial bounds (8.10), compact-uniform limits (Corollary 8.2) | `Papers/arxiv_2511_18032/LimitExpressions.lean` |
| Section 9 | Connections with ${}_2F_1$ and ${}_3F_2$: Corollary 9.1, Pfaff's transformation, Corollary 9.2 | `Papers/arxiv_2511_18032/HypergeometricSeries.lean` |
| Umbrella | Public re-export of all eight paper modules | `Papers/arxiv_2511_18032.lean` |

## Formalization Notes

This section records six minor typographical and algebraic discrepancies encountered while
formalizing Karl Dilcher and Christophe Vignat, *"Powers of the arcsine and infinite classes of
series involving central binomial coefficients"*, `arXiv:2511.18032v1` (`arcsin11a.tex`). All
section, theorem, corollary, and equation numbers below follow the compiled numbering of
`arXiv:2511.18032v1`. For each item, the Lean 4 formalization includes both the corrected identity
and a compiling counterexample witness on canonical real carriers satisfying all hypotheses of the
paper.

### 1. Section 3, Corollary 3.5, Eq. (3.13) (`arcsin11a.tex`, lines 347–353)

- **Printed statement (`arXiv:2511.18032v1`)**: For $|x| < 1$ and integers $n \ge 1$,
  $$2n\binom{2n}{n}\sum_{k=0}^\infty \frac{\binom{2k}{k}}{2k + 2n + 1}\left(\frac{x}{2}\right)^{2k + 2n + 1} = \sum_{j=n}^\infty \binom{2j}{j}\left(\frac{x}{2}\right)^{2j}.$$
- **Note**: In the derivation from Eq. (3.8) (lines 384–390), distributing
  $1 - \sqrt{1 - x^2}\bigl(\frac{1}{\sqrt{1 - x^2}} - \sum_{j=(m+1)/2}^\infty \binom{2j}{j}(x/2)^{2j}\bigr)$
  leaves the factor $\sqrt{1 - x^2}$ multiplying the tail series, and substituting the odd integer
  $m = 2n - 1$ ($n \ge 1$) into $m + 1$ yields $2n$ rather than $2n + 1$ in both the denominator
  and the exponent on the left-hand side.
- **Counterexample witness**: `Papers.arxiv_2511_18032.not_printed_eq_3_13_at_one_half` in
  `Papers/arxiv_2511_18032/FirstPower.lean` verifies at $n = 1$ and $x = 1/2$ that both series
  converge while the printed left-hand side and right-hand side are unequal.
- **Corrected identity**: `Papers.arxiv_2511_18032.mul_centralBinom_tsum_half_pow_even_eq_sqrt_mul_tail`
  (and `Papers.arxiv_2511_18032.hasSum_centralBinom_half_pow_even_eq_sqrt_mul_tail`) in
  `Papers/arxiv_2511_18032/FirstPower.lean` establishes, for all $|x| < 1$ and $n \ge 1$,
  $$2n\binom{2n}{n}\sum_{k=0}^\infty \frac{\binom{2k}{k}}{2k + 2n}\left(\frac{x}{2}\right)^{2k + 2n} = \sqrt{1 - x^2}\sum_{j=n}^\infty \binom{2j}{j}\left(\frac{x}{2}\right)^{2j}.$$

### 2. Section 5, Corollary 5.4, Eq. (5.15) (`arcsin11a.tex`, lines 573–577)

- **Printed statement (`arXiv:2511.18032v1`)**: For all integers $n \ge 0$,
  $$\frac{4^n}{\binom{2n}{n}}\sum_{k=1}^\infty \frac{4^k}{\binom{2k}{k}k(k + n)} = \pi^2 + \sum_{j=n+1}^\infty \frac{4^j}{\binom{2j}{j}j^2}.$$
- **Note**: Multiplying Eq. (5.13) at even index $2n$ by $2^{2n+1}/\binom{2n}{n}$ gives
  $\frac{\pi^2}{2} + \sum_{j=1}^n \frac{4^j}{\binom{2j}{j}j^2}$. Since
  $\sum_{j=1}^\infty \frac{4^j}{\binom{2j}{j}j^2} = 2(\arcsin 1)^2 = \frac{\pi^2}{2}$ by Eq. (1.1),
  expressing the finite sum via its infinite tail gives a minus sign rather than a plus sign before
  the tail sum (for instance, at $n = 0$ the left-hand side equals $\pi^2 / 2$ while the printed
  right-hand side equals $3\pi^2 / 2$).
- **Counterexample witness**: `Papers.arxiv_2511_18032.not_printed_eq_4_18` in
  `Papers/arxiv_2511_18032/SecondPower.lean` shows for every $n \in \mathbb{N}$ that both series
  converge and the printed formula with $+$ does not hold.
- **Corrected identity**: `Papers.arxiv_2511_18032.four_pow_div_centralBinom_mul_tsum_eq_pi_sq_sub_tail`
  (and `Papers.arxiv_2511_18032.hasSum_four_pow_div_centralBinom_mul_add`) in
  `Papers/arxiv_2511_18032/SecondPower.lean` proves, for all $n \ge 0$,
  $$\frac{4^n}{\binom{2n}{n}}\sum_{k=1}^\infty \frac{4^k}{\binom{2k}{k}k(k + n)} = \pi^2 - \sum_{j=n+1}^\infty \frac{4^j}{\binom{2j}{j}j^2}.$$

### 3. Section 5, Corollary 5.6, Eq. (5.17) (`arcsin11a.tex`, lines 623–629)

- **Printed statement (`arXiv:2511.18032v1`)**: For $|x| < 1$ and integers $n \ge 0$,
  $$\sum_{k=1}^\infty \frac{(2x)^{2k + 2n}}{\binom{2k}{k}k(2k + 2n)} = \sqrt{1 - x^2}\cdot\arcsin x\binom{2n}{n}\sum_{j=n}^\infty \frac{(2x)^{2j + 1}}{\binom{2j}{j}(2j + 1)}.$$
- **Note**: Substituting Eq. (3.15) and Eq. (1.1) into Eq. (5.11) at $2n$ cancels the
  $\arcsin^2 x$ terms, while replacing $\frac{1}{2}\sum_{j=1}^n \frac{(2x)^{2j}}{\binom{2j}{j}j^2}$
  by $\arcsin^2 x - \frac{1}{2}\sum_{j=n+1}^\infty \frac{(2x)^{2j}}{\binom{2j}{j}j^2}$ leaves an
  additional subtracted tail $-\frac{1}{2}\binom{2n}{n}\sum_{j=n+1}^\infty \frac{(2x)^{2j}}{\binom{2j}{j}j^2}$
  on the right-hand side (for instance, at $n = 0$ the left-hand side is $\arcsin^2 x$ whereas the
  printed right-hand side is $2\arcsin^2 x$).
- **Counterexample witness**: `Papers.arxiv_2511_18032.not_printed_eq_4_20_at_one_one_half` in
  `Papers/arxiv_2511_18032/SecondPower.lean` verifies at $n = 1$ and $x = 1/2$ that both series
  converge and the expression without the subtracted tail does not equal the left-hand side.
- **Corrected identity**: `Papers.arxiv_2511_18032.tsum_two_mul_pow_even_eq_tail_sub_tail` (and
  `Papers.arxiv_2511_18032.hasSum_two_mul_pow_even_eq_tail_sub_tail`) in
  `Papers/arxiv_2511_18032/SecondPower.lean` establishes, for all $|x| < 1$ and $n \ge 0$,
  $$\sum_{k=1}^\infty \frac{(2x)^{2k + 2n}}{\binom{2k}{k}k(2k + 2n)} = \binom{2n}{n}\left(\sqrt{1 - x^2}\cdot\arcsin x\sum_{j=n}^\infty \frac{(2x)^{2j + 1}}{\binom{2j}{j}(2j + 1)} - \frac{1}{2}\sum_{j=n+1}^\infty \frac{(2x)^{2j}}{\binom{2j}{j}j^2}\right).$$

### 4. Section 5, Corollary 5.6, Eq. (5.18) (`arcsin11a.tex`, lines 630–637)

- **Printed statement (`arXiv:2511.18032v1`)**: For $|x| < 1$ and integers $n \ge 0$,
  $$\frac{2n + 1}{2^{2n + 1}}\binom{2n}{n}\sum_{k=1}^\infty \frac{4^k}{\binom{2j}{j}}\cdot\frac{x^{2k + 2n + 1}}{2k + 2n + 1} = \sqrt{1 - x^2}\cdot\arcsin x\sum_{j=n+1}^\infty \binom{2j}{j}\left(\frac{x}{2}\right)^{2j} - 2\sum_{j=n+1}^\infty \frac{\binom{2j}{j}}{2j + 1}\left(\frac{x}{2}\right)^{2j + 1}.$$
- **Note**: On the left-hand side, $\binom{2j}{j}$ appears inside the $k$-sum in place of
  $\binom{2k}{k}k$ from Eq. (5.12) at odd index $2n + 1$. Replacing $\binom{2j}{j}$ by
  $\binom{2k}{k}$ alone without the factor $k$ in the denominator still differs from the right-hand
  side for $x \neq 0$.
- **Counterexample witness**: `Papers.arxiv_2511_18032.not_printed_eq_4_21_at_one_one_half` in
  `Papers/arxiv_2511_18032/SecondPower.lean` verifies at $n = 1$ and $x = 1/2$ that all three series
  converge and the left-hand side with denominator $\binom{2k}{k}$ (omitting $k$) does not equal
  the right-hand side.
- **Corrected identity**: `Papers.arxiv_2511_18032.odd_centralBinom_mul_tsum_pow_odd_eq_tail_sub_tail`
  (and `Papers.arxiv_2511_18032.hasSum_odd_centralBinom_mul_pow_odd_eq_tail_sub_tail`) in
  `Papers/arxiv_2511_18032/SecondPower.lean` proves, for all $|x| < 1$ and $n \ge 0$,
  $$\frac{2n + 1}{2^{2n + 1}}\binom{2n}{n}\sum_{k=1}^\infty \frac{4^k}{\binom{2k}{k}k}\cdot\frac{x^{2k + 2n + 1}}{2k + 2n + 1} = \sqrt{1 - x^2}\cdot\arcsin x\sum_{j=n+1}^\infty \binom{2j}{j}\left(\frac{x}{2}\right)^{2j} - 2\sum_{j=n+1}^\infty \frac{\binom{2j}{j}}{2j + 1}\left(\frac{x}{2}\right)^{2j + 1}.$$

### 5. Section 7, Theorem 7.2 Eq. (7.11) and Corollary 7.3 Eq. (7.13) (`arcsin11a.tex`, lines 954–968 and 1000–1006)

- **Printed statements (`arXiv:2511.18032v1`)**: For even $n \ge 0$, Eq. (7.11) displays the
  prefactor $\frac{\binom{n}{n/2}}{(2x)^n}$ on the right-hand side, and its $x = 1$ specialization
  Eq. (7.13) displays the prefactor $\frac{\binom{n}{n/2}}{2^{n+3}}$.
- **Note**: In the proof of Theorem 7.2 (lines 989–990), dividing
  $12\sum_{k=1}^\infty \frac{4^k H(k) x^{2k}}{\binom{2k}{k}k(2k + n)} = (\arcsin x)^4 - x^{-n} n I_{n-1}^{(4)}(x)$
  by $12$ on the even-$n$ branch introduces an additional factor of $1/2$, giving the prefactor
  $\frac{\binom{n}{n/2}}{2(2x)^n}$ in Eq. (7.11) and $\frac{\binom{n}{n/2}}{2^{n+4}}$ in Eq. (7.13)
  (at $n = 0$, for example, Eq. (7.1) gives
  $\sum_{k=1}^\infty \frac{4^k H(k) x^{2k}}{\binom{2k}{k}k(2k)} = \frac{(\arcsin x)^4}{12}$, half of
  the printed $\frac{(\arcsin x)^4}{6}$). The odd-$n$ formulas Eq. (7.12) and Eq. (7.14), as well
  as the asymptotic limit Eq. (8.4) in Corollary 8.1, hold as printed.
- **Counterexample witnesses**: `Papers.arxiv_2511_18032.not_printed_eq_6_11` (for every even
  $n \ge 0$ and nonzero $x \in [-1, 1]$) and `Papers.arxiv_2511_18032.not_printed_eq_6_13` (for
  every even $n \ge 0$) in `Papers/arxiv_2511_18032/FourthPower.lean`.
- **Corrected identities**: `Papers.arxiv_2511_18032.tsum_four_pow_evenHarmonicSq_even`,
  `Papers.arxiv_2511_18032.hasSum_four_pow_evenHarmonicSq_even`,
  `Papers.arxiv_2511_18032.tsum_four_pow_evenHarmonicSq_at_one_even`, and
  `Papers.arxiv_2511_18032.hasSum_four_pow_evenHarmonicSq_at_one_even` in
  `Papers/arxiv_2511_18032/FourthPower.lean`.

### 6. Section 9, Proof of Corollary 9.2, Intermediate Eq. (9.8) (`arcsin11a.tex`, lines 1266–1271)

- **Printed intermediate equation (`arXiv:2511.18032v1`)**:
  $${}_3F_2(1, 1, n + 1; \tfrac{3}{2}, n + 2; x^2) + \frac{1}{2n + 1}\,{}_3F_2(1, n + 1, n + 1; n + \tfrac{3}{2}, n + 2; x^2) = \frac{2n + 2}{2n + 1}\,{}_2F_1(\tfrac{1}{2}, \tfrac{1}{2}; \tfrac{3}{2}; x^2)\,{}_2F_1(1, n + 1; n + \tfrac{3}{2}; x^2).$$
- **Note**: Substituting Eqs. (9.4), (9.6), and (9.7) into Eq. (5.11) at $2n$ retains the factor
  $\sqrt{1 - x^2}$ on the right-hand side of Eq. (9.8). That $\sqrt{1 - x^2}$ factor was omitted in
  displaying Eq. (9.8), and then canceled in the next step (lines 1279–1283) against
  $\frac{1}{\sqrt{1 - x^2}}$ from Pfaff's transformation, so the headline statement Eq. (9.5) of
  Corollary 9.2 holds as printed on the simultaneous power-series convergence interval
  $-1 < x < 1/2$.
- **Counterexample witness**: `Papers.arxiv_2511_18032.not_printed_eq_8_14_at_zero_one_half` in
  `Papers/arxiv_2511_18032/HypergeometricSeries.lean` ($n = 0$, $x = 1/2$, with `Summable` proved
  for both ${}_3F_2$ series).
- **Corrected intermediate identity**: `Papers.arxiv_2511_18032.generalized_three_two_sq_combination_eq`
  (at $x^2$ for $|x| < 1$) and `Papers.arxiv_2511_18032.generalized_three_two_combination_eq`
  (for all $|u| < 1$) in `Papers/arxiv_2511_18032/HypergeometricSeries.lean`, leading to
  Corollary 9.2 in
  `Papers.arxiv_2511_18032.generalized_three_two_linear_comb_eq_mul_ordinaryHypergeometric` and
  `Papers.arxiv_2511_18032.generalized_three_two_linear_comb_eq_mul_generalized_two_one`.
