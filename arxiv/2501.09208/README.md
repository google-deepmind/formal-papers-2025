# Formalization of `arXiv:2501.09208v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Christian Krattenthaler's paper *Refined
enumeration of two-rowed set-valued standard tableaux via two-coloured Motzkin paths*
(`arXiv:2501.09208v2`), exported through the umbrella module
[`Papers/arxiv_2501_09208.lean`](Papers/arxiv_2501_09208/).

All definitions, bijections, generating-function identities, Lagrange inversion extractions, main
enumeration theorems, counterexamples, and repaired statements are proved under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external
axioms.

## Source & Attribution

- **Title**: *Refined enumeration of two-rowed set-valued standard tableaux via two-coloured Motzkin paths*
- **Author(s)**: Christian Krattenthaler
- **Copyright**: Copyright © 2025 Christian Krattenthaler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.09208 (`arXiv:2501.09208v2`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

Every compiled definition, bijection, proposition, lemma, theorem, corollary, and remark in
`main.tex` (`arXiv:2501.09208v2`, Sections 1–10, lines 1–5509) is
formalized inside `namespace Papers.arxiv_2501_09208`:

- **Tableaux & Motzkin paths (Section 2)**: Set-valued standard tableaux on arbitrary skew Young
  diagrams (`YoungDiagram` from Mathlib/TauCeti), two-row shapes `(e + t, e) / (f, 0)`,
  two-coloured Motzkin paths, admissibility, the Figure 3 benchmark example, and the explicit
  bijection of **Lemma 8** (`lemma8Equiv` and cardinality corollaries).
- **Generating functions (Section 3)**: Word-level generating series, the quadratic functional
  equation for the two-coloured Motzkin generating function `M(z)`, walk generating functions,
  **Proposition 9** (straight-shape generating function and `x = y = α = 1` specialization), and
  **Proposition 10** (skew-shape generating functions for `t < f` and `f ≤ t`, plus `x = y = α = 1`
  specializations).
- **Lagrange inversion (Section 4)**: Formal Laurent-series Lagrange inversion (**Theorem 11**)
  built on `TauCeti.FormalCoordinate` and `TauCeti.LaurentSeries`, together with the Motzkin and
  trinomial coordinate substitutions.
- **Coefficient extractions (Sections 5–9)**: **Lemmas 12–14** (Section 5), **Lemmas 15–16**
  (Section 6), **Lemmas 17–18** via real differentiation in `α` at `α = 1` (Section 7),
  **Lemmas 19–28** (Section 8), and **Lemmas 29–36** (Section 9).
- **Main enumeration results (Sections 1 & 10)**: **Theorem 1** (`(1.1)`), **Corollaries 2–4**
  (`(1.2)`–`(1.4)`), **Theorem 5** (`(1.5)`), **Theorem 6** (`(1.6)`–`(1.7)`), **Theorem 7**
  (`(1.8)`–`(1.9)`), and **Remark `(1.10)`** (`t = f`), together with concrete intended-domain
  non-vacuity checks.

Seven minor compiled-source discrepancies were identified during formalization (in Theorem 1,
Corollaries 3–4, Lemma 16, Theorem 5, Lemma 20, Theorem 6 `(1.6)`, and Lemma 30 / Theorem 7
`(1.8)`); all seven remain unchanged in `arXiv:2501.09208v2`. For each discrepancy, both a formal
counterexample to the literal printed expression (under the paper's standing hypotheses) and the
sharp repaired theorem are proved; see [Formalization Notes](#formalization-notes) for full details
and exact source line citations.

## Module Map

| Module | Paper Section(s) | Main Contents |
|---|---|---|
| `TableauxMotzkin.lean` | Section 2 | `SkewSetValuedStandardTableau`, `SetValuedStandardTableau`, `TwoColMotzkinPath`, `AdmissibleMotzkinPath`, Figure 3 benchmark, **Lemma 8** |
| `MotzkinWords.lean` | Section 3 | `zchoose`, `invFact`, `motzkinGF`, quadratic equation for `M(z)`, `motzkinNoUmberZeroGF`, `admissibleMotzkinGF` |
| `WalkGeneratingFunctions.lean` | Section 3 | Walk generating functions between heights `f` and `t` |
| `AdmissibleDecompositions.lean` | Section 3 | First-up/first-down path decompositions for `f = 0` |
| `AdmissibleGeneratingFunctions.lean` | Section 3, 6 | **Proposition 9** (`(3.4)`) and `x = y = α = 1` specialization (`(6.1)`) |
| `SkewDecompositions.lean` | Section 3 | Skew-shape (`f ≥ 1`) path decompositions |
| `SkewGeneratingFunctions.lean` | Section 3, 9 | **Proposition 10** (`(3.9)`, `(3.10)`) and `x = y = α = 1` specializations (`(9.1)`, `(9.2)`) |
| `LagrangeInversion.lean` | Section 4 | **Theorem 11** (Lagrange inversion) and Motzkin/trinomial coordinates |
| `CoeffStraight.lean` | Section 5 | **Lemmas 12–14** (`coeff_U0_pow`, `coeff_straight_term2`, `coeff_straight_term3`) |
| `CoeffStraightSpec.lean` | Sections 6–7 | **Lemmas 15–18** (incl. repaired Lemma 16, printed Lemma 16 for `n ≥ 2`, counterexample) |
| `CoeffSkew.lean` | Section 8 | Shared skew extraction engines and **Lemmas 19–21** (incl. repaired Lemma 20 and counterexample) |
| `CoeffSkewPart2.lean` | Section 8 | **Lemmas 22–28** |
| `CoeffSkewCumul.lean` | Section 9 | **Lemmas 29–36** (incl. repaired Lemma 30 and counterexample) |
| `MainResultsStraight.lean` | Sections 1, 10 | **Theorem 1** (repaired + counterexample), **Corollary 2**, **Corollary 3** |
| `MainResultsStraightSpec.lean` | Sections 1, 10 | **Corollary 4** (repaired + printed + counterexample), **Theorem 5** (repaired + printed + counterexample) |
| `MainResultsSkew.lean` | Sections 1, 10 | **Theorem 6** (repaired `(1.6)` + counterexamples, verbatim `(1.7)`, non-vacuity examples) |
| `MainResultsSkewCumul.lean` | Sections 1, 10 | **Theorem 7** (repaired `(1.8)` + counterexamples, verbatim `(1.9)`), **Remark `(1.10)`** |

## Formalization Notes

All items below concern compiled claims in `main.tex`
(`arXiv:2501.09208v2`, lines 1–5509 up to `\enddocument`). Each discrepancy is minor and locally
repairable: in every case we commit a concrete counterexample theorem under the paper's standing
hypotheses together with the sharp repaired theorem (and, where applicable, the printed form on
its valid parameter range), all proved under standard Lean axioms inside
`namespace Papers.arxiv_2501_09208`.

1. **Section 1, Theorem 1, Eq. `(1.1)` (`main.tex:2049`, `arXiv:2501.09208v2`) — missing `d = 0`
   in the leading indicator.**
   - *Printed statement*: the leading term is written $\chi(e = 0)\binom{n - 1}{t - 1}$.
   - *Issue*: this term arises from Lemma 12 (`main.tex:3309–3314`), which extracts
     $[z^n]\bigl(\frac{z}{1 - x z}\bigr)^t = \binom{n - 1}{t - 1} x^{n - t} y^0 \alpha^0$, so its
     monomial contribution requires both $d = 0$ and $e = 0$. At $(n, t, c, d, e) = (2, 1, 0, 1, 0)$
     (satisfying $n \ge 1$ and $c + d + 2e + t = n$), there are $0$ tableaux of shape $(1, 0)$
     with $1$ entry in row $1$, whereas printed `(1.1)` evaluates to $1$.
   - *Formalization*: counterexample `Papers.arxiv_2501_09208.theorem1_printed_counterexample`;
     repaired statement with $\chi(d = 0 \land e = 0)$ in
     `Papers.arxiv_2501_09208.theorem1_straight_tableaux`.

2. **Section 1, Corollaries 3 & 4 (`main.tex:2110, 2125, 2128`, `arXiv:2501.09208v2`) — shape
   tuple ordering and `n = 1` boundary in Eqs. `(1.3)`–`(1.4)`.**
   - *Printed statement*: lines 2110 and 2125 write the straight shape as $(e, e + t)$ rather than
     the non-increasing partition $(e + t, e)$ used in Theorem 1, Corollary 2, Theorem 5, and
     Section 2 (`main.tex:2359`). In Eq. `(1.3)`, the third term contains a factor $1 / (n - 1)$.
     Additionally, Eq. `(1.4)` (`main.tex:2128`) writes the third term as $+\binom{n - 2}{t - 2}$,
     inherited from Lemma 16's binomial-symmetry rewrite.
   - *Issue*: (a) in Corollary 3, Eq. `(1.3)`, at $n = 1$ (with $m \ge 1$) the denominator $n - 1$
     vanishes, producing an indeterminate $0 / 0$ form even though the third summand is absent
     whenever $m \ge n$; guarding the third term with `if m < n` avoids division by zero at $n = 1$
     while recovering the literal printed expression for all $n \ge 2$; (b) in Corollary 4,
     Eq. `(1.4)`, for $n = 1$ and $t = 0$, the upper index $n - 2 = -1$ is negative, so symmetry
     $\binom{n - 2}{n - t} = \binom{n - 2}{t - 2}$ fails: the actual tableau count is $0$ (no
     straight two-row tableau with $1$ entry has equal row lengths), whereas printed `(1.4)` gives
     $1$.
   - *Formalization*: for Corollary 3 (`(1.3)`), all-$n \ge 1$ formula with the `if m < n`
     division-by-zero guard in `Papers.arxiv_2501_09208.corollary3_straight_tableaux_row0` and
     literal printed formula for all $2 \le n$ in
     `Papers.arxiv_2501_09208.corollary3_straight_tableaux_row0_ge_two`; for Corollary 4 (`(1.4)`),
     counterexample `Papers.arxiv_2501_09208.corollary4_printed_counterexample`, all-$n \ge 1$
     repaired formula with $+\binom{n - 2}{n - t}$ in
     `Papers.arxiv_2501_09208.corollary4_straight_tableaux_total`, and literal printed formula for
     all $n \ge 2$ in `Papers.arxiv_2501_09208.corollary4_straight_tableaux_total_printed`.

3. **Section 6, Lemma 16 (`main.tex:3755, 3797`, `arXiv:2501.09208v2`) — `n = 1` boundary in
   binomial symmetry.**
   - *Printed statement*: the final term is written $-\binom{n - 2}{t - 1}$ (`main.tex:3755`),
     obtained by rewriting $-\binom{n - 2}{n - t - 1}$ (`main.tex:3797`) via upper-index symmetry.
   - *Issue*: upper-index symmetry $\binom{n - 2}{n - t - 1} = \binom{n - 2}{t - 1}$ requires
     $n - 2 \ge 0$, i.e. $n \ge 2$. At $n = 1, t = 0$, the left-hand side equals $0$ while the
     printed right-hand side evaluates to $1$.
   - *Formalization*: counterexample `Papers.arxiv_2501_09208.lemma16_printed_counterexample`;
     repaired formula valid for all $n, t \in \mathbb{N}$ in
     `Papers.arxiv_2501_09208.coeff_straight_spec_term3`; literal printed formula for all
     $n \ge 2$ in `Papers.arxiv_2501_09208.coeff_straight_spec_term3_printed`.

4. **Section 1, Theorem 5, Eq. `(1.5)` (`main.tex:2141–2156`, `arXiv:2501.09208v2`) — nonempty
   domain condition and `n = 2` boundary.**
   - *Printed statement*: states Eq. `(1.5)` for all $n \ge 1, t \ge 0$, with $-\binom{n - 3}{t - 2}$
     in the numerator and $+\binom{n - 2}{t - 2}$ in the denominator.
   - *Issue*: (a) when $t > n$ or $(n, t) = (1, 0)$, the set of straight-shape tableaux with $n$
     entries and row-length difference $t$ is empty, so the expected value is undefined; (b) the
     numerator term $-\binom{n - 3}{t - 2}$ rewrites Lemma 18's $-\binom{n - 3}{n - t - 1}$ using
     symmetry at upper index $n - 3$, which requires $n \ge 3$. At $n = 2, t = 0$, there is a
     unique tableau (of shape $(1, 1)$), so the expected second-row length is $1$, whereas printed
     `(1.5)` evaluates to $0$.
   - *Formalization*: counterexample `Papers.arxiv_2501_09208.theorem5_printed_counterexample`;
     repaired formula on the entire nonempty domain ($n \ge 1, t \le n, (n, t) \ne (1, 0)$) with
     non-vanishing denominator in `Papers.arxiv_2501_09208.theorem5_expected_secondRow_length`;
     literal printed formula for all $n \ge 3, t \le n$ in
     `Papers.arxiv_2501_09208.theorem5_expected_secondRow_length_printed`.

5. **Section 8, Lemma 20 (`main.tex:4031–4044, 4153–4160`, `arXiv:2501.09208v2`) — mismatched
   factorial ratio in combining the two partial-fraction terms.**
   - *Printed statement*: combines the two partial-fraction terms into a single summand with
     factor $f$.
   - *Issue*: in lines 4153–4160 of the proof (before interchanging $c$ and $d$), the first term
     has factorial ratio $(n - c - 1)! / (n - c - d - e - 2)!$ whereas the second term carries
     $(n - c - f - 1)! / (n - c - d - e - f - 2)!$ (which after swapping $c \leftrightarrow d$
     gives denominator $(e - f + t - 1)!$ rather than $(e + t - 1)!$), so the two terms do not
     combine into a single summand. At $(n, f, t) = (7, 2, 1)$ and $(x, y, \alpha) = (0, 0, 1)$
     (selecting $(c, d, e) = (0, 0, 4)$), the left-hand side equals $7$ whereas the printed
     right-hand side evaluates to $6$.
   - *Formalization*: counterexample `Papers.arxiv_2501_09208.lemma20_printed_counterexample`;
     repaired two-term identity valid for all $n \ge 1, f \ge 1, t \ge 0$ in
     `Papers.arxiv_2501_09208.coeff_skew_lt_term2`.

6. **Section 1, Theorem 6, Eq. `(1.6)` for `t < f` (`main.tex:2169–2219`, `arXiv:2501.09208v2`) —
   leading indicator and propagation of Lemma 20.**
   - *Printed statement*: line 2170 writes the leading term as
     $\chi(t = 0 \text{ and } e = f)\binom{n - 1}{f - 1}$, and lines 2172–2173 and 2198–2199
     incorporate the uncombined terms arising from printed Lemma 20.
   - *Issue*: (a) the leading term comes from Lemma 19 applied to
     $\bigl(\frac{\alpha z}{1 - y z}\bigr)^{f - t}$, which contributes
     $\chi(c = 0 \land e = f - t)\binom{n - 1}{f - t - 1}$; printed `(1.6)` fails at
     $(n, f, t, c, d, e) = (1, 2, 1, 0, 0, 1)$ (actual count $1$, printed $0$) and at
     $(n, f, t, c, d, e) = (2, 1, 0, 1, 0, 1)$ (actual count $0$, printed $1$); (b) propagating
     printed Lemma 20 fails at $(n, f, t, c, d, e) = (6, 2, 1, 1, 0, 3)$ (actual count $35$,
     printed $34$). With repaired Lemma 20, the $t \cdot (n - 1)! (n - d - f - 1)! / \cdots$ term
     cancels completely and the second term simplifies to
     $-\frac{(n - 1)!}{(c + e + t)\,c!\,d!\,(e - f - 1)!\,(e + t - 1)!}$, matching Eq. `(1.7)`
     except for the leading boundary term. Eq. `(1.7)` (`t ≥ f`) holds verbatim as printed.
   - *Formalization*: counterexamples
     `Papers.arxiv_2501_09208.theorem6_lt_printed_counterexample_chi1`,
     `Papers.arxiv_2501_09208.theorem6_lt_printed_counterexample_chi2`, and
     `Papers.arxiv_2501_09208.theorem6_lt_printed_counterexample_lemma20`; repaired `(1.6)` in
     `Papers.arxiv_2501_09208.theorem6_skew_tableaux_lt`; verbatim `(1.7)` in
     `Papers.arxiv_2501_09208.theorem6_skew_tableaux_ge`.

7. **Section 9, Lemma 30 (`main.tex:4871–4884, 4902`, `arXiv:2501.09208v2`) and Section 1,
   Theorem 7, Eq. `(1.8)` for `t < f` (`main.tex:2269–2302`, `arXiv:2501.09208v2`) — exponent
   slip `(1 - z^t)` vs `(1 - z^{2t})` and leading indicator.**
   - *Printed statement*: in Lemma 30 line 4902, substituting $z \mapsto z M(z)$ into
     $\frac{1 - (z^2 M^2(z))^t}{1 - z^2 M^2(z)}$ is printed as $\frac{1 - z^t}{1 - z^2}$ instead
     of $\frac{1 - z^{2t}}{1 - z^2}$, changing the second lower binomial index from
     $n - k - 2t - 1$ to $n - k - t - 1$. In Theorem 7 `(1.8)` (`t < f`), line 2270 writes
     $\chi(t = 0)\binom{n - 1}{f - 1}$ instead of $\binom{n - 1}{f - t - 1}$ (from Lemma 12 with
     $f - t$), and lines 2274–2299 inherit printed Lemma 30.
   - *Issue*: in Lemma 30 at $(n, f, t) = (4, 2, 1)$, the left-hand side equals $5$ while the
     printed right-hand side equals $4$. In Theorem 7 `(1.8)`: at $(n, f, t) = (1, 2, 1)$, the
     actual tableau count is $1$ while printed `(1.8)` gives $0$; at $(n, f, t) = (4, 2, 1)$, the
     actual count is $15$, printed `(1.8)` gives $13$, and even with the leading term repaired it
     gives $14$. Using Lemma 12($f - t$) and repaired Lemma 30, all $k \ge f$ and $n - k - 2t - 1$
     terms cancel cleanly. Eq. `(1.9)` (`t ≥ f`) and Remark `(1.10)` (`t = f`) hold verbatim.
   - *Formalization*: counterexamples `Papers.arxiv_2501_09208.lemma30_printed_counterexample`,
     `Papers.arxiv_2501_09208.theorem7_lt_printed_counterexample_chi`, and
     `Papers.arxiv_2501_09208.theorem7_lt_printed_counterexample_lemma30`; repaired Lemma 30 in
     `Papers.arxiv_2501_09208.coeff_skew_cumul_lt_term3`; repaired `(1.8)` in
     `Papers.arxiv_2501_09208.theorem7_skew_tableaux_total_lt`; verbatim `(1.9)` and `(1.10)` in
     `Papers.arxiv_2501_09208.theorem7_skew_tableaux_total_ge` and
     `Papers.arxiv_2501_09208.remark_skew_tableaux_total_eq`.

**Implicit field-denominator hypotheses (Propositions 9 & 10):** In the paper, Propositions 9 and 10
are stated over formal indeterminates $x, y, \alpha$. When formalized over an arbitrary field $K$ in
$K\llparenthesis X \rrparenthesis$, the generating-function identities include explicit
nonzero-denominator hypotheses ensuring invertibility of the Laurent-series denominators:
`y ≠ 0 ∨ α ≠ 0` in Proposition 9 (`Papers.arxiv_2501_09208.admissibleMotzkinGF_zero_eq`) and
Proposition 10 for $f \le t$ (`Papers.arxiv_2501_09208.admissibleMotzkinGF_pos_ge_eq`), and
`x ≠ 0 ∨ α ≠ 0` in Proposition 10 for $t < f$
(`Papers.arxiv_2501_09208.admissibleMotzkinGF_pos_lt_eq`).
