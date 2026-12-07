# One inequality inspired by Erdős (`arXiv:2503.03469`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the paper *"One inequality inspired by Erdős"* by Barbora Batíková,
Tomáš J. Kepka, and Petr C. Němec.

## Formalization Notes

All definitions, numerical tables, fiber cardinalities, interval estimates, sign
classifications, extremal bounds, and prime/digit identities in Barbora Batíková, Tomáš J. Kepka,
and Petr C. Němec, *"One inequality inspired by Erdős"* (`arXiv:2503.03469`,
`main.tex`), hold as stated and are proved unconditionally under standard
Lean axioms. Routine Lean conventions—such as totalized division and truncated
subtraction on `ℕ` and `ℤ`, together with explicit positivity hypotheses—are handled directly in
the formal signatures without altering any mathematical statement.

Note on identifier naming: Lean declaration names such as `lemma2_*`, `lemma3`, `remark3_*`, and
`remark4_digit_identities` reflect the internal LaTeX labels (`L2`, `L3`, `R3`) in `main.tex`,
which compile in the PDF as **Lemma 1**, **Lemma 2**, **Remark 1**, and **Remark 2**,
respectively.

## Source & Attribution

- **Title**: *One inequality inspired by Erdős*
- **Author(s)**: Barbora Batíková, Tomáš J. Kepka, Petr C. Němec
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2503.03469 (`arXiv:2503.03469v1`); arXiv math.NT (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

For a positive integer $n \ge 1$, the paper defines three auxiliary integer sequences and their
combination:

- $z(n) = \lfloor (2n - 1)/3 \rfloor$, the largest integer $k$ with $3k < 2n$;
- $m(n) = \lfloor \sqrt{2n} \rfloor$, the largest integer $k$ with $k^2 \le 2n$;
- $r(n) = \lceil \log_2 n \rceil$, the least non-negative integer $k$ with $n \le 2^k$;
- $x(n) = z(n) - (r(n) + 1)m(n)$.

The formalization establishes all results of `main.tex`
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
external axioms or unproved assumptions:

1. **Core sequences, fiber cardinalities, and benchmark table**
   (`Papers.arxiv_2503_03469.Defs`): Galois adjunctions, monotonicity, exact positive-integer
   fiber sets and cardinalities (`Set.encard` and `Set.ncard`) for $z(n) = k$, $m(n) = k$, and
   $r(n) = k$, all $21$ benchmark values in Exercise 1 (`exercise1_table`), and the maximal
   constant-$(r, m)$ regime endpoints $b(a)$ and $k_{i+1}$.
2. **Interval expansion bounds and dyadic positivity**
   (`Papers.arxiv_2503_03469.Estimates`): two-sided monotonicity sandwich and upward/downward
   sign-propagation estimates (Lemma 1), maximality of $b(a)$ and monotonicity of $x$ on
   $[a, b(a)]$ together with step laws for $k_{i+1}$ (Lemma 2), and positivity of $x(n)$ on all
   dyadic intervals $(2^s, 2^{s+1}]$ with $s \ge 12$, yielding $x(n) > 0$ for every $n > 4096$
   along with the values at $n = 4096$ (Remark 1).
3. **Complete sign classification, global minimum, and threshold prime**
   (`Papers.arxiv_2503_03469.Classification`): exact characterization of zeros
   $\{436, 451, 529, 545, 546\}$, negative values, and positive values of $x(n)$, positivity for
   all $n \ge 547$, unboundedness above, the unique global minimum $x(129) = -59$ (with
   $x(n) \ge -58$ for $n \ne 129$) (Theorem 1(i)–(vi)), and the concluding remark (Remark 2)
   verifying that $547 = p_{101}$ is the least positivity threshold, that $547$ and $101$ are
   prime, and that their base-$10$ digit sums satisfy $1 + 0 + 1 = 2$, $5 + 4 + 7 = 16 = 2^4$,
   and $1 + 6 = 7$.

## Source-to-Module Mapping

| Source Reference (`main.tex`) | Mathematical Content | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Definitions (a)–(d) | Sequences $z(n), m(n), r(n), x(n)$ | `Defs.lean` | `z`, `m`, `r`, `x`, `le_z_iff`, `le_m_iff`, `r_le_iff` |
| Exercise 1 | Table of $21$ values of $x(n)$ | `Defs.lean` | `exercise1_table` |
| Level-set observation | Monotonicity & fiber cardinalities | `Defs.lean` | `z_mono`, `m_mono`, `r_mono`, `encard_z_eq_*`, `encard_m_eq_*`, `encard_r_eq` |
| Lemma 1 | Sandwich & sign-expansion bounds | `Estimates.lean` | `lemma2_i`, `lemma2_ii`, `lemma2_ii_eq`, `lemma2_iii`, `lemma2_iii_eq` |
| Lemma 2 | Maximal constant-$(r, m)$ endpoint $b(a)$ | `Estimates.lean` | `b`, `lemma3`, `a_le_b`, `b_pos`, `r_b`, `m_b`, `x_mono_on_b_interval` |
| Remark 1 | Dyadic bounds & $x(n) > 0$ for $n > 4096$ | `Estimates.lean` | `remark3_even`, `remark3_odd`, `remark3_interval`, `remark3_gt_4096`, `remark3_4096` |
| Theorem 1(i)–(iv) | Exact sign classification of $x(n)$ | `Classification.lean` | `theorem1_i`, `theorem1_ii`, `theorem1_iii`, `theorem1_iv` |
| Theorem 1(v) | Unboundedness above of $x(n)$ | `Classification.lean` | `theorem1_v`, `theorem1_v_unbounded`, `theorem1_v_forall_exists_lt` |
| Theorem 1(vi) | Regime sequence $k_{i+1}$ & minimum $x(129)=-59$ | `Estimates.lean`, `Classification.lean` | `kSeq`, `r_or_m_kSeq_succ`, `theorem1_vi`, `x_129`, `neg_58_le_x` |
| Remark 2 (Concluding Remark) | Threshold $547 = p_{101}$ & base-$10$ digits | `Classification.lean` | `isLeast_forall_pos_x`, `prime_547`, `prime_101`, `primeCounting_547`, `nth_prime_100`, `remark4_digit_identities` |
