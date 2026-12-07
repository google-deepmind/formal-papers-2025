# Arrow-Chasing in Pascal's Triangle (`arXiv:2508.16388v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Regula Krapf, *Arrow-chasing in Pascal's triangle -- Visual proofs for
summation formulas involving binomial coefficients* (`arXiv:2508.16388v1`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Mathematical Content

All declarations reside in `namespace Papers.arxiv_2508_16388` and are stated directly on
canonical `Mathlib` types (`ℕ`, `ℤ`, `ℝ`, `ℂ`, `Nat.choose`, `Nat.fib`, `Int.fib`, `Finset.range`,
`Finset.Icc`, `Finset.Ico`). Rather than substituting standard algebraic inductions, the
formalization models the paper's two arrow-chasing weight-propagation operators directly:

1. **Additive upward row weight rule** (`rowWeightStep`, Section 2, Figure 5): replaces a weight
   sequence $a_k$ on row $n + 1$ by $a_k + a_{k + 1}$ on row $n$ while preserving the weighted row
   sum $\sum_{k=0}^{n+1} a_k \binom{n+1}{k} = \sum_{k=0}^n (a_k + a_{k+1}) \binom{n}{k}$, with
   iterated binomial expansion $(T^m a)_k = \sum_{j=0}^m \binom{m}{j} a_{k+j}$.
2. **Subtractive rightward column weight rule** (`colSubtractiveStep`, Section 3, Figure 13):
   propagates weights rightward across columns via the subtractive Pascal identity
   $\binom{n}{k} = \binom{n+1}{k+1} - \binom{n}{k+1}$, yielding both telescoping along a single
   column (`weighted_col_sum_telescoping`) and full-column invariance under boundary vanishing
   (`weighted_col_sum_subtractive_iterate`).

### Section-by-Section Mapping

| Paper Location (`Arrow_Chasing_arxiv.tex`) | Mathematical Result | Lean 4 Module & Declaration(s) |
|:--- |:--- |:--- |
| Introduction (lines 51–54) & Sec. 2 (line 194) | Pascal's rule, additive row weight rule `rowWeightStep`, iteration | `WeightRules`: `pascal_rule`, `rowWeightStep`, `weighted_row_sum_step`, `weighted_row_sum_iterate`, `rowWeightStep_iterate_eq_sum` |
| Sec. 3 (lines 708–718) | Subtractive Pascal rule, subtractive column weight rule `colSubtractiveStep`, telescoping | `WeightRules`: `pascal_subtractive_rule`, `colSubtractiveStep`, `weighted_col_sum_subtractive_step`, `weighted_col_sum_subtractive_iterate`, `weighted_col_sum_telescoping` |
| Sec. 1, Theorem 1 (line 97) | $\sum_{k=0}^n \binom{n}{k} = 2^n$ | `RowSums`: `row_sum` |
| Sec. 1, unnumbered half-row sums (line 120) | $\sum_k \binom{n}{2k} = \sum_k \binom{n}{2k+1} = 2^{n-1}$ ($n \ge 1$) | `RowSums`: `even_row_sum`, `odd_row_sum`, `half_row_sum_zero_counterexample`, `half_row_sum_real_zero_counterexample` |
| Sec. 1, Theorem 2 (line 146) | $\sum_{k=m}^n \binom{k}{m} = \binom{n+1}{m+1}$ ($m \le n$) | `RowSums`: `hockey_stick` |
| Sec. 2, Theorem 3 (line 212) | $\sum_{k=0}^n k \binom{n}{k} = n \cdot 2^{n-1}$ | `RowSums`: `weighted_row_sum` |
| Sec. 2, Theorem 4 (line 239) | $\sum_k k \binom{n}{2k} = n \cdot 2^{n-3}$, $\sum_k k \binom{n}{2k+1} = (n-2) \cdot 2^{n-3}$ | `RowSums`: `weighted_even_row_sum_real`, `weighted_odd_row_sum_real` ($n \ge 2$), `weighted_even_row_sum_real_ne_one` ($n \ne 1$); `weighted_even_row_sum`, `weighted_odd_row_sum` ($n \ge 3$ in $\mathbb{N}$) |
| Sec. 2, Theorem 5 (line 279) | Lagrange's identity $\sum_{k=0}^n \binom{n}{k}^2 = \binom{2n}{n}$ (repaired lower index; see `## Formalization Notes`) | `RowSums`: `lagrange_identity`, `lagrange_sum_from_one`, `lagrange_printed_lower_limit_counterexample`, `lagrange_printed_statement_false`, `lagrange_printed_statement_false_all` |
| Sec. 2, Theorem 6 (line 340) | Chu–Vandermonde $\sum_{k=0}^l \binom{n}{k}\binom{m}{l-k} = \binom{m+n}{l}$ | `RowSums`: `chu_vandermonde` |
| Sec. 2, Theorem 7 (line 346) | $\sum_{k=0}^n (-1)^k \binom{n}{k} = 0$ ($n > 0$) | `RowSums`: `alternating_row_sum` |
| Sec. 2, unnumbered alternating weighted row sum (line 392) | $\sum_{k=0}^n (-1)^k k \binom{n}{k} = 0$ ($n \ne 1$) | `RowSums`: `alternating_weighted_row_sum` ($n > 1$), `alternating_weighted_row_sum_ne_one` ($n \ne 1$), `alternating_weighted_row_sum_one_counterexample` |
| Sec. 2, Theorem 8 (line 427) | $\sum_{k=m}^n (-1)^k \binom{n}{k}\binom{k}{m} = 0$ ($m < n$) | `RowSums`: `alternating_binomial_row_sum` |
| Sec. 2, Theorem 9 (line 475) | $(a + b)^n = \sum_{k=0}^n \binom{n}{k} a^{n-k} b^k$ ($a, b \in \mathbb{C}$) | `RowSums`: `binomial_theorem_commSemiring`, `binomial_theorem` |
| Sec. 3, Theorem 10 (line 535) | $\sum_{k=m}^n k \binom{k}{m} = n\binom{n+1}{m+1} - \binom{n+1}{m+2}$ ($m < n$) | `ColumnSums`: `weighted_hockey_stick` |
| Sec. 3, Theorem 11 (line 591) | $\sum_{k=\max(l,m)}^n \binom{k}{l}\binom{k}{m} = \sum_{j=0}^l (-1)^j \binom{n+1}{m+j+1}\binom{n-j}{l-j}$ | `ColumnSums`: `generalized_weighted_hockey_stick` |
| Sec. 3, Theorem 12 (line 606) | $\sum_{k=m}^{n-l} \binom{k}{m}\binom{n-k}{l} = \binom{n+1}{l+m+1}$ ($l + m \le n$) | `ColumnSums`: `upside_down_chu_vandermonde` |
| Sec. 3, Theorem 13 (Boscarol's identity, line 653) | $\sum_{k=m}^n \binom{k}{m} 2^{n-k} + \sum_{k=n-m}^n \binom{k}{n-m} 2^{n-k} = 2^{n+1}$ ($m \le n$) | `ColumnSums`: `boscarol_identity` |
| Sec. 3, Theorem 14 (lines 701 & 763) | $\sum_{k=n}^{2n} (-1)^k \binom{k}{n}\binom{n}{k-n} = 1$ (column proof & row proof) | `SubtractiveColumnSums`: `alternating_column_row_product`, `alternating_column_row_product_row_proof` |
| Sec. 3, Knuth–Mateer identity (line 758) | $\sum_{k=p}^{p+n} (-1)^{p+n-k} \binom{k}{m}\binom{n}{k-p} = \binom{p}{m-n}$ | `SubtractiveColumnSums`: `knuth_mateer_identity`, `knuth_mateer_identity_general` |
| Sec. 4, Fibonacci row identity (line 773) | $\sum_{k=0}^n \binom{n}{k} F_k = F_{2n}$ | `RowSums`: `fibonacci_weighted_row_sum` |
| Sec. 4, *Fibonacci Quarterly* identity (lines 778–780) | $\sum_{k=0}^n \binom{m}{k} (-1)^{n+k} F_{m-2k} = \sum_{k=n}^{m-1} \binom{k}{n} F_{k-2n-1}$ | `RowSums`: `fibonacci_quarterly_challenge`, `fibonacci_quarterly_challenge_Icc` |

## Formalization Notes

* **Section 1 half-row sums (`Arrow_Chasing_arxiv.tex` line 120)**: The display writes
  $\sum_{k \ge 0} \binom{n}{2k} = \sum_{k \ge 0} \binom{n}{2k+1} = 2^{n-1}$ without writing
  $n \ge 1$ explicitly, although the accompanying prose (line 118) refers to "the row above".
  At $n = 0$, the even sum is $1$ while the odd sum is $0$ (and $2^{-1} = 1/2$ over $\mathbb{R}$),
  verified by `half_row_sum_zero_counterexample` and `half_row_sum_real_zero_counterexample`;
  `even_row_sum` and `odd_row_sum` formalize the sharp domain $n \ge 1$.
* **Section 2, Theorem 4 (`Arrow_Chasing_arxiv.tex` lines 239–244)**: The statement prints
  "For each $k \in \mathbb{N}$" (a quantifier typo for $n \in \mathbb{N}$) and omits the tacit
  domain bound $n \ge 2$ required when moving upward two rows to row $n - 2$ (line 273). Over
  $\mathbb{R}$, the even sum holds for $n \ne 1$ (`weighted_even_row_sum_real_ne_one`) and fails
  at $n = 1$ ($0 \ne 1/4$, `weighted_even_row_sum_real_one_counterexample`), while the odd sum
  fails at $n = 0$ ($0 \ne -1/4$, `weighted_odd_row_sum_real_zero_counterexample`) and $n = 1$
  ($0 \ne -1/4$, `weighted_odd_row_sum_real_one_counterexample`). Thus `weighted_even_row_sum_real`
  and `weighted_odd_row_sum_real` formalize both identities over $\mathbb{R}$ on the sharp joint
  domain $n \ge 2$, while `weighted_even_row_sum` and `weighted_odd_row_sum` give the
  natural-number statements for $n \ge 3$ where $2^{n-3}$ avoids truncated natural-number
  subtraction at $n = 2$ (`weighted_even_row_sum_nat_two_counterexample`).
* **Section 2, Theorem 5 (`Arrow_Chasing_arxiv.tex` line 281)**: The display equation of
  Theorem 5 prints the lower summation limit as $k = 1$:
  $$\sum_{k=1}^n \binom{n}{k}^2 = \binom{2n}{n}.$$
  Because $\binom{n}{0}^2 = 1$, omitting the $k = 0$ term gives
  $\sum_{k=1}^n \binom{n}{k}^2 = \binom{2n}{n} - 1$ for every $n \in \mathbb{N}$
  (`lagrange_sum_from_one`), so the printed equality fails for all $n \in \mathbb{N}$
  (`lagrange_printed_lower_limit_counterexample`, `lagrange_printed_statement_false`,
  `lagrange_printed_statement_false_all`). Both the paper's proof (line 287) and Figure 6
  (line 330, which includes $\binom{4}{0}$ with weight $1$) use $k = 0$; `lagrange_identity`
  formalizes the corrected $k = 0$ identity $\sum_{k=0}^n \binom{n}{k}^2 = \binom{2n}{n}$.
* **Section 2, Theorem 6 (`Arrow_Chasing_arxiv.tex` lines 340–343)**: Prints "For
  $i, m, n \in \mathbb{N}$ such that $l \le m, n$" (a variable-name typo $i$ for $l$).
  `chu_vandermonde` establishes the identity unconditionally for all $l, m, n \in \mathbb{N}$.
* **Section 2, alternating weighted row sum (`Arrow_Chasing_arxiv.tex` line 392)**: The display
  writes $\sum_{k=0}^n (-1)^k k \binom{n}{k} = 0$ without an explicit lower bound, while the
  proof (line 393) invokes Theorem 7 on row $n - 1$, which requires $n - 1 > 0$, i.e. $n > 1$.
  At $n = 1$, the sum equals $-1 \ne 0$ (`alternating_weighted_row_sum_one_counterexample`,
  `alternating_weighted_row_sum_printed_false`). `alternating_weighted_row_sum` formalizes the
  identity for $n > 1$, and `alternating_weighted_row_sum_ne_one` extends it to the sharp domain
  $n \ne 1$ (covering $n = 0$ as well).
* **Negative-index conventions (`Arrow_Chasing_arxiv.tex` lines 54, 758, 778–780)**: Following
  the paper's convention $\binom{n}{k} = 0$ for $k < 0$ (line 54), `knuth_mateer_identity_general`
  establishes the Knuth–Mateer identity for all $m, n, p \in \mathbb{N}$ (with
  `knuth_mateer_identity` specializing to $n \le m$). For the *Fibonacci Quarterly* identity
  quoted in Section 4 (lines 778–780), `fibonacci_quarterly_challenge` uses `Int.fib` and
  `Finset.Ico n m` across all $m, n \in \mathbb{N}$ (and `fibonacci_quarterly_challenge_Icc` uses
  `Finset.Icc n (m - 1)` for $m \ge 1$).

## Source & Attribution

* **Title**: Arrow-chasing in Pascal's triangle -- Visual proofs for summation formulas involving
  binomial coefficients
* **Author**: Regula Krapf
* **Source**: <https://arxiv.org/abs/2508.16388> (`arXiv:2508.16388v1`, submitted 2025-08-22,
  updated 2025-08-25)
* **Copyright**: Copyright © 2025 Regula Krapf, retained under the license below.
* **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
* **Warranty Disclaimer**: Provided without warranties of any kind, as set forth in Section 5 of
  the CC BY 4.0 Public License (<https://creativecommons.org/licenses/by/4.0/legalcode>).
* **Modification & Non-Endorsement Notice**: This Lean 4 formalization and accompanying
  documentation (`README.md`) are an AI-generated adaptation of the source preprint
  above; no endorsement by the original author is implied.
