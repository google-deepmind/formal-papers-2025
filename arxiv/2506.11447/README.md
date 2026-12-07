# Formalization of arXiv:2506.11447v1 — *Partitions with unique largest part and their generating functions*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below refer to the compiled source `JIS.tex` (`arXiv:2506.11447v1`).

---

### 1. Missing `- 1` Constant Term in Theorem 5

- **Source location**: `JIS.tex`, lines 89–92 and 198–202.
- **Printed statement**:
  $$\sum_{n=0}^{\infty} \rho_3(n) q^n = (-q^2, -q^4; q^6)_{\infty} - \frac{q^2}{1 - q^2} + \frac{q^6}{1 - q^6}.$$
- **Note**:
  In lines 199–200, the proof rewrites $\sum_{n \ge 1} dp_3(n) q^{2n}$ as $(-q^2, -q^4; q^6)_\infty$, omitting the $n = 0$ term $dp_3(0) q^0 = 1$. Since $\rho_3(0) = 0$ while the printed right-hand side evaluates to $1$ at $q = 0$, the printed right-hand side exceeds the true generating function by $+1$ for every $q$ with $\lVert q \rVert < 1$:
  $$\left(\sum_{n=0}^{\infty} \rho_3(n) q^n\right) - \left((-q^2, -q^4; q^6)_{\infty} - \frac{q^2}{1 - q^2} + \frac{q^6}{1 - q^6}\right) = -1.$$
- **Compiling Lean counterexamples** ([`Counterexamples.lean`](Papers/arxiv_2506_11447/Counterexamples.lean)):
  - `Papers.arxiv_2506_11447.tsum_uniqueLargestModThreeDistinctCount_sub_unadjusted`: proves that LHS $-$ printed RHS $= -1$ for every complete normed field `𝕜` and every `q : 𝕜` with `‖q‖ < 1`.
  - `Papers.arxiv_2506_11447.tsum_uniqueLargestModThreeDistinctCount_ne_unadjusted`: proves strict inequality for every `q` with `‖q‖ < 1`.
  - `Papers.arxiv_2506_11447.counterexample_modThree_unadjusted_half`: concrete witness at `q = 1 / 2 : ℝ`.
  - `Papers.arxiv_2506_11447.not_forall_abs_lt_one_modThree_unadjusted`: negates the universal `∀ q : ℝ, |q| < 1 → ...` statement.
- **Repaired Lean statements** ([`AnalyticGeneratingFunctions.lean`](Papers/arxiv_2506_11447/AnalyticGeneratingFunctions.lean), [`FormalGeneratingFunctions.lean`](Papers/arxiv_2506_11447/FormalGeneratingFunctions.lean)):
  - `Papers.arxiv_2506_11447.hasSum_uniqueLargestModThreeDistinctCount`,
    `Papers.arxiv_2506_11447.tsum_uniqueLargestModThreeDistinctCount`,
    `Papers.arxiv_2506_11447.tsum_real_uniqueLargestModThreeDistinctCount`,
    `Papers.arxiv_2506_11447.uniqueLargestModThreeDistinctSeries_eq_expand_sub`, and
    `Papers.arxiv_2506_11447.uniqueLargestModThreeDistinctSeries_eq_tprod_sub`
    prove the exact formula with the missing `- 1` included:
    $$\sum_{n=0}^{\infty} \rho_3(n) q^n = (-q^2, -q^4; q^6)_{\infty} - \frac{q^2}{1 - q^2} + \frac{q^6}{1 - q^6} - 1.$$

---

### 2. Missing `- 1` Constant Term in Theorem 6

- **Source location**: `JIS.tex`, lines 94–97 and 214–220.
- **Printed statement**:
  $$\sum_{n=0}^{\infty} \rho_6(n) q^n = \frac{1}{(q^2, q^{10}; q^{12})_{\infty}} - \frac{q^2 + q^{10}}{1 - q^{12}}.$$
- **Note**:
  In lines 218–219, the proof rewrites $\sum_{n \ge 1} p_6(n) q^{2n}$ as $\frac{1}{(q^2, q^{10}; q^{12})_\infty}$, omitting the $n = 0$ term $p_6(0) q^0 = 1$. Since $\rho_6(0) = 0$ while the printed right-hand side evaluates to $1$ at $q = 0$, the printed right-hand side exceeds the true generating function by $+1$ for every $q$ with $\lVert q \rVert < 1$:
  $$\left(\sum_{n=0}^{\infty} \rho_6(n) q^n\right) - \left(\frac{1}{(q^2, q^{10}; q^{12})_{\infty}} - \frac{q^2 + q^{10}}{1 - q^{12}}\right) = -1.$$
  In addition, line 214 prints $n \not\equiv \pm 6$ and $n \equiv \pm 6$ inside the index conditions where $n \not\equiv \pm 1 \pmod 6$ and $n \equiv \pm 1 \pmod 6$ are intended (matching the $\frac{q^2 + q^{10}}{1 - q^{12}}$ sum over $n \equiv 1, 5 \pmod 6$).
- **Compiling Lean counterexamples** ([`Counterexamples.lean`](Papers/arxiv_2506_11447/Counterexamples.lean)):
  - `Papers.arxiv_2506_11447.tsum_uniqueLargestModSixCount_sub_unadjusted`: proves that LHS $-$ printed RHS $= -1$ for every complete normed field `𝕜` and every `q : 𝕜` with `‖q‖ < 1`.
  - `Papers.arxiv_2506_11447.tsum_uniqueLargestModSixCount_ne_unadjusted`: proves strict inequality for every `q` with `‖q‖ < 1`.
  - `Papers.arxiv_2506_11447.counterexample_modSix_unadjusted_half`: concrete witness at `q = 1 / 2 : ℝ`.
  - `Papers.arxiv_2506_11447.not_forall_abs_lt_one_modSix_unadjusted`: negates the universal `∀ q : ℝ, |q| < 1 → ...` statement.
- **Repaired Lean statements** ([`Peeling.lean`](Papers/arxiv_2506_11447/Peeling.lean), [`AnalyticGeneratingFunctions.lean`](Papers/arxiv_2506_11447/AnalyticGeneratingFunctions.lean), [`FormalGeneratingFunctions.lean`](Papers/arxiv_2506_11447/FormalGeneratingFunctions.lean)):
  - `Papers.arxiv_2506_11447.uniqueLargestModSixCount_two_mul`,
    `Papers.arxiv_2506_11447.hasSum_uniqueLargestModSixCount`,
    `Papers.arxiv_2506_11447.tsum_uniqueLargestModSixCount`,
    `Papers.arxiv_2506_11447.tsum_real_uniqueLargestModSixCount`,
    `Papers.arxiv_2506_11447.uniqueLargestModSixSeries_eq_expand_sub`, and
    `Papers.arxiv_2506_11447.uniqueLargestModSixSeries_eq_tprod_sub`
    prove the exact formula with the `n % 6 = 1 ∨ n % 6 = 5` condition and missing `- 1` included:
    $$\sum_{n=0}^{\infty} \rho_6(n) q^n = \frac{1}{(q^2, q^{10}; q^{12})_{\infty}} - \frac{q^2 + q^{10}}{1 - q^{12}} - 1.$$

---

### 3. Table 1 Fourth-Row Entry in Example 7

- **Source location**: `JIS.tex`, lines 159–187 (`\label{table1}`, specifically line 179).
- **Printed entry**:
  In the table for $n = 8$, the fourth row prints $\rho_{od}(10) = 2$ alongside the partition $4 + 3 + 1$ of $8$ (and OEIS sequence A357457, number of partitions of $m = n/2$ into two or more distinct odd parts).
- **Note**:
  Every partition in $\Lambda_{od}(n)$ has even total sum $2\ell$ where $\ell$ is the unique largest part.
  - For $n = 8$ ($\ell = 4$), the only partition of $4$ into at least two distinct odd parts is $3 + 1$, so $\Lambda_{od}(8) = \{4 + 3 + 1\}$ and $\rho_{od}(8) = 1$ (matching the single partition $4 + 3 + 1$ listed in the second column).
  - For $n = 10$ ($\ell = 5$), the odd distinct partitions of $5$ are only the single-part partition $5$, leaving zero partitions into two or more distinct odd parts, so $\Lambda_{od}(10) = \emptyset$ and $\rho_{od}(10) = 0 \ne 2$. (At $n = 16$, $\ell = 8$, $7 + 1$ and $5 + 3$ give $\rho_{od}(16) = 2$.)
- **Compiling Lean verification** ([`Examples.lean`](Papers/arxiv_2506_11447/Examples.lean), [`Counterexamples.lean`](Papers/arxiv_2506_11447/Counterexamples.lean)):
  - `Papers.arxiv_2506_11447.uniqueLargestOddDistincts_eight_eq_singleton` and
    `Papers.arxiv_2506_11447.uniqueLargestOddDistinctCount_eight`: prove $\Lambda_{od}(8) = \{4 + 3 + 1\}$ and $\rho_{od}(8) = 1$.
  - `Papers.arxiv_2506_11447.uniqueLargestOddDistincts_ten_eq_empty` and
    `Papers.arxiv_2506_11447.uniqueLargestOddDistinctCount_ten`: prove $\Lambda_{od}(10) = \emptyset$ and $\rho_{od}(10) = 0$.
  - `Papers.arxiv_2506_11447.table_one_oddDistinct_discrepancy`: bundles `uniqueLargestOddDistinctCount 8 = 1 ∧ uniqueLargestOddDistinctCount 10 = 0 ∧ uniqueLargestOddDistinctCount 8 ≠ 2 ∧ uniqueLargestOddDistinctCount 10 ≠ 2`.

---

### 4. Sequence Offsets and Omitted Zeros in Remark 8

- **Source location**: `JIS.tex`, lines 222–229 (Remark 8).
- **Printed statement**:
  - Sequence 1 (described as $\rho_3(n)$): $\langle 1, 1, 1, 2, 2, 2, 3, 3, 4, 6, 6, 7, 9, 9, 11, 14, 15, 17, 20, 22, 25, 30, 33, 37, 42, \ldots \rangle$.
  - Sequence 2 (described as $\rho_6(n)$): $\langle 1, 1, 1, 1, 1, 2, 2, 3, 3, 4, 4, 6, 6, 8, 9, 10, 11, 14, 15, 18, 20, 23, 25, 30, 33, \ldots \rangle$.
- **Note**:
  Both sequences omit all zero entries (at odd $n$ and at small even $n$ where $\rho_3(2m) = 0$ for $m \in \{0, 1, 2, 4\}$ and $\rho_6(2m) = 0$ for $m \in \{0, 1\}$), and each prepends an extra leading `1` arising from the $q^0$ term of the unadjusted generating functions in Items 1–2 above:
  - The positive values of $\rho_3(2m)$ for $0 \le m \le 27$ are $\langle 1, 1, 2, 2, 2, 3, 3, 4, 6, 6, 7, 9, 9, 11, 14, 15, 17, 20, 22, 25, 30, 33, 37, 42 \rangle$ (with $m = 28$ giving $46$); prepending the $q^0$ term $1$ produces Sequence 1.
  - The positive values of $\rho_6(2m)$ for $0 \le m \le 25$ are $\langle 1, 1, 1, 1, 2, 2, 3, 3, 4, 4, 6, 6, 8, 9, 10, 11, 14, 15, 18, 20, 23, 25, 30, 33 \rangle$ (with $m = 26$ giving $38$); prepending the $q^0$ term $1$ produces Sequence 2.
- **Compiling Lean verification** ([`Counterexamples.lean`](Papers/arxiv_2506_11447/Counterexamples.lean)):
  - `Papers.arxiv_2506_11447.map_uniqueLargestModThreeDistinctCount_two_mul_range` and `Papers.arxiv_2506_11447.filter_pos_map_uniqueLargestModThreeDistinctCount_two_mul`: verify $\rho_3(2m)$ for $0 \le m \le 27$ (and positive entries for $0 \le m \le 28$) alongside $\rho_3(0) = 0$.
  - `Papers.arxiv_2506_11447.map_uniqueLargestModSixCount_two_mul_range` and `Papers.arxiv_2506_11447.filter_pos_map_uniqueLargestModSixCount_two_mul`: verify $\rho_6(2m)$ for $0 \le m \le 25$ (and positive entries for $0 \le m \le 26$) alongside $\rho_6(0) = 0$.

## Source & Attribution

- **Title**: *Partitions with unique largest part and their generating functions*
- **Authors**: H. Kaur and M. Rana
- **Copyright**: Copyright © 2025 H. Kaur and M. Rana (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: [arXiv:2506.11447v1](https://arxiv.org/abs/2506.11447) (`arXiv:2506.11447v1`; staged TeX `JIS.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0 ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode)), the source work and this adapted formalization are provided "as-is" without warranties or representations of any kind.
- **Adaptation & Modification Notice**: This Lean 4 formalization (`Papers/arxiv_2506_11447.lean`, `Papers/arxiv_2506_11447/*.lean`, and `README.md`) is an AI-generated adaptation translating the mathematical definitions, statements, and proofs of the source preprint into Lean 4 (`v4.36.0`, `module` system). Statement discrepancies in the constant terms of Theorems 5 and 6, the fourth row of Table 1 in Example 7, and the sequence offsets of Remark 8 are documented with compiling Lean counterexamples and repaired statements in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Scope

- **Umbrella module**: `Papers.arxiv_2506_11447` ([`Papers/arxiv_2506_11447.lean`](Papers/arxiv_2506_11447/))
- **Namespace**: All declarations live strictly in `Papers.arxiv_2506_11447`.
- **Reused foundations**:
  - `Mathlib`: `Nat.Partition`, `Nat.Partition.distincts`, `Nat.Partition.odds`, `Nat.Partition.oddDistincts`, `Nat.Partition.restricted`, `PowerSeries`, and `PowerSeries.WithPiTopology`.
  - `TauCeti`: `TauCeti.qPochhammerInf`, infinite product convergence on $\lVert q \rVert < 1$, and partition small-number characterizations (`TauCeti.Combinatorics.Enumerative.Partition.Small`).
  - `PaperLib`:
    - `PaperLib.Combinatorics.Enumerative.PartitionStats`: `Nat.Partition.largestPart` and extremal bounds.
    - `PaperLib.Combinatorics.Enumerative.Partition`: `Nat.Partition.partitionSeries` and Euler's pentagonal reciprocity.
    - `PaperLib.Combinatorics.Enumerative.WeightedPartition` and `WeightedPartitionAnalytic`: weighted partition generating functions and unit-disk convergence.
    - `PaperLib.Combinatorics.SchurPartition.ModSix`: `Nat.Partition.modSixOneOrFive` and Schur's modulo-`6` partition theorem.
    - `PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer` and `PaperLib.Analysis.QCalculus.{QGauss,Summation}`: $q$-Pochhammer product factorizations and Euler identities on $\lVert q \rVert < 1$.
- **Completeness Status**: All formalized theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero extra axioms. Every formalizable statement, proof, example, and remark in `JIS.tex` is covered, subject to the documented statement discrepancies in `## Formalization Notes`.

## Module Inventory

| Module | Lines | Scope |
|:--- | ---: |:--- |
| [`Papers.arxiv_2506_11447`](Papers/arxiv_2506_11447/) | 120 | Top-level umbrella re-exporting all submodules |
| [`Basic.lean`](Papers/arxiv_2506_11447/Basic.lean) | 531 | Predicates (`IsUniqueLargestSum`), `Finset`s, counting functions $\rho, \rho_d, \rho_o, \rho_{od}, \rho_3, \rho_6$, vanishing at `0` and odd integers, partition-count upper bounds |
| [`Peeling.lean`](Papers/arxiv_2506_11447/Peeling.lean) | 531 | Master peeling bijection `uniqueLargestEquiv`, even-argument recurrence formulas in `ℕ` and `[Ring R]`, OEIS multi-part (`2 ≤ q.parts.card`) characterizations, Euler--Schur equinumerosity |
| [`Examples.lean`](Papers/arxiv_2506_11447/Examples.lean) | 402 | Concrete `n = 10` membership examples/non-examples and `n = 8, 10` Table 1 counting benchmarks and exact partition sets |
| [`FormalQSeriesBridge.lean`](Papers/arxiv_2506_11447/FormalQSeriesBridge.lean) | 355 | Formal `PowerSeries` distinct-restricted Euler product, proof of `dp_3(m) = p_6(m)`, and weighted-partition bridge |
| [`AnalyticQSeriesBridge.lean`](Papers/arxiv_2506_11447/AnalyticQSeriesBridge.lean) | 708 | Analytic convergence helpers, distinct-restricted Euler product, even-power (`q ^ (2 * m)`) `HasSum`/`tsum` identities, and geometric subtraction series on `‖q‖ < 1` |
| [`AnalyticGeneratingFunctions.lean`](Papers/arxiv_2506_11447/AnalyticGeneratingFunctions.lean) | 328 | Analytic (`HasSum`, `Summable`, `tsum` over complete normed fields and `ℝ`) generating functions for Theorems 1–4 and amended Theorems 5–6 |
| [`FormalGeneratingFunctions.lean`](Papers/arxiv_2506_11447/FormalGeneratingFunctions.lean) | 797 | Formal `PowerSeries` series definitions, `PowerSeries.expand`, and infinite `tprod` identities for Theorems 1–4 and amended Theorems 5–6 |
| [`Counterexamples.lean`](Papers/arxiv_2506_11447/Counterexamples.lean) | 569 | Constant-term (`-1`) discrepancy counterexamples (`q = 1 / 2` and `∀ |q| < 1`), difference `ρ_6 - ρ_3`, Table 1 verification, and Remark 8 dynamic-programming checks |
| **Total (`Papers/arxiv-2506.11447*`)** | **4,341** | |

## Source-to-Lean Correspondence

| Source Location (`JIS.tex`) | Paper Content | Lean Module & Key Declarations (`Papers.arxiv_2506_11447.*`) |
|:--- |:--- |:--- |
| Sec. 1 (lines 61–63) | Definition of $\Lambda$, `n = 10` examples (`5+4+1`, `5+3+2`, `5+2+2+1`) and non-examples (`9+1`, `8+2`, `7+3`), even total sum $2\ell$ | [`Basic.lean`](Papers/arxiv_2506_11447/Basic.lean), [`Examples.lean`](Papers/arxiv_2506_11447/Examples.lean): `IsUniqueLargestSum`, `isUniqueLargestSum_iff_two_mul`, `IsUniqueLargestSum.even`, `uniqueLargestCount`, `mem_uniqueLargestPartitions_ten_*`, `notMem_uniqueLargestPartitions_ten_*` |
| Sec. 1–2, Thm. 1 (`\label{theorem1}`, lines 64–67, 99–108) | $\sum_{n \ge 0} \rho(n) q^n = \frac{1}{(q^2; q^2)_\infty} - \frac{1}{1 - q^2}$ and peeling $\rho(2m) = p(m) - 1$ | [`Peeling.lean`](Papers/arxiv_2506_11447/Peeling.lean), [`AnalyticGeneratingFunctions.lean`](Papers/arxiv_2506_11447/AnalyticGeneratingFunctions.lean), [`FormalGeneratingFunctions.lean`](Papers/arxiv_2506_11447/FormalGeneratingFunctions.lean): `uniqueLargestEquiv`, `uniqueLargestCount_two_mul`, `hasSum_uniqueLargestCount`, `tsum_real_uniqueLargestCount`, `uniqueLargestSeries_eq_expand_sub`, `uniqueLargestSeries_eq_tprod_sub` |
| Sec. 1–2, Thm. 2 (`\label{theorem2}`, lines 75–78, 109–123) | $\sum_{n \ge 0} \rho_d(n) q^n = (-q^2; q^2)_\infty - \frac{1}{1 - q^2}$ and $\rho_d(2m) = d(m) - 1$ | [`Peeling.lean`](Papers/arxiv_2506_11447/Peeling.lean), [`AnalyticGeneratingFunctions.lean`](Papers/arxiv_2506_11447/AnalyticGeneratingFunctions.lean), [`FormalGeneratingFunctions.lean`](Papers/arxiv_2506_11447/FormalGeneratingFunctions.lean): `uniqueLargestDistinctCount_two_mul`, `hasSum_uniqueLargestDistinctCount`, `tsum_real_uniqueLargestDistinctCount`, `uniqueLargestDistinctSeries_eq_tprod_sub` |
| Sec. 1–2, Thm. 3 (`\label{theorem3}`, lines 79–82, 124–141) | $\sum_{n \ge 0} \rho_o(n) q^n = \frac{1}{(q^2; q^4)_\infty} - \frac{q^2}{1 - q^4} - 1$ | [`Peeling.lean`](Papers/arxiv_2506_11447/Peeling.lean), [`AnalyticGeneratingFunctions.lean`](Papers/arxiv_2506_11447/AnalyticGeneratingFunctions.lean), [`FormalGeneratingFunctions.lean`](Papers/arxiv_2506_11447/FormalGeneratingFunctions.lean): `uniqueLargestOddCount_two_mul`, `hasSum_uniqueLargestOddCount`, `tsum_real_uniqueLargestOddCount`, `uniqueLargestOddSeries_eq_tprod_sub` |
| Sec. 1–2, Thm. 4 (`\label{theorem3a}`, lines 83–86, 142–158) | $\sum_{n \ge 0} \rho_{od}(n) q^n = (-q^2; q^4)_\infty - \frac{q^2}{1 - q^4} - 1$ | [`Peeling.lean`](Papers/arxiv_2506_11447/Peeling.lean), [`AnalyticGeneratingFunctions.lean`](Papers/arxiv_2506_11447/AnalyticGeneratingFunctions.lean), [`FormalGeneratingFunctions.lean`](Papers/arxiv_2506_11447/FormalGeneratingFunctions.lean): `uniqueLargestOddDistinctCount_two_mul`, `hasSum_uniqueLargestOddDistinctCount`, `tsum_real_uniqueLargestOddDistinctCount`, `uniqueLargestOddDistinctSeries_eq_tprod_sub` |
| Sec. 2, Ex. 7 (`\label{table1}`, lines 159–187) | Evaluations at $n = 8$ ($\rho(8) = 4, \rho_d(8) = 1, \rho_o(8) = 2, \rho_{od}(8) = 1$), exact listed partition sets, and OEIS multi-part interpretations | [`Peeling.lean`](Papers/arxiv_2506_11447/Peeling.lean), [`Examples.lean`](Papers/arxiv_2506_11447/Examples.lean), [`Counterexamples.lean`](Papers/arxiv_2506_11447/Counterexamples.lean): `uniqueLargestCount_two_mul_eq_card_two_le_parts`, `uniqueLargestCount_eight`, `uniqueLargestDistinctCount_eight`, `uniqueLargestOddCount_eight`, `uniqueLargestOddDistinctCount_eight`, `uniqueLargestPartitions_eight_eq`, `uniqueLargestDistincts_eight_eq`, `uniqueLargestOdds_eight_eq`, `table_one_oddDistinct_discrepancy` |
| Sec. 1–2, Thm. 5 (`\label{theorem4}`, lines 89–92, 189–202) | Repaired $\sum_{n \ge 0} \rho_3(n) q^n = (-q^2, -q^4; q^6)_\infty - \frac{q^2}{1 - q^2} + \frac{q^6}{1 - q^6} - 1$ and counterexamples to unadjusted formula | [`AnalyticGeneratingFunctions.lean`](Papers/arxiv_2506_11447/AnalyticGeneratingFunctions.lean), [`FormalGeneratingFunctions.lean`](Papers/arxiv_2506_11447/FormalGeneratingFunctions.lean), [`Counterexamples.lean`](Papers/arxiv_2506_11447/Counterexamples.lean): `hasSum_uniqueLargestModThreeDistinctCount`, `tsum_real_uniqueLargestModThreeDistinctCount`, `uniqueLargestModThreeDistinctSeries_eq_tprod_sub`, `tsum_uniqueLargestModThreeDistinctCount_sub_unadjusted`, `counterexample_modThree_unadjusted_half` |
| Sec. 1–2, Thm. 6 (`\label{theorem5}`, lines 94–97, 204–220) | Repaired $\sum_{n \ge 0} \rho_6(n) q^n = \frac{1}{(q^2, q^{10}; q^{12})_\infty} - \frac{q^2 + q^{10}}{1 - q^{12}} - 1$ and counterexamples to unadjusted formula | [`AnalyticGeneratingFunctions.lean`](Papers/arxiv_2506_11447/AnalyticGeneratingFunctions.lean), [`FormalGeneratingFunctions.lean`](Papers/arxiv_2506_11447/FormalGeneratingFunctions.lean), [`Counterexamples.lean`](Papers/arxiv_2506_11447/Counterexamples.lean): `hasSum_uniqueLargestModSixCount`, `tsum_real_uniqueLargestModSixCount`, `uniqueLargestModSixSeries_eq_tprod_sub`, `tsum_uniqueLargestModSixCount_sub_unadjusted`, `counterexample_modSix_unadjusted_half`, `qPochhammerInf_modThree_eq_inv_modSix` |
| Sec. 2, Remark 8 (lines 222–229) | Verified values of $\rho_3(2m)$ and $\rho_6(2m)$ and positive-entry subsequences | [`Counterexamples.lean`](Papers/arxiv_2506_11447/Counterexamples.lean): `map_uniqueLargestModThreeDistinctCount_two_mul_range`, `map_uniqueLargestModSixCount_two_mul_range`, `filter_pos_map_uniqueLargestModThreeDistinctCount_two_mul`, `filter_pos_map_uniqueLargestModSixCount_two_mul` |
