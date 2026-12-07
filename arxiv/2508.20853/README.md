# Bounds for Sets of Remainders

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Omkar Baraskar** and **Ingrid Vukusic**, *Bounds for sets of remainders* (`arXiv:2508.20853v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2508_20853`.

## Formalization Notes

During formalization of Omkar Baraskar and Ingrid Vukusic, *Bounds for sets of remainders* (`arXiv:2508.20853v1`, `main.tex`), four minor indexing and boundary discrepancies were identified in compiled statements. Each is accompanied below by a compiling Lean counterexample on the paper's exact definitions and a repaired Lean theorem proved under standard Lean axioms.

### 1. Table 1 entry for $n = 18$

- **Source location**: `main.tex`, Section 1, Table 1 (`\label{tab:s}`, line 153).
- **Note**: Table 1 lists $s(18) = 3$. Evaluating $18 \bmod k$ for $1 \le k \le \lfloor 18/2 \rfloor = 9$ yields remainders $0, 0, 0, 2, 3, 0, 4, 2, 0$, so $S(18) = \{0, 2, 3, 4\}$ and $s(18) = 4$.
- **Lean counterexample**: `Papers.arxiv_2508_20853.remainderSet_eighteen` and `Papers.arxiv_2508_20853.remainderCount_eighteen_ne_three` in [`Defs.lean`](Papers/arxiv_2508_20853/Defs.lean).
- **Amended Lean statement**: `Papers.arxiv_2508_20853.remainderCount_table_values` in [`Defs.lean`](Papers/arxiv_2508_20853/Defs.lean), verifying the complete table for $1 \le n \le 18$ with $s(18) = 4$.

### 2. Boundary case $n = 2$ in Lemma 10

- **Source location**: `main.tex`, Section 5, Lemma 10 (`\label{lem:S-chains}`, lines 857–859).
- **Note**: Lemma 10 states for all $j \ge 1$ and $n \ge 1$ that $r \in S_j(n)$ if and only if there exists an integer $\lfloor n/2 \rfloor + 1 \le a \le n$ with $a_{j+1} = r$, where $a_0 = a$ and $a_{i+1} = n \bmod a_i$ while $a_i > 0$. For $(n, j, r) = (2, 1, 0)$, we have $0 = 2 \bmod 1 \in S_1(2)$, whereas the unique candidate $a \in [\lfloor 2/2 \rfloor + 1, 2] = \{2\}$ gives $a_1 = 2 \bmod 2 = 0$, so the chain terminates at step $1$ and $a_2$ is undefined.
- **Lean counterexample**: `Papers.arxiv_2508_20853.iteratedRemainderSet_pierceChain_counterexample_two` in [`IteratedRemainders.lean`](Papers/arxiv_2508_20853/IteratedRemainders.lean).
- **Amended Lean statement**: `Papers.arxiv_2508_20853.mem_iteratedRemainderSet_iff_exists_pierceChain` in [`IteratedRemainders.lean`](Papers/arxiv_2508_20853/IteratedRemainders.lean), establishing the equivalence for all $j \ge 1$ and $n \ge 3$ (at $n = 1$, both sides are vacuously false).

### 3. Index shift in the unnumbered Lemma of Section 5

- **Source location**: `main.tex`, Section 5, unnumbered Lemma (lines 865–872).
- **Note**: The lemma asserts equivalence between (1) $P(n) = t$, (2) $S_{t+1}(n) = \{0\}$, and (3) $|S_{t+1}(n)| = 1$ with $|S_{t+1+j}(n)| = 0$ for all $j \ge 1$. Because Lemma 10 shifts the chain index by $1$ ($a_{j+1} \in S_j(n)$), the maximal stopping time $P(n) = t$ corresponds to $S_{t-1}(n) = \{0\}$ (for $n \ge 3$ and $t \ge 1$) rather than $S_{t+1}(n) = \{0\}$. In particular, at $n = 35$, where $P(35) = 7$, we have $S_6(35) = \{0\}$ while $S_8(35) = \emptyset \neq \{0\}$. At the small boundary cases $n = 1, 2$, $P(1) = 1$ with $S_k(1) = \emptyset$ for all $k$, and $P(2) = 1$ with $S_1(2) = \{0\}$.
- **Lean counterexample**: `Papers.arxiv_2508_20853.maxPierceLength_thirty_five_iterated_counterexample` in [`IteratedRemainders.lean`](Papers/arxiv_2508_20853/IteratedRemainders.lean).
- **Amended Lean statement**: `Papers.arxiv_2508_20853.maxPierceLength_eq_iff_iteratedRemainderSet_eq_singleton_zero` and `Papers.arxiv_2508_20853.iteratedRemainderSet_eq_singleton_zero_iff_card` in [`IteratedRemainders.lean`](Papers/arxiv_2508_20853/IteratedRemainders.lean) (along with `iteratedRemainderSet_one`, `maxPierceLength_one`, `maxPierceLength_two`, and `iteratedRemainderSet_one_two`).

### 4. Lower endpoint at $j = 0$ in Lemma 13

- **Source location**: `main.tex`, Section 6, Lemma 13 (`\label{lem:iter_lb}`, lines 936–951).
- **Note**: Equation (12) writes $j \le r \le (n - j - 1)/(j + 2)$ with $x_0 = 0$, and line 951 states $S_0(n) = \{0, 1, \dots, \lfloor n/2 \rfloor\}$. By definition (lines 231 and 828), $S_0(n) = \{1, 2, \dots, \lfloor n/2 \rfloor\}$ excludes $0$, so at $j = 0$ the lower inequality $0 \le r$ includes $r = 0 \notin S_0(n)$.
- **Lean counterexample**: `Papers.arxiv_2508_20853.zero_notMem_iteratedRemainderSet_zero` in [`IteratedRemainders.lean`](Papers/arxiv_2508_20853/IteratedRemainders.lean).
- **Amended Lean statement**: `Papers.arxiv_2508_20853.exists_modEq_subset_iteratedRemainderSet` in [`IteratedRemainders.lean`](Papers/arxiv_2508_20853/IteratedRemainders.lean), replacing $j \le r$ with $\max(1, j) \le r$ for all $j \ge 0$ and $n \ge (j + 2)^2$, and yielding `Papers.arxiv_2508_20853.one_div_factorial_le_liminf_iteratedRemainderCount_div` for all $j \ge 0$.

## Source & Attribution

- **Title**: *Bounds for sets of remainders*
- **Author(s)**: Omkar Baraskar, Ingrid Vukusic
- **Copyright**: Copyright © 2025 Omkar Baraskar, Ingrid Vukusic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.20853 (`arXiv:2508.20853v1`, submitted 2025-08-28); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

For a positive integer $n$, the paper studies the set of remainders
$$S(n) := \{n \bmod k : 1 \le k \le \lfloor n/2 \rfloor\}, \qquad s(n) := |S(n)|,$$
along with its iterated generalizations
$$S_0(n) := \{1, 2, \dots, \lfloor n/2 \rfloor\}, \qquad S_j(n) := \{n \bmod k : k \in S_{j-1}(n) \setminus \{0\}\} \quad (j \ge 1), \qquad s_j(n) := |S_j(n)|.$$

All formalizable mathematical statements and proofs from Sections 1–6 of `main.tex` (Definitions, Table 1, Lemmas 1–13, Propositions 1–4, and Theorems 1–3) are formalized in Lean 4 under standard Lean axioms. Section 7 discusses numerical computations up to $n = 10^7$ and poses two open problems on sharper error bounds and non-existence of $\lim_{n \to \infty} s_j(n)/n$ for $j \ge 2$. Four minor indexing/boundary discrepancies in `arXiv:2508.20853v1` are documented in `## Formalization Notes` with compiling Lean counterexamples and amended theorems.

## Module Structure & Source Correspondence

| Lean Module | Source Section (`main.tex`) | Key Formalized Items |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2508_20853/Defs.lean) | Section 1 (`lines 127–167`), Section 2 (`lines 191–290`), Section 4 (`lines 575–579`) | `remainderSet`, `remainderCount`, `remainderCount_table_values` (`Tab. 1`), `remainderDensityConst`, `mem_remainderSet_iff_exists_properDivisor` (`Lem. 1`), `remainderSet_subset_Icc_sub_two_div_three` (`Lem. 2`), `nonTransferredSet` |
| [`PierceDefs.lean`](Papers/arxiv_2508_20853/PierceDefs.lean) | Section 2 (`lines 229–240`), Section 5 (`lines 826–844`) | `iteratedRemainderSet`, `iteratedRemainderCount`, `pierceChain`, `pierceLength`, `maxPierceLength`, `pierceLength_thirty_five_twenty_two`, `maxPierceLength_thirty_five` |
| [`PrimeCountBound.lean`](Papers/arxiv_2508_20853/PrimeCountBound.lean) | Section 3 (`lines 360–365`) | `primeCounting_le_one_point_three_mul_div_log` (`Lem. 4`: $\pi(n) \le 1.3 \, n / \log n$ for $n \ge 2$) |
| [`PrimeSqTail.lean`](Papers/arxiv_2508_20853/PrimeSqTail.lean) | Section 3 (`lines 369–388`) | `summable_primeSqTail_gt`, `exists_primeSqTail_le`, `primeSqTail_isBigO` (`Lem. 5`: $\sum_{p > n} p^{-2} = O(1/(n \log n))$) |
| [`Asymptotics.lean`](Papers/arxiv_2508_20853/Asymptotics.lean) | Section 2 (`lines 199–208`), Section 3 (`lines 300–530`) | `sieveResidueSet`, `card_sieveResidueIcc_eq_main_add_error`, `abs_sieveIccError_le` (`Lem. 3`), `remainderPrimePart`, `shiftedSieveSet`, `remainderCount_sub_const_mul_isBigO`, `tendsto_remainderCount_div_atTop` (`Thm. 1`, `Eq. (1)`) |
| [`ConsecutiveDiffs.lean`](Papers/arxiv_2508_20853/ConsecutiveDiffs.lean) | Section 4 (`lines 534–739`) | `remainderSet_succ_erase_zero_subset` (`Lem. 6`), `remainderCount_succ_le` (`Prop. 1`), `remainderCount_succ_add_card_nonTransferredSet` (`Eq. (6)`), `mem_nonTransferredSet_iff_isGreatest_properDivisors` (`Lem. 7`), `isGreatest_properDivisors_iff` (`Lem. 8`), `nonTransferredSet_of_even`, `remainderCount_succ_of_even` (`Prop. 2`), `mem_nonTransferredSet_iff_primeFactorization` (`Lem. 9`), `remainderCount_sub_succ_isBigO` (`Prop. 3`) |
| [`ConsecutiveDiffsUnbounded.lean`](Papers/arxiv_2508_20853/ConsecutiveDiffsUnbounded.lean) | Section 2 (`lines 216–227`), Section 4 (`lines 742–819`) | `diffs_unbounded_shift_counterexample`, `exists_prime_card_nonTransferredSet_ge`, `frequently_remainderCount_succ_sub_le`, `liminf_remainderCount_succ_sub_eq_bot` (`Prop. 4`), `remainderCount_consecutive_diffs` (`Thm. 2`) |
| [`IteratedRemainders.lean`](Papers/arxiv_2508_20853/IteratedRemainders.lean) | Section 2 (`lines 243–251`), Sections 5–6 (`lines 857–984`) | `mem_iteratedRemainderSet_iff_exists_pierceChain` (`Lem. 10`), `maxPierceLength_eq_iff_iteratedRemainderSet_eq_singleton_zero` (`Lem. 11`), `sup_iteratedRemainderSet_le_div`, `limsup_iteratedRemainderCount_div_le` (`Lem. 12`), `exists_modEq_subset_iteratedRemainderSet`, `one_div_factorial_le_liminf_iteratedRemainderCount_div` (`Lem. 13`), `iteratedRemainderCount_liminf_le_limsup` (`Thm. 3`) |

## Main Theorems

- **Theorem 1 (`Papers.arxiv_2508_20853.remainderCount_sub_const_mul_isBigO` & `tendsto_remainderCount_div_atTop`)**:
  ```lean
  theorem remainderCount_sub_const_mul_isBigO :
      (fun n : ℕ ↦ (remainderCount n : ℝ) - remainderDensityConst * (n : ℝ)) =O[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) / (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))))

  theorem tendsto_remainderCount_div_atTop :
      Filter.Tendsto (fun n : ℕ ↦ (remainderCount n : ℝ) / (n : ℝ)) Filter.atTop
        (nhds remainderDensityConst)
  ```
- **Theorem 2 (`Papers.arxiv_2508_20853.remainderCount_consecutive_diffs`)**:
  ```lean
  theorem remainderCount_consecutive_diffs :
      (∀ n : ℕ, 1 ≤ n → remainderCount (n + 1) ≤ remainderCount n + 1) ∧
      ((fun n : ℕ ↦ (remainderCount n : ℝ) - (remainderCount (n + 1) : ℝ)) =O[Filter.atTop]
        (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)))) ∧
      Filter.liminf
        (fun n : ℕ ↦ (((remainderCount (n + 1) : ℤ) - (remainderCount n : ℤ) : ℤ) : EReal))
        Filter.atTop = ⊥
  ```
- **Theorem 3 (`Papers.arxiv_2508_20853.iteratedRemainderCount_liminf_le_limsup`)**:
  ```lean
  theorem iteratedRemainderCount_liminf_le_limsup (j : ℕ) :
      1 / ((j + 2).factorial : ℝ) ≤
          Filter.liminf (fun n : ℕ ↦ (iteratedRemainderCount j n : ℝ) / (n : ℝ)) Filter.atTop ∧
        Filter.liminf (fun n : ℕ ↦ (iteratedRemainderCount j n : ℝ) / (n : ℝ)) Filter.atTop ≤
          Filter.limsup (fun n : ℕ ↦ (iteratedRemainderCount j n : ℝ) / (n : ℝ)) Filter.atTop ∧
        Filter.limsup (fun n : ℕ ↦ (iteratedRemainderCount j n : ℝ) / (n : ℝ)) Filter.atTop ≤
          1 / ((j : ℝ) + 2)
  ```
