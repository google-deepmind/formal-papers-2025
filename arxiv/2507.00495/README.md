# On the Frobenius Problem for Some Generalized Fibonacci Subsequences -- II

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ryan Azim Shaikh and Amitabha Tripathi, *On the Frobenius Problem for Some Generalized Fibonacci Subsequences -- II* (`arXiv:2507.00495v1`).

## Formalization Notes

Source: Ryan Azim Shaikh and Amitabha Tripathi, *On the Frobenius Problem for Some Generalized Fibonacci Subsequences -- II*, `arXiv:2507.00495v1` (`Ryan.tex`).

Below we record the statement discrepancies encountered in the compiled LaTeX source under the paper's standing assumptions ($\gcd(V_1, V_2) = 1$, $\gcd(V_n, F_d) = 1$, and even $d \ge 2$), together with their Lean counterexamples and amended statements in `namespace Papers.arxiv_2507_00495`.

### 1. Lemma 2.1.1(ii) (`\label{prod_ineq}`, `Ryan.tex` lines 169–170)

- **Printed statement**: For positive integers $m \ge n \ge 3$, $F_{m+n-1} < F_m L_n < F_{m+n}$.
- **Note**: From the identity $F_m L_n = F_{m+n} + (-1)^n F_{m-n}$ (`fib_mul_lucas_eq`), the upper inequality $F_m L_n < F_{m+n}$ fails whenever $m = n$ (where $F_n L_n = F_{2n}$) and whenever $m > n$ with $n$ even (where $F_{m+n} < F_m L_n < F_{m+n+1}$).
- **Counterexamples**:
  - `prod_ineq_part_ii_counterexample_eq` (`Preliminaries.lean`): at $m = n = 3$, $F_3 L_3 = 8 = F_6$.
  - `prod_ineq_part_ii_counterexample_even` (`Preliminaries.lean`): at $m = 5, n = 4$, $F_5 L_4 = 35 > 34 = F_9$.
- **Formalized statement**: `fib_mul_lucas_ge_three` (`Preliminaries.lean`) proves all three regimes for $m \ge n \ge 3$: $F_n L_n = F_{2n}$ when $m = n$, $F_{m+n-1} < F_m L_n < F_{m+n}$ when $m > n$ and $n$ is odd, and $F_{m+n} < F_m L_n < F_{m+n+1}$ when $m > n$ and $n$ is even. (Note that Corollary 3.1.2(ii), holds as printed for all even $d \ge 2$ using the identity $F_{kd} L_n = F_{kd+n} + (-1)^n F_{kd-n}$; see `embeddingDimension_lucasSubseq`.)

### 2. Proposition 3.2.6(iii) (`\label{greedy_fibonacci}`, `Ryan.tex` lines 705–707)

- **Printed statement**: For even $d \ge 2$ and $m > 2$ with $1 \le F_m - 1 < V_n$, $s(F_m - 1) = F_d V_{n+m} - V_{n+d} + V_n$.
- **Note**: When $m$ is even with $d \le m < 2d$ ($q = 1$), the lower greedy sum $(L_d - 2) \sum_{i=1}^{q-2} V_{n+id}$ is empty and $q - 1 = 0$, so no telescoping $- V_{n+d} + V_n$ term arises and $s(F_m - 1) = F_d V_{n+m} - V_{n+d}$. When $2 < m < d$, $k = 1$ and $s(F_m - 1) = (F_m - 1) V_{n+d} = F_d V_{n+m} - V_{n+d} - (-1)^m F_{d-m} V_n$, whose final term equals $+ V_n$ only when $m + 1 = d$.
- **Counterexamples under all standing assumptions** (`GreedyFibonacci.lean`, each satisfying $\gcd(a, b) = 1$, $\gcd(V_n, F_d) = 1$, even $d \ge 2$, $m > 2$, and $1 \le F_m - 1 < V_n$):
  - `greedy_fibonacci_part_iii_counterexample_even_lt_two_d` ($a = b = 1, n = 8, d = 6, m = 8$).
  - `greedy_fibonacci_part_iii_counterexample_eq_d` ($a = b = 1, n = 5, d = 4, m = 4$).
  - `greedy_fibonacci_part_iii_counterexample_even_lt_d` ($a = b = 1, n = 4, d = 6, m = 4$).
  - `greedy_fibonacci_part_iii_counterexample_odd_lt_d_sub_one` ($a = b = 1, n = 5, d = 8, m = 5$).
- **Amended statements**: `subseqAperyElem_fib_sub_one_int` gives the exact signed $\mathbb{Z}$ value of $s(F_m - 1)$ for all $m > 2$, `subseqAperyElem_fib_sub_one_eq` proves the printed formula on its valid domain $2d \le m \lor (d \le m \land \mathrm{Odd}\, m) \lor m + 1 = d$, and `subseqAperyElem_fib_sub_one_eq_iff` proves that this condition is both necessary and sufficient.

### 3. Proposition 3.2.7(i) (`\label{greedy_lucas}`, `Ryan.tex` lines 829–838)

- **Printed statement**: For even $d \ge 2$ and odd $m > 1$ with $m \equiv r \pmod d$ ($1 \le r \le d - 1$), the top greedy coefficient at $i = \frac{m - r}{d} + 1$ equals $L_r$.
- **Note**: When $1 < m < d$ (so $r = m$ and $\frac{m - r}{d} = 0$), we have $L_m - 1 < L_d = F_{2d}/F_d$, so the greedy rank is $k = 1$ and the sole greedy coefficient is $\lambda_1 = L_m - 1 \ne L_m$.
- **Counterexample under all standing assumptions**: `greedy_lucas_part_i_counterexample_odd_lt_d` (`GreedyLucas.lean`, $a = 1, b = 3, n = 3, d = 4, m = 3$, where $\gcd(L_3, F_4) = \gcd(4, 3) = 1$ and $L_3 - 1 = 3 < 4 = V_3$).
- **Amended statements**: `greedyFibRank_lucas_sub_one_odd_ge` and `greedyFibCoeff_lucas_sub_one_odd_ge` prove the printed formula for all odd $m \ge d$, while `greedyFibRank_lucas_sub_one_lt` and `greedyFibCoeff_lucas_sub_one_lt` cover $1 < m < d$.

### 4. Proposition 3.2.7(iv) (`\label{greedy_lucas}`, `Ryan.tex` lines 857–859)

- **Printed statement**: For even $d \ge 2$ and $m > 1$ with $1 \le L_m - 1 < V_n$, $s(L_m - 1) = F_d (V_{n+m+1} + V_{n+m-1}) - V_{n+d} + V_n$.
- **Note**: Analogously to Proposition 3.2.6(iii), the final $+ V_n$ term arises if and only if $2d \le m \lor (d < m \land \mathrm{Even}\, m)$; it becomes $+ 2 V_n$ when $m = d$, $+ (-1)^m L_{d-m} V_n$ when $1 < m < d$, and $0$ when $d < m < 2d$ with $m$ odd.
- **Counterexamples under all standing assumptions** (`GreedyLucas.lean`):
  - `greedy_lucas_part_iv_counterexample_lt_d` ($a = 1, b = 3, n = 5, d = 6, m = 5$).
  - `greedy_lucas_part_iv_counterexample_eq_d` ($a = 1, b = 3, n = 4, d = 4, m = 4$).
  - `greedy_lucas_part_iv_counterexample_odd_lt_two_d` ($a = 1, b = 3, n = 5, d = 4, m = 5$).
- **Amended statements**: `subseqAperyElem_lucas_sub_one_int`, `subseqAperyElem_lucas_sub_one_eq`, and `subseqAperyElem_lucas_sub_one_eq_iff` (`GreedyLucas.lean`).

### 5. Corollary 3.4.2(i)–(ii) (`\label{Frob_special}`, `Ryan.tex` lines 1078–1086)

- **Printed statements**: Under the standing assumptions ($d \ge 2$ even and $\gcd(V_n, F_d) = 1$), (i) for $S_1 = \langle F_n, F_{n+d}, F_{n+2d}, \ldots \rangle$ with $n \ge 3$, $\mathbf{F}(S_1) = F_d F_{2n} - F_{n+d}$; (ii) for $S_2 = \langle L_n, L_{n+d}, L_{n+2d}, \ldots \rangle$ with $n \ge 4$, $\mathbf{F}(S_2) = F_d (L_{2n+1} + L_{2n-1}) - L_{n+d}$.
- **Note**: The bounds $n \ge 3$ and $n \ge 4$ are the exact conditions for $d = 2$ (`numericalFrobenius_fibSubseq_d_two`, `numericalFrobenius_lucasSubseq_d_two`), but for general even $d \ge 4$ Corollary 3.4.2 inherits the exact domain conditions of Propositions 3.2.6(iii) and 3.2.7(iv) at $m = n$.
- **Counterexamples under all standing assumptions** (`FrobeniusNumber.lean`):
  - Part (i): `frob_special_part_i_counterexample_even_lt_two_d` ($n = 8, d = 6$: $\mathbf{F}(S_1) = 7498 \ne 7519$), `frob_special_part_i_counterexample_even_lt_d` ($n = 4, d = 6$: $\mathbf{F}(S_1) = 107 \ne 113$), and `frob_special_part_i_counterexample_odd_lt_d_sub_one` ($n = 5, d = 8$: $\mathbf{F}(S_1) = 927 \ne 922$); `not_eq_d_of_three_le_coprime_fib` shows $n = d$ cannot occur when $n \ge 3$ and $\gcd(F_n, F_d) = 1$.
  - Part (ii): `frob_special_part_ii_counterexample_eq_d` ($n = 4, d = 4$: $\mathbf{F}(S_2) = 275 \ne 268$), `frob_special_part_ii_counterexample_lt_d` ($n = 5, d = 6$), and `frob_special_part_ii_counterexample_odd_lt_two_d` ($n = 5, d = 4$).
- **Amended statements**: `numericalFrobenius_fibSubseq_int`, `numericalFrobenius_fibSubseq`, `frobeniusNumber_fibSubseq`, `numericalFrobenius_fibSubseq_eq_iff`, `numericalFrobenius_lucasSubseq_int`, `numericalFrobenius_lucasSubseq`, `frobeniusNumber_lucasSubseq`, and `numericalFrobenius_lucasSubseq_eq_iff` (`FrobeniusNumber.lean`).

### 6. Proposition 3.4.3 (`\label{genus_recurrence}`, `Ryan.tex` line 1104)

- **Printed statement**: Line 1104 prints the numerator of the inhomogeneous term in $B_{k+1}$ as $F_{(k+2)d} - F_{(k+1)d - F_{kd}}$, whereas the conclusion of its proof on line 1151 writes $F_{(k+2)d} - F_{(k+1)d} - F_{kd}$.
- **Note**: Because of the misplaced closing brace in the subscript on line 1104, the literal expression $F_{(k+1)d - F_{kd}}$ evaluates a single Fibonacci number at $(k+1)d - F_{kd}$ rather than subtracting $F_{kd}$ from $F_{(k+1)d}$.
- **Counterexample under all standing assumptions**: `genus_recurrence_literal_typo_counterexample` (`GenusRecurrence.lean`) verifies at $a = b = 1, n = 5, d = 4, k = 1$ ($\gcd(F_5, F_4) = \gcd(5, 3) = 1$ and $(k+1)d - F_{kd} = 8 - 3 = 5 > 0$) that $F_{(k+1)d - F_{kd}} = 5 \ne 18 = F_{(k+1)d} - F_{kd}$ and that the literal line-1104 right-hand side does not equal $B_2$.
- **Amended statements**: `aperySumB_succ` and `aperySumB_succ_rat` (`GenusRecurrence.lean`).

## Source & Attribution

- **Title**: *On the Frobenius Problem for Some Generalized Fibonacci Subsequences -- II*
- **Author(s)**: Ryan Azim Shaikh, Amitabha Tripathi
- **Copyright**: Copyright © 2025 Ryan Azim Shaikh, Amitabha Tripathi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.00495 (`arXiv:2507.00495v1`, version `arXiv:2507.00495v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All definitions, lemmas, propositions, theorems, corollaries, and proofs in the compiled source (`Ryan.tex`, `arXiv:2507.00495v1`, up to `\end{document}`) are formalized inside `namespace Papers.arxiv_2507_00495` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized theorems or conditional conjecture hypotheses.

Every result is stated on shared numerical-semigroup and sequence carriers:

- `AddSubmonoid ℕ`, `AddSubmonoid.IsNumericalSemigroup`, `AddSubmonoid.numericalMultiplicity`, `AddSubmonoid.numericalFrobenius`, `AddSubmonoid.numericalGenus`, `AddSubmonoid.aperySet`, `AddSubmonoid.minimalGenerators`, `AddSubmonoid.embeddingDimension`, and `FrobeniusNumber`.
- `Nat.fib` and `Nat.lucas`, together with `genFib a b` satisfying $V_1 = a$, $V_2 = b$, and $V_{n+2} = V_{n+1} + V_n$ for $n \ge 1$.

Several statements in `arXiv:2507.00495v1` require explicit regime conditions for general even step $d \ge 4$ (beyond the $d = 2$ conditions carried over from earlier work) or contain minor typographical slips; in each such case, we prove both the exact general formula across all parameter regimes, the sharp necessary-and-sufficient condition characterizing when the printed formula holds, and concrete counterexamples satisfying all standing assumptions of the paper. See `## Formalization Notes` for details.

## Module Map

- [`Papers/arxiv_2507_00495.lean`](Papers/arxiv_2507_00495/): top-level umbrella module re-exporting all submodules.
- [`Preliminaries.lean`](Papers/arxiv_2507_00495/Preliminaries.lean) (Sections 1 and 2): generalized Fibonacci sequences `genFib`, Selmer's Apéry-set Frobenius and genus identities, two-generator formulas (`\eqref{e(S)=2}`), Cassini-type identities (`\eqref{FL_identities}`), Fibonacci–Fibonacci and Fibonacci–Lucas product bounds, linear/determinant/telescoping identities, and even-stepped Fibonacci ratio monotonicity (`\eqref{inc_ratio}`).
- [`EmbeddingDimension.lean`](Papers/arxiv_2507_00495/EmbeddingDimension.lean) (Subsection 3.1): subsequence numerical semigroup `genFibSubseqSemigroup a b n d` ($S = \langle V_n, V_{n+d}, V_{n+2d}, \ldots \rangle$), coprimality and multiplicity $V_n$, threshold rank `subseqEmbedRank a b n d` ($\kappa = \min \{k \ge 1 \mid F_{kd}/F_d \ge V_n\}$), exact minimal generating set and embedding dimension $e(S) = \kappa$, and closed-form ceiling formulas for the Fibonacci and Lucas subsequences.
- [`GreedyAlgorithm.lean`](Papers/arxiv_2507_00495/GreedyAlgorithm.lean) (Subsection 3.2, part 1): descending greedy algorithm `greedyAlgo`, even-stepped weights `fibWeight d i` ($F_{id}/F_d$), greedy coefficients `greedyFibCoeff`, greedy rank `greedyFibRank`, candidate Apéry elements `subseqAperyElem` ($s(x)$), upper bounds and gap properties, greedy decompositions of $F_{(k+1)d}/F_d$ and $F_{(k+1)d}/F_d - 1$, and the $d$-representation bounds, congruence, and floor formula $s(x) = V_{n+d} x - \lfloor F_{(k-1)d} x / F_{kd} \rfloor V_n$.
- [`GreedyFibonacci.lean`](Papers/arxiv_2507_00495/GreedyFibonacci.lean) (Subsection 3.2, part 2a): greedy rank and coefficient decompositions of $F_m - 1$ for odd and even $m > 2$ (`\label{greedy_fibonacci}`(i)–(ii)), exact signed $\mathbb{Z}$ evaluation of $s(F_m - 1)$, sharp domain characterization $2d \le m \lor (d \le m \land \mathrm{Odd}\, m) \lor m + 1 = d$, and standing-assumption counterexamples (`\label{greedy_fibonacci}`(iii)).
- [`GreedyLucas.lean`](Papers/arxiv_2507_00495/GreedyLucas.lean) (Subsection 3.2, part 2b): cross-remainder identity `\eqref{L_identity}`, greedy rank and coefficient decompositions of $L_m - 1$ for $m > 1$ across $m < d$, odd $m \ge d$, even $m \not\equiv 0 \pmod d$, and $d \mid m$ (`\label{greedy_lucas}`(i)–(iii)), exact signed $\mathbb{Z}$ evaluation of $s(L_m - 1)$, sharp domain characterization $2d \le m \lor (d < m \land \mathrm{Even}\, m)$, and standing-assumption counterexamples (`\label{greedy_lucas}`(iv)).
- [`AperySet.lean`](Papers/arxiv_2507_00495/AperySet.lean) (Subsection 3.3): weight-splitting identities for $s(x)$, optimality of $s(\sum_{i=1}^m \alpha_i F_{id}/F_d) \le \sum_{i=1}^m \alpha_i V_{n+id}$, strict monotonicity $s(m) < s(m + 1)$, and the Apéry-set theorem $\mathrm{Ap}(S, V_n) = \{s(x) : 1 \le x \le V_n - 1\} \cup \{0\}$.
- [`FrobeniusNumber.lean`](Papers/arxiv_2507_00495/FrobeniusNumber.lean) (Subsection 3.4, part 1): general Frobenius number $\mathbf{F}(S) = s(V_n - 1) - V_n$ and genus $\mathbf{g}(S) = \frac{1}{V_n} \sum_{x=1}^{V_n - 1} s(x) - \frac{V_n - 1}{2}$, exact signed $\mathbb{Z}$ formulas, valid-domain evaluations, unconditional $d = 2$ specializations, sharp equivalences, and standing-assumption counterexamples for the Fibonacci and Lucas subsequence Frobenius numbers, plus concrete numerical benchmarks.
- [`GenusRecurrence.lean`](Papers/arxiv_2507_00495/GenusRecurrence.lean) (Subsection 3.4, part 2): partial Apéry sums `aperySumA` ($A_k$) and `aperySumB` ($B_k$), initial values $A_1, B_1$ and coupled first-order recurrences, and the closed-form summation formula for almost-constant greedy decompositions (`\eqref{ugly_sum}`, proved without the unneeded $a, b \le L_{d-1}$ restriction).
