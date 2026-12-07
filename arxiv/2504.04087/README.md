# Dynamic and Programmatic Analysis of Fibonacci Word Density (`arXiv:2504.04087`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Duaa Abdullah and Jasem Hamoud, *Dynamic and Programmatic Analysis of Fibonacci Word Density* (`arXiv:2504.04087`, dated `2025-04-09`).

## Formalization Notes

The notes below record statement, numerical, proof-step, and citation discrepancies encountered while formalizing Duaa Abdullah and Jasem Hamoud, *Dynamic and Programmatic Analysis of Fibonacci Word Density* (`arXiv:2504.04087`, dated `2025-04-09`; source file `main.tex`). Every item below corresponds to compiled text strictly before `\end{document}` and is accompanied by a compiling Lean disproof on canonical carriers and a amended theorem.

---

### 1. Section 1 (lines 80–85): Initial-condition concatenation order for $F(2)$

* **Source claim**: Defines $F(0) = 0$, $F(1) = 1$, and $F(n) = F(n - 1) F(n - 2)$ for $n \ge 2$ (lines 80–81), then lists $F(2) = 01, F(3) = 010, F(4) = 01001, F(5) = 01001010$ (line 84).
* **Note**: Under $F(0) = 0$, $F(1) = 1$, and left-to-right concatenation $F(n) = F(n - 1) F(n - 2)$, we get $F(2) = F(1) F(0) = 10 \ne 01$ (and $F(3) = F(2) F(1) = 101 \ne 010$, etc.). The listed sequence `01, 010, 01001, ...` instead arises from $f_1 = 1, f_2 = 0, f_n = f_{n-1} f_{n-2}$ (as used in Section 3, `paperFibWord1`), or equivalently from swapping the initial conditions to $F(0) = 1, F(1) = 0$ under $F(n) = F(n - 1) F(n - 2)$.
* **Lean counterexample**: [`Papers.arxiv_2504_04087.introFibWord0_two_ne_source_claim`](Papers/arxiv_2504_04087/FibonacciWordDensity.lean) proves `introFibWord0 2 = [1, 0] ∧ introFibWord0 2 ≠ [0, 1]`.
* **Formalized statement**: [`Papers.arxiv_2504_04087.paperFibWord1`](Papers/arxiv_2504_04087/FibonacciWordDensity.lean) (`f_1 = [1]`, `f_2 = [0]`, `f_{n+2} = f_{n+1} ++ f_n`) produces `[0, 1]`, `[0, 1, 0]`, `[0, 1, 0, 0, 1]`, `[0, 1, 0, 0, 1, 0, 1, 0]` (`paperFibWord1_three` through `paperFibWord1_six`).

---

### 2. Section 1.2 (line 109): Omitted binary square-free word `ba`

* **Source claim**: States that the only square-free words (written "forecourt-free") over two letters $a$ and $b$ are $\{a, b, ab, aba, bab\}$.
* **Note**: The five-element list omits `ba` (`[1, 0]`), which contains no nonempty square and is included in the later Example 1 on line 131.
* **Lean counterexample**: [`Papers.arxiv_2504_04087.isSquareFree_one_zero_not_mem_line109`](Papers/arxiv_2504_04087/Prelims.lean) proves `([1, 0] : List (Fin 2)).IsSquareFree ∧ ([1, 0] : List (Fin 2)) ∉ [[0], [1], [0, 1], [0, 1, 0], [1, 0, 1]]`.
* **Formalized statement**: [`Papers.arxiv_2504_04087.paper_binarySquareFreeWords_iff`](Papers/arxiv_2504_04087/Prelims.lean) classifies all nonempty square-free binary words via the six-element list `List.binarySquareFreeWords = [[0], [1], [0, 1], [1, 0], [0, 1, 0], [1, 0, 1]]`, alongside the general length bound [`Papers.arxiv_2504_04087.paper_length_le_three_of_isSquareFree`](Papers/arxiv_2504_04087/Prelims.lean).

---

### 3. Section 1.2, Proposition 1.1 (lines 137–140 & reference `[11]`, line 816): Domain bounds and attribution for Brandenburg's ternary square-free inequalities

* **Source claim**: Proposition 1.1 states without length restrictions that the number $s(n)$ of ternary square-free words of length $n$ satisfies $6 \times 1.032^n \le s(n) \le 6 \times 1.379^n$, attributed to Brandenburg `[11]`.
* **Statement & citation discrepancies**:
  1. The lower bound $6 \cdot 1.032^n \le s(n)$ fails for $n = 0, 1, 2$ ($s(0) = 1 < 6$, $s(1) = 3 < 6.192$, $s(2) = 6 < 6 \cdot 1.032^2 \approx 6.390$) and holds for all $n \ge 3$.
  2. The upper bound $s(n) \le 6 \cdot 1.379^n$ fails for $n = 5, 6, 7$ ($s(5) = 30 > 6 \cdot 1.379^5 \approx 29.92$, $s(6) = 42 > 6 \cdot 1.379^6 \approx 41.26$, $s(7) = 60 > 6 \cdot 1.379^7 \approx 56.90$) and holds for $n \le 4$ and all $n \ge 8$. The combined two-sided inequality holds for all $n \ge 8$.
  3. Line 137 cites Brandenburg `[11]`, whereas reference `[11]` (line 816) is J. Brinkhuis (1983), *Nonrepetitive sequences on three symbols* (`Q. J. Math.` 34(2), 145–149), rather than F.-J. Brandenburg (1983), *Uniformly growing $k$-th power-free homomorphisms* (`Theoret. Comput. Sci.` 23, 69–82, cited via Grimm `[9]`).
* **Lean counterexamples**: [`Papers.arxiv_2504_04087.erratum_ternarySquareFreeCount_lower_counterexamples`](Papers/arxiv_2504_04087/Prelims.lean) (`n = 0, 1, 2`) and [`Papers.arxiv_2504_04087.erratum_ternarySquareFreeCount_upper_counterexamples`](Papers/arxiv_2504_04087/Prelims.lean) (`n = 5, 6, 7`).
* **Amended statements**: [`Papers.arxiv_2504_04087.paper_ternarySquareFreeCount_lower_ge_three`](Papers/arxiv_2504_04087/Prelims.lean) (`3 ≤ n`), [`Papers.arxiv_2504_04087.paper_ternarySquareFreeCount_upper_cases`](Papers/arxiv_2504_04087/Prelims.lean) (`n ≤ 4 ∨ 8 ≤ n`), and [`Papers.arxiv_2504_04087.paper_ternarySquareFreeCount_bounds_ge_eight`](Papers/arxiv_2504_04087/Prelims.lean) (`8 ≤ n`).

---

### 4. Section 2, Definition 6 & Lemma 2.3 (lines 183–188 & lines 230–234): Existential symmetry condition and `w = abab` palindrome counts

* **Source claim (Definition 6, lines 183–188)**: Defines a sequence $s_1, s_2, \dots, s_k$ as scattered palindromic if there exists a mapping such that $s_i = s_j$ where $j = k + 1 - i$ "for some $i, j$".
* **Note**: Mirror equality at a single index pair does not characterize palindromes (for instance, `[0, 1, 1]` satisfies `w[1] = w[3 - 1 - 1]` at `i = 1`, yet is not a palindrome). A scattered palindromic subword of `w` is a nonempty subsequence of `w` satisfying $s_i = s_{k + 1 - i}$ for *all* $1 \le i \le k$.
* **Lean counterexample**: [`Papers.arxiv_2504_04087.erratum_partial_symmetry_not_palindrome`](Papers/arxiv_2504_04087/Prelims.lean).
* **Source claim (Lemma 2.3 proof, lines 230–234)**: For $w = \mathrm{abab}$, the proof writes $p(w) = \{a, b, aa, bb, aba, bab\} = sp(w)$ and $|p(w)| = |sp(w)| = 6$.
* **Note**: Neither `aa` (`[0, 0]`) nor `bb` (`[1, 1]`) is a contiguous factor of `abab`, so $p(\mathrm{abab}) = \{a, b, aba, bab\}$ has cardinality $P(\mathrm{abab}) = 4$, strictly less than $SP(\mathrm{abab}) = 6$.
* **Lean counterexample**: [`Papers.arxiv_2504_04087.erratum_abab_palSubwords_ne_scattered`](Papers/arxiv_2504_04087/Prelims.lean) proves `[0, 0] ∉ List.palSubwords [0, 1, 0, 1]`, `[1, 1] ∉ List.palSubwords [0, 1, 0, 1]`, `palSubwordCount [0, 1, 0, 1] = 4`, `scatteredPalSubwordCount [0, 1, 0, 1] = 6`, and `palSubwords [0, 1, 0, 1] ≠ scatteredPalSubwords [0, 1, 0, 1]`.
* **Amended statements**: [`Papers.arxiv_2504_04087.paper_palindrome_iff_getElem_rev`](Papers/arxiv_2504_04087/Prelims.lean), [`Papers.arxiv_2504_04087.paper_palSubwordCount_le_length_le_scattered`](Papers/arxiv_2504_04087/Prelims.lean), and [`List.palSubwordCount_zero_one_zero_one_lt_scatteredPalSubwordCount`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Words/Palindrome.lean).

---

### 5. Section 3 (line 260): Printed expression for $f_7$

* **Source claim**: Lists $f_7 = 01001011001001$ under the recurrence $f_1 = 1$, $f_2 = 0$, $f_n = f_{n-1} f_{n-2}$.
* **Note**: The printed string has length $14$ and contains `11`, whereas $f_7 = f_6 f_5 = 0100101001001$ has length $F_7 = 13$ and contains no adjacent `11`.
* **Lean counterexample**: [`Papers.arxiv_2504_04087.paperFibWord1_seven_ne_source_typo`](Papers/arxiv_2504_04087/FibonacciWordDensity.lean).
* **Amended statements**: [`Papers.arxiv_2504_04087.paperFibWord1_add_two`](Papers/arxiv_2504_04087/FibonacciWordDensity.lean) and [`Papers.arxiv_2504_04087.length_paperFibWord1`](Papers/arxiv_2504_04087/FibonacciWordDensity.lean) (`(paperFibWord1 7).length = Nat.fib 7 = 13`).

---

### 6. Section 3, Example 3 (lines 270–276): Non-occurring subwords `"10101"`, `"101010"` and equal `1/2` letter densities

* **Source claim**: Lists `10101` and `101010` among the first few subwords of the Fibonacci word (line 272) and states that the densities of `0` and `1` in the Fibonacci word are equal and approximately `1/2` (line 276; also line 309 for subwords of length `< 30`).
* **Note**: Neither `"10101"` nor `"101010"` occurs as a contiguous factor of the infinite Fibonacci word (`paperFibInf`). Furthermore, the asymptotic letter densities are $d(0) = 1 / \varphi = \varphi - 1 \approx 0.618034$ and $d(1) = 1 - 1 / \varphi = 1 / \varphi^2 \approx 0.381966$, both irrational and distinct from `1/2`.
* **Lean counterexamples**: [`Papers.arxiv_2504_04087.not_isFactorOfInf_10101_paperFibInf`](Papers/arxiv_2504_04087/FibonacciWordDensity.lean), [`Papers.arxiv_2504_04087.not_isFactorOfInf_101010_paperFibInf`](Papers/arxiv_2504_04087/FibonacciWordDensity.lean), [`Papers.arxiv_2504_04087.not_tendsto_paperFibInf_density_zero_half`](Papers/arxiv_2504_04087/FibonacciWordDensity.lean), and [`Papers.arxiv_2504_04087.not_tendsto_paperFibInf_density_one_half`](Papers/arxiv_2504_04087/FibonacciWordDensity.lean).
* **Amended statements**: [`Papers.arxiv_2504_04087.tendsto_paperFibInf_density_zero`](Papers/arxiv_2504_04087/FibonacciWordDensity.lean), [`Papers.arxiv_2504_04087.tendsto_paperFibInf_density_one`](Papers/arxiv_2504_04087/FibonacciWordDensity.lean), and [`Papers.arxiv_2504_04087.density_zero_paperFibWord1_tendsto`](Papers/arxiv_2504_04087/FibonacciWordDensity.lean).

---

### 7. Section 3, Theorem 3.2 & Table 1 (lines 277–310): Palindrome classification, finite-prefix counts, and Table 1 densities

* **Source claim**: Lists binary palindromes of lengths $2, 3, 4$ in the proof of Theorem 3.2, asserts counts in the first $13$ and $21$ terms (`000`, `111`, `0000`, `1111` once; all others twice), and summarizes palindrome densities in Table 1 as `1/2` (length `2`), `1/13, 2/13` (length `3`), and `1/21, 2/21` (length `4`).
* **Statement discrepancies**:
  1. Eight listed binary strings (`01`, `10`, `001`, `100`, `0001`, `0101`, `1010`, `1100`) are not palindromes.
  2. Six actual binary palindromes of length `2, 3, 4` (`11`, `000`, `111`, `0000`, `0110`, `1111`) never occur as contiguous factors in `paperFibInf`, so their occurrence counts in every prefix (including lengths `13` and `21`) and their asymptotic densities are `0`, not `1`.
  3. In the length-`13` prefix `0100101001001`, the occurring binary palindromes of lengths `2, 3, 4` are `00` (`3`, frequency `3/13`), `010` (`4`, `4/13`), `101` (`1`, `1/13`), and `1001` (`3`, `3/13`); in the length-`21` prefix, their counts are `4`, `8`, `3`, and `4` (`4/21`, `8/21`, `3/21`, `4/21`).
  4. The true asymptotic densities in `paperFibInf` are irrational powers of $1/\varphi$: $d(00) = 1/\varphi^3$, $d(010) = 1/\varphi^2$, $d(101) = 1/\varphi^4$, and $d(1001) = 1/\varphi^3$ (and `0` for all six non-occurring palindromes), none belonging to $\{1/2, 1/13, 2/13, 1/21, 2/21\}$.
* **Lean counterexamples**: [`Papers.arxiv_2504_04087.not_palindrome_table_nonpalindromes`](Papers/arxiv_2504_04087/FibonacciWordDensity.lean), [`Papers.arxiv_2504_04087.not_isFactorOfInf_nonoccurring_palindromes_paperFibInf`](Papers/arxiv_2504_04087/FibonacciWordDensity.lean), [`Papers.arxiv_2504_04087.wordOccCountList_nonoccurring_palindromes_eq_zero`](Papers/arxiv_2504_04087/FibonacciWordDensity.lean), [`Papers.arxiv_2504_04087.inv_goldenRatio_cubed_ne_half`](Papers/arxiv_2504_04087/FibonacciWordDensity.lean), [`Papers.arxiv_2504_04087.inv_goldenRatio_sq_not_mem_thirteenth`](Papers/arxiv_2504_04087/FibonacciWordDensity.lean), [`Papers.arxiv_2504_04087.inv_goldenRatio_pow_four_not_mem_thirteenth`](Papers/arxiv_2504_04087/FibonacciWordDensity.lean), and [`Papers.arxiv_2504_04087.inv_goldenRatio_cubed_not_mem_twentyone`](Papers/arxiv_2504_04087/FibonacciWordDensity.lean).
* **Amended statements**: [`Papers.arxiv_2504_04087.repaired_thm6_2_prefix_13`](Papers/arxiv_2504_04087/FibonacciWordDensity.lean), [`Papers.arxiv_2504_04087.repaired_thm6_2_prefix_21`](Papers/arxiv_2504_04087/FibonacciWordDensity.lean), [`Papers.arxiv_2504_04087.repaired_thm6_2_palindrome_densities`](Papers/arxiv_2504_04087/FibonacciWordDensity.lean), and [`Papers.arxiv_2504_04087.tendsto_paperFibInf_palindrome_density_zero`](Papers/arxiv_2504_04087/FibonacciWordDensity.lean).

---

### 8. Section 3.1, Example 4 & Proposition 3.3 (lines 316–329): `"101"` occurrence count in the first 1000 terms and density `0.089`

* **Source claim**: Example 4 and Proposition 3.3 state that `"101"` occurs `89` times in the first `1000` terms of the Fibonacci word, yielding finite density `0.089` (`8.9%`).
* **Note**: In the first `1000` terms of `paperFibInf`, `[1, 0, 1]` appears `145` times as a contiguous factor of the `1000`-letter prefix (and at `146` sequence start indices `< 1000`). Under the bit-swapped Python convention of Section 3.2 (`pythonFibInf`, $F(1) = 1, F(2) = 10$), `[1, 0, 1]` appears `381` times in the `1000`-letter prefix (`382` start indices `< 1000`). In neither convention is the count `89` (`0.089`), and the true asymptotic density of `[1, 0, 1]` in `paperFibInf` is $1/\varphi^4 \approx 0.145898 \ne 0.089$.
* **Lean counterexamples**: [`Papers.arxiv_2504_04087.wordOccCount_101_paperFibInf_1000_ne_89`](Papers/arxiv_2504_04087/FibonacciWordDensity.lean), [`Papers.arxiv_2504_04087.wordOccCount_101_pythonFibInf_1000_ne_89`](Papers/arxiv_2504_04087/FibonacciWordDensity.lean), and [`Papers.arxiv_2504_04087.not_tendsto_paperFibInf_density_101_0089`](Papers/arxiv_2504_04087/FibonacciWordDensity.lean).
* **Amended statements**: [`Papers.arxiv_2504_04087.wordOccCount_101_paperFibInf_1000`](Papers/arxiv_2504_04087/FibonacciWordDensity.lean), [`Papers.arxiv_2504_04087.wordOccCount_101_pythonFibInf_1000`](Papers/arxiv_2504_04087/FibonacciWordDensity.lean), and [`Papers.arxiv_2504_04087.tendsto_paperFibInf_density_101`](Papers/arxiv_2504_04087/FibonacciWordDensity.lean).

---

### 9. Section 3.1, Proposition 3.4 (lines 335–344): Missing $0 < k$ hypothesis and limit variable in Binet's $k$-Fibonacci proposition

* **Source claim**: Proposition 3.4 states $\lim_{n \to \infty} F_{k,n}/F_{k,n-1} = a$ for the $k$-Fibonacci sequence $F_{k,n+1} = k F_{k,n} + F_{k,n-1}$ without restricting $k > 0$, and writes $a$ instead of the dominant characteristic root $a_1$.
* **Note**: When $k = 0$, the recurrence produces $F_{0,2m} = 0$ and $F_{0,2m+1} = 1$, so the even-indexed ratios $F_{0,2m}/F_{0,2m-1} = 0/1 = 0$ differ from $a_1 = 1$ (while odd-indexed denominators vanish); hence the ratio sequence does not converge to `kFibRootPos 0 = 1`. For all $0 < k$, the ratio converges to `kFibRootPos k`.
* **Lean counterexample**: [`Papers.arxiv_2504_04087.not_tendsto_kFib_zero_div_pred`](Papers/arxiv_2504_04087/AsymptoticsAndCatalan.lean).
* **Amended statements**: [`Papers.arxiv_2504_04087.tendsto_kFib_succ_div_kFib`](Papers/arxiv_2504_04087/AsymptoticsAndCatalan.lean) and [`Papers.arxiv_2504_04087.tendsto_kFib_div_pred`](Papers/arxiv_2504_04087/AsymptoticsAndCatalan.lean) (with explicit hypothesis `0 < k`, plus natural specialization [`Papers.arxiv_2504_04087.tendsto_kFib_natCast_div_pred`](Papers/arxiv_2504_04087/AsymptoticsAndCatalan.lean)).

---

### 10. Section 3.1, Theorem 3.6 (lines 371–376; also lines 92, 333): Right-triangle limit $\sqrt{\lim F_{n+2}/F_n}$

* **Source claim**: Theorem 3.6 states $\sqrt{\lim_{n \to \infty} \frac{F_{n+2}}{F_n}} = \sqrt{\varphi}$ for a right triangle with adjacent side $\sqrt{F_{n+1}}$, opposite side $\sqrt{F_n}$, and hypotenuse $\sqrt{F_{n+2}}$.
* **Note**: Because $F_{n+2}/F_n = (F_{n+2}/F_{n+1})(F_{n+1}/F_n) \to \varphi^2$, the square root $\sqrt{F_{n+2}/F_n}$ converges to $\varphi$, not $\sqrt{\varphi}$ (where $\varphi \ne \sqrt{\varphi}$ since $\varphi > 1$). The ratio whose square root tends to $\sqrt{\varphi}$ is the hypotenuse-to-adjacent quotient $F_{n+2}/F_{n+1}$.
* **Lean counterexample**: [`Papers.arxiv_2504_04087.not_tendsto_sqrt_fib_add_two_div_fib_sqrt_goldenRatio`](Papers/arxiv_2504_04087/AsymptoticsAndCatalan.lean).
* **Amended statements**: [`Papers.arxiv_2504_04087.tendsto_sqrt_fib_add_two_div_fib`](Papers/arxiv_2504_04087/AsymptoticsAndCatalan.lean) (exact limit `φ`) and [`Papers.arxiv_2504_04087.tendsto_sqrt_fib_add_two_div_fib_succ`](Papers/arxiv_2504_04087/AsymptoticsAndCatalan.lean) ($\sqrt{F_{n+2}/F_{n+1}} \to \sqrt{\varphi}$).

---

### 11. Section 3.1, Theorem 3.7 (proof lines 383–449) & Section 5 (line 762): Proof-step density values and binary-expansion rule

* **Source claim**: While the stated limit $\lim_{n \to \infty} F(n)/F(n+1) = \varphi - 1$ holds (and coincides with the density of `0` in `paperFibWord1` and `paperFibInf`), the proof of Theorem 3.7 claims (a) that the density of `1` (and of `0`) equals $\varphi$ (lines 384, 392, 409, 413, 414), (b) that both `0` and `1` have uniform density $\frac{1 + \varphi}{2}$ (lines 414, 762), and (c) that the $n$-th letter of the Fibonacci word is `1` iff the number of `1`s in the binary expansion of $n$ is $\equiv 1 \pmod 3$ (line 396).
* **Proof-step discrepancies**: Both $\varphi$ and $(1 + \varphi)/2$ exceed $1$ and differ from $\varphi - 1$ (the true densities in `paperFibInf` are $1/\varphi = \varphi - 1$ for `0` and $1 - 1/\varphi$ for `1`). Moreover, the binary-ones modulo-`3` rule fails at $n = 2$: `(Nat.digits 2 2).count 1 % 3 = 1`, whereas `List.fibonacciWord 2 = false` (`0`).
* **Lean counterexamples**: [`Papers.arxiv_2504_04087.goldenRatio_ne_goldenRatio_sub_one`](Papers/arxiv_2504_04087/AsymptoticsAndCatalan.lean), [`Papers.arxiv_2504_04087.one_add_goldenRatio_div_two_ne_goldenRatio_sub_one`](Papers/arxiv_2504_04087/AsymptoticsAndCatalan.lean), and [`Papers.arxiv_2504_04087.fibWord_binary_ones_mod_three_false`](Papers/arxiv_2504_04087/AsymptoticsAndCatalan.lean).
* **Amended statements**: [`Papers.arxiv_2504_04087.tendsto_fib_div_fib_succ_eq_goldenRatio_sub_one`](Papers/arxiv_2504_04087/AsymptoticsAndCatalan.lean), [`Papers.arxiv_2504_04087.tendsto_fib_div_fib_pred_eq_goldenRatio`](Papers/arxiv_2504_04087/AsymptoticsAndCatalan.lean), [`Papers.arxiv_2504_04087.tendsto_paperFibInf_density_zero_sub_one`](Papers/arxiv_2504_04087/FibonacciWordDensity.lean), and [`Papers.arxiv_2504_04087.tendsto_paperFibInf_density_one`](Papers/arxiv_2504_04087/FibonacciWordDensity.lean).

---

### 12. Section 3.1, Lemma 3.8 (lines 467–490): Oriented bounds $a > b$ in the integral representation

* **Source claim**: Lemma 3.8 asserts $\lim_{n \to \infty} D(n) = \lim_{n \to \infty} \int_a^b e^{-x(1+1/\tau)} x^{k-1}\,dx$ with $a > b$ and $a, b \in \mathbb{N}$ (also writing $f : \mathbb{N} \to \mathbb{R}$).
* **Note**: Because $0 \le b < a$ in $\mathbb{N}$ and the integrand `densityIntegrand k τ x` is nonnegative on $[b, a]$, reversing the orientation gives $\int_a^b f(x)\,dx = -\int_b^a f(x)\,dx \le 0 < \varphi - 1$ for every $k, \tau \in \mathbb{R}$, so the integral cannot equal or converge to $\varphi - 1$. Reversing the endpoints to $a = 0 < b = 1$ (with $k = 1$) gives a strictly positive continuous integral over $[0, 1]$ matching $\varphi - 1$ for a suitable $\tau > 0$.
* **Lean counterexamples**: [`Papers.arxiv_2504_04087.integral_densityIntegrand_le_zero_of_lt`](Papers/arxiv_2504_04087/AsymptoticsAndCatalan.lean), [`Papers.arxiv_2504_04087.not_tendsto_integral_densityIntegrand_of_lt`](Papers/arxiv_2504_04087/AsymptoticsAndCatalan.lean), and [`Papers.arxiv_2504_04087.not_tendsto_const_integral_densityIntegrand_of_lt`](Papers/arxiv_2504_04087/AsymptoticsAndCatalan.lean).
* **Formalized statement**: [`Papers.arxiv_2504_04087.exists_pos_tau_integral_densityIntegrand_eq_goldenRatio_sub_one`](Papers/arxiv_2504_04087/AsymptoticsAndCatalan.lean).

---

### 13. Section 4, Proposition 4.1, Table 2 & Theorem 4.2 (lines 626–637 & lines 670–723): Table 2 denominator and Catalan-indexed Fibonacci limit

* **Source claim (Table 2 in Section 4, lines 626–637)**: Lists values of $\frac{1}{n+1}\frac{(2n)!}{(n!)^2} - 1$ at $n = 1, 2, 3, 4$ as $-1/2, -1/3, 1/4, 9/5$.
* **Statement discrepancy (Table 2)**: For $n = 1, 2$, $\mathcal{C}_1 - 1 = 0 \ne -1/2$ and $\mathcal{C}_2 - 1 = 1 \ne -1/3$ (in fact $\mathcal{C}_n - 1 \ge 0$ for all $n \ge 0$). The printed values $-1/2, -1/3, 1/4, 9/5$ actually evaluate $\frac{(2n)!}{(n!)^2 (n + 1)^2} - 1$ (matching the $(n+1)^2$ denominator in lines 641–645).
* **Lean witnesses**: [`Papers.arxiv_2504_04087.table_one_catalan_sub_one_one`](Papers/arxiv_2504_04087/AsymptoticsAndCatalan.lean), [`Papers.arxiv_2504_04087.table_one_catalan_sub_one_two`](Papers/arxiv_2504_04087/AsymptoticsAndCatalan.lean), and [`Papers.arxiv_2504_04087.table_one_squared_denom_witness`](Papers/arxiv_2504_04087/AsymptoticsAndCatalan.lean).
* **Source claim (Theorem 4.2, lines 670–675)**: Asserts $D(F(\mathcal{C}_n)) = \lim_{n \to \infty} \frac{F(\mathcal{C}_n + 1)}{F(\mathcal{C}_n)} = 1$.
* **Statement discrepancy (Theorem 4.2)**: Since $\mathcal{C}_n \to \infty$, the Catalan-indexed Fibonacci ratio $F(\mathcal{C}_n + 1)/F(\mathcal{C}_n)$ (equivalently the word-length ratio $|f_{\mathcal{C}_n + 1}| / |f_{\mathcal{C}_n}|$) converges to $\varphi \ne 1$ (and its reciprocal converges to $\varphi - 1 \ne 1$). In the proof (lines 679–721), the limit `1` arises from the auxiliary factorial function `catalanAux n = ((n + 1)(n!)^2 + (2n)!) / (2n)! = 1 + 1 / \mathcal{C}_n`, which satisfies `catalanAux n → 1` and `catalanAux (C_n + 1) / catalanAux (C_n) → 1`.
* **Lean counterexamples**: [`Papers.arxiv_2504_04087.not_tendsto_fib_catalan_succ_div_fib_catalan_one`](Papers/arxiv_2504_04087/AsymptoticsAndCatalan.lean), [`Papers.arxiv_2504_04087.not_tendsto_fib_catalan_div_fib_catalan_succ_one`](Papers/arxiv_2504_04087/AsymptoticsAndCatalan.lean), and [`Papers.arxiv_2504_04087.not_tendsto_length_paperFibWord1_catalan_ratio_one`](Papers/arxiv_2504_04087/FibonacciWordDensity.lean).
* **Amended statements**: [`Papers.arxiv_2504_04087.tendsto_fib_catalan_succ_div_fib_catalan`](Papers/arxiv_2504_04087/AsymptoticsAndCatalan.lean), [`Papers.arxiv_2504_04087.tendsto_fib_catalan_div_fib_catalan_succ`](Papers/arxiv_2504_04087/AsymptoticsAndCatalan.lean), [`Papers.arxiv_2504_04087.tendsto_length_paperFibWord1_catalan_ratio`](Papers/arxiv_2504_04087/FibonacciWordDensity.lean), [`Papers.arxiv_2504_04087.catalanAux_eq_one_add_inv_catalan`](Papers/arxiv_2504_04087/AsymptoticsAndCatalan.lean), [`Papers.arxiv_2504_04087.tendsto_catalanAux_one`](Papers/arxiv_2504_04087/AsymptoticsAndCatalan.lean), and [`Papers.arxiv_2504_04087.tendsto_catalanAux_catalan_ratio_one`](Papers/arxiv_2504_04087/AsymptoticsAndCatalan.lean).

## Source & Attribution

* **Title**: Dynamic and Programmatic Analysis of Fibonacci Word Density
* **Authors**: Duaa Abdullah and Jasem Hamoud (The Moscow Institute of Physics and Technology)
* **Copyright**: Copyright © 2025 Duaa Abdullah and Jasem Hamoud (retained under the Creative Commons Attribution 4.0 International license)
* **Source**: <https://arxiv.org/abs/2504.04087> (`arXiv:2504.04087v2`, dated `2025-04-09`, `math.CO`; local source TeX at `main.tex`)
* **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — <https://creativecommons.org/licenses/by/4.0/> (legalcode: <https://creativecommons.org/licenses/by/4.0/legalcode>)
* **Disclaimer of Warranties**: Both the source preprint and this adapted formalization are provided "as is", without warranties of any kind (see Section 5 of CC BY 4.0 at <https://creativecommons.org/licenses/by/4.0/legalcode>).
* **Modifications / Adaptation Notice**: This Lean 4 formalization ([`Papers/arxiv-2504.04087.lean`](Papers/arxiv_2504_04087/), [`Prelims.lean`](Papers/arxiv_2504_04087/Prelims.lean), [`FibonacciWordDensity.lean`](Papers/arxiv_2504_04087/FibonacciWordDensity.lean), [`AsymptoticsAndCatalan.lean`](Papers/arxiv_2504_04087/AsymptoticsAndCatalan.lean), `README.md`) is an AI-generated formalization adapted from the source preprint by translating and proving its mathematical definitions, theorems, and examples in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundational Assumptions

* **Axioms**: Every theorem in [`Papers.arxiv_2504_04087`](Papers/arxiv_2504_04087/) and its supporting modules is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
* **Coverage**: Covers all formalizable mathematical definitions, lemmas, propositions, theorems, observations, and symbolic/numerical examples across Sections 1–5 of `main.tex` (`arXiv:2504.04087`, `2025-04-09`).
* **Non-formalized programmatic/visual artifacts**: Mathematica plots (`Bound.eps`, `d1.eps`–`d10.eps`, `fja1`) and raw Python console scripts (Sections 2 and 3.2) are not executed as graphics or terminal I/O; their mathematical content (finite-prefix letter/factor counts, palindrome checks, and limiting ratios) is proved directly in Lean. Note also that Observation 3.10 (lines 502–514) states a heuristic exponential-sum approximation and then explicitly notes that its limit is `0 ≠ φ - 1` (`tendsto_exp_neg_sum_goldenRatio_sub_one`, `not_tendsto_exp_neg_sum_goldenRatio_sub_one`).
* **Repaired discrepancies**: Thirteen compiled preprint claims or proof steps that fail literally as printed are refuted with compiling Lean counterexamples on canonical objects and accompanied by sharp amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Source section (`main.tex`) | Lean module | Principal declarations |
|:--- |:--- |:--- |
| Entrypoint & full re-export | [`Papers.arxiv_2504_04087`](Papers/arxiv_2504_04087/) | Re-exports `Prelims`, `FibonacciWordDensity`, `AsymptoticsAndCatalan` |
| Sec. 1.1: Free monoids, `A^+`, lengths, letter & subset counts | [`Prelims.lean`](Papers/arxiv_2504_04087/Prelims.lean) | `NonemptyWord`, `nonemptyWordEquivFreeMonoidNeOne`, `freeMonoidLength`, `wordLetterCount`, `wordSubsetCount`, `sum_wordLetterCount_eq_length` |
| Sec. 1.2 & Prop. 1.1: Binary/ternary square-free words, Lothaire morphism, Brandenburg bounds | [`Prelims.lean`](Papers/arxiv_2504_04087/Prelims.lean) | `paper_binarySquareFreeWords_iff`, `paper_length_le_three_of_isSquareFree`, `paper_lothaireMorph_eq`, `paper_isSquareFree_ternarySquareFreeInf`, `paper_ternarySquareFreeCount_bounds_ge_eight`, `erratum_ternarySquareFreeCount_lower_counterexamples`, `erratum_ternarySquareFreeCount_upper_counterexamples` |
| Sec. 2, Prop. 2.1–2.2 & Lem. 2.3–2.4: Palindromes, scattered palindromic subwords, complexity bounds | [`Prelims.lean`](Papers/arxiv_2504_04087/Prelims.lean) | `paper_palindrome_iff_getElem_rev`, `paper_palSubwordCount_le_length_le_scattered`, `paper_scatteredPalSubwordCount_eq_sum_length`, `paper_scatteredPalSubwordCount_append_sub_le_fib`, `erratum_abab_palSubwords_ne_scattered` |
| Sec. 1, Sec. 3 & Prop. 3.1: Finite/infinite Fibonacci word, aperiodicity, fourth-power-freeness | [`FibonacciWordDensity.lean`](Papers/arxiv_2504_04087/FibonacciWordDensity.lean) | `paperFibWord1`, `paperFibWord1_eq_fibonacciWordIter`, `length_paperFibWord1`, `count_zero_paperFibWord1`, `count_one_paperFibWord1`, `paperFibInf`, `paperFibInf_not_eventually_periodic`, `paperFibInf_no_fourth_power` |
| Sec. 3, Thm. 3.2 & Table 1: Palindrome prefix counts (`13`, `21`) and asymptotic densities | [`FibonacciWordDensity.lean`](Papers/arxiv_2504_04087/FibonacciWordDensity.lean) | `repaired_thm6_2_prefix_13`, `repaired_thm6_2_prefix_21`, `repaired_thm6_2_palindrome_densities`, `tendsto_paperFibInf_palindrome_density_zero`, `tendsto_paperFibInf_density_zero`, `tendsto_paperFibInf_density_one` |
| Sec. 3.1 (Prop. 3.3) & Sec. 3.2: `"101"` counts at `N = 1000`, swapped Python convention, limiting density | [`FibonacciWordDensity.lean`](Papers/arxiv_2504_04087/FibonacciWordDensity.lean) | `wordOccCount_101_paperFibInf_1000`, `pythonFibInf`, `pythonFibWord`, `wordOccCount_101_pythonFibInf_1000`, `tendsto_paperFibInf_density_101` |
| Sec. 3.1, Prop. 3.4–3.5 & Thm. 3.6–3.7: $k$-Fibonacci Binet formula, Fibonacci limits, right triangle | [`AsymptoticsAndCatalan.lean`](Papers/arxiv_2504_04087/AsymptoticsAndCatalan.lean) | `kFib`, `kFib_binet`, `tendsto_kFib_div_pred`, `fib_binet_formula`, `tendsto_fib_atTop`, `fib_sqrt_pythagorean`, `tendsto_sqrt_fib_add_two_div_fib_succ`, `tendsto_fib_div_fib_succ_eq_goldenRatio_sub_one` |
| Sec. 3.1, Lem. 3.8–3.9 & Obs. 3.10: Integral representation and exponential-sum observation | [`AsymptoticsAndCatalan.lean`](Papers/arxiv_2504_04087/AsymptoticsAndCatalan.lean) | `densityIntegrand`, `integral_densityIntegrand_le_zero_of_lt`, `exists_pos_tau_integral_densityIntegrand_eq_goldenRatio_sub_one`, `tendsto_exp_neg_sum_goldenRatio_sub_one` |
| Sec. 4, Prop. 4.1, Table 2 & Thm. 4.2: Catalan-indexed Fibonacci recurrences and ratio limits | [`FibonacciWordDensity.lean`](Papers/arxiv_2504_04087/FibonacciWordDensity.lean), [`AsymptoticsAndCatalan.lean`](Papers/arxiv_2504_04087/AsymptoticsAndCatalan.lean) | `paperFibWord1_catalan_recurrence`, `tendsto_length_paperFibWord1_catalan_ratio`, `catalanFormula_eq`, `fib_catalan_recurrence`, `table_one_catalan_sub_one_one`, `table_one_catalan_sub_one_two`, `table_one_squared_denom_witness`, `tendsto_fib_catalan_succ_div_fib_catalan`, `catalanAux`, `tendsto_catalanAux_catalan_ratio_one` |
| Sec. 4.1: Fuzzy Fibonacci word example | [`AsymptoticsAndCatalan.lean`](Papers/arxiv_2504_04087/AsymptoticsAndCatalan.lean) | `fuzzyWordMembership`, `fuzzyFibWord`, `exampleFuzzyMembership`, `fuzzyWordMembership_example_fib`, `fuzzyWordMembership_example_add_two` |

## Supporting Combinatorics & Linear Recurrence Modules

Reusable combinatorics-on-words and linear-recurrence machinery used by this formalization is developed in the shared repository libraries:
* [`PaperLib/Combinatorics/Words/Palindrome.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Words/Palindrome.lean) — palindromic complexity bounds ($P(w) \le |w| \le SP(w)$) and Fibonacci increment bounds.
* [`PaperLib/Combinatorics/Words/SquareFree.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Words/SquareFree.lean) — binary square-free classification, Lothaire's morphism, infinite ternary square-free words, and Brandenburg's exponential bounds (`3 ≤ n` lower bound, `n ≤ 4 ∨ 8 ≤ n` upper bound).
* [`PaperLib/Combinatorics/Words/FibonacciDensity.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Words/FibonacciDensity.lean) — Fibonacci substitution injectivity, factor avoidance, fourth-power-freeness, exact limiting densities of letters and palindromic factors, and exact `1000`-term occurrence counts.
* [`PaperLib/Combinatorics/Words/FibonacciWord.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Words/FibonacciWord.lean) and [`PaperLib/Algebra/LinearRecurrence/Lucas.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/LinearRecurrence/Lucas.lean).
