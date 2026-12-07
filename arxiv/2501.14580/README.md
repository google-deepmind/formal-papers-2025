# The Best Two-Term Underapproximation Using Numbers From Fibonacci-Type Sequences

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mark Shiliaev, *"The Best Two-Term Underapproximation Using Numbers From Fibonacci-Type Sequences"*, `arXiv:2501.14580v1` (24 January 2025).

## Formalization Notes

The notes below record the statement and proof-step discrepancies observed while formalizing Mark Shiliaev, *"The Best Two-Term Underapproximation Using Numbers From Fibonacci-Type Sequences"*, `arXiv:2501.14580v1` (24 January 2025).

### 1. Repeated-Index vs. Distinct-Index Two-Term Underapproximations in Theorem 1.1, Proposition 4.1, and Proposition 4.2

#### Source locations (`main.tex`, `arXiv:2501.14580v1`)

- **Section 1, lines 231–237**: Defines $g_2(\theta)$ as the smallest index $n \ge g_1(\theta)$ satisfying $1 / a_{g_2(\theta)} < \theta - 1 / a_{g_1(\theta)}$, sets $\mathcal{G}(\theta) := 1 / a_{g_1(\theta)} + 1 / a_{g_2(\theta)}$, and defines the candidate collection with non-strict index order $1 \le m \le n$:
  $$\mathcal{A}(\theta, 2) = \left\{\frac{1}{a_m} + \frac{1}{a_n} \,:\, 1 \le m \le n \text{ and } \frac{1}{a_m} + \frac{1}{a_n} < \theta\right\}.$$
- **Section 1, Theorem 1.1 (lines 240–245)**: States that for $\theta \in (0, 1]$, $\mathcal{G}(\theta)$ is the best underapproximation out of $\mathcal{A}(\theta, 2)$ if and only if
  $$\theta \notin \bigcup_{n=0}^\infty \left(\frac{1}{a_{2n+3}} + \frac{1}{a_{2n+4}},\, \frac{1}{a_{2n+2}} + \frac{1}{a_{2n+3+\xi(n)}}\right].$$
- **Section 3, proof of Theorem 1.1 (lines 389–395)**: In the converse direction, line 390 concludes for odd $k = g_1(\theta)$ from Corollary 2.4 ($1 / a_k > 1 / a_{k+1} + 1 / a_{k+2}$) that $\mathcal{G}(\theta)$ is greatest, and line 391 writes for even $k = 2m + 2$ that suboptimality yields indices $\ell_2 > \ell_1 > 2m + 2$ with $\mathcal{G}(\theta) < 1 / a_{\ell_1} + 1 / a_{\ell_2} < \theta$.
- **Section 4, Proposition 4.1 (lines 409–413) and Proposition 4.2 (lines 438–444)**: Specialize Theorem 1.1 to the shifted Fibonacci sequence $a_n = F_{n+1}$ and shifted Lucas sequence $a_n = L_{n+2}$.

#### Mathematical explanation

In the classical unrestricted case $A = \mathbb{N}$, allowing $m = n$ in $\mathcal{A}(\theta, 2)$ does not enlarge the supremum of two-term sums below $\theta$, because $2 / (2k) = 1 / k$ and $2 / (2k+1) = 1 / (k+1) + 1 / ((k+1)(2k+1))$. For a Fibonacci-type sequence $(a_n)_{n=0}^\infty$, however, $2 / a_{k+1}$ need not decompose as a sum of two distinct reciprocals from $(a_n)_{n=1}^\infty$.

When $m = n$ is permitted in $\mathcal{A}(\theta, 2)$ as written on line 237, the diagonal candidate $(\ell_1, \ell_2) = (k+1, k+1)$ satisfies $1 / a_k < 2 / a_{k+1} < 1 / a_{k-1}$ for every $k \ge 2$ (and $1 / a_1 < 2 / a_2 < 1$ whenever $a_0 < a_1$), and exceeds $\mathcal{G}(\theta)$ on a nonempty half-open subinterval of the $g_1(\theta) = k$ stratum outside the union stated in Theorem 1.1, Proposition 4.1, and Proposition 4.2. Conversely, when two-term Egyptian underapproximations are restricted to distinct sequence indices ($g_2^{\ne}(\theta) > g_1(\theta)$ and $1 \le m < n$), the argument in Section 3 goes through without change and yields the exact interval unions stated in Theorem 1.1, Proposition 4.1, and Proposition 4.2.

#### Verified Lean counterexamples under all standing assumptions

1. **Universal counterexample for every Fibonacci-type sequence** (`MainTheorem.lean`: `Papers.arxiv_2501_14580.universalCounterexample_mem_Ioc`, `Papers.arxiv_2501_14580.universalCounterexample_notMem_strictSuboptimalSet`, `Papers.arxiv_2501_14580.not_isGreatest_greedyTwoTerm_universalCounterexample`, `Papers.arxiv_2501_14580.not_iff_isGreatest_greedyTwoTerm_of_isFibTypeSeq`):
   For any sequence $a : \mathbb{N} \to \mathbb{Z}$ satisfying Conditions a)–c) (`IsFibTypeSeq a`), setting $\theta = 1 / a_2 + 1 / a_4 \in (0, 1]$ gives $\xi(0) \ge 2$, so $\theta$ lies outside $\bigcup_{n=0}^\infty (1/a_{2n+3} + 1/a_{2n+4},\, 1/a_{2n+2} + 1/a_{2n+3+\xi(n)}]$, while $g_1(\theta) = 2$, $g_2(\theta) = 5$, and $\mathcal{G}(\theta) = 1 / a_2 + 1 / a_5 < 2 / a_3 = 1 / a_3 + 1 / a_3 < \theta$.
2. **Concrete Fibonacci counterexamples (`Proposition 4.1`)** (`Applications.lean`: `Papers.arxiv_2501_14580.not_isGreatest_greedyTwoTerm_fibShiftSeq_seven_div_ten`, `Papers.arxiv_2501_14580.not_isGreatest_greedyTwoTerm_fibShiftSeq_fortyOne_div_hundred`, `Papers.arxiv_2501_14580.not_iff_isGreatest_greedyTwoTerm_fibShiftSeq`):
   For $a_n = F_{n+1}$ (`fibShiftSeq`):
   - At $\theta = 7 / 10 \in (0, 1]$ (even $g_1 = 2$): $\theta > 23 / 42 = 1 / F_3 + 1 / F_8$ lies outside $\bigcup_{n=0}^\infty (1/F_{2n+4} + 1/F_{2n+5},\, 1/F_{2n+3} + 1/F_{6n+8}]$, while $\mathcal{G}(7/10) = 1/2 + 1/8 = 5/8 < 2/3 = 1/a_3 + 1/a_3 < 7/10$.
   - At $\theta = 41 / 100 \in (0, 1]$ (odd $g_1 = 3$): $\theta$ lies strictly between the $n = 1$ right endpoint $382 / 1885$ and the $n = 0$ left endpoint $8 / 15$, while $\mathcal{G}(41/100) = 1/3 + 1/21 = 8/21 < 2/5 = 1/a_4 + 1/a_4 < 41/100$.
3. **Concrete Lucas counterexamples (`Proposition 4.2`)** (`Applications.lean`: `Papers.arxiv_2501_14580.not_isGreatest_greedyTwoTerm_lucasShiftSeq_nineteen_div_hundred`, `Papers.arxiv_2501_14580.not_iff_isGreatest_greedyTwoTerm_lucasShiftSeq`, `Papers.arxiv_2501_14580.isGreatest_strict_and_not_compiled_lucasShiftSeq_three_div_ten`):
   For $a_n = L_{n+2}$ (`lucasShiftSeq`):
   - At $\theta = 19 / 100 \in (0, 1]$ ($g_1 = 2$): $\theta > 206 / 1393 = 1 / L_4 + 1 / L_{11}$ lies outside $\bigcup_{n=0}^\infty (1/L_{2n+5} + 1/L_{2n+6},\, 1/L_{2n+4} + 1/L_{6n+11}]$, while $\mathcal{G}(19/100) = 1/7 + 1/29 = 36/203 < 2/11 = 1/a_3 + 1/a_3 < 19/100$.
   - At $\theta = 3 / 10 \in (0, 1]$ ($g_1 = 1$): $\theta$ lies in the $g_1(\theta) = 1$ repeated-denominator interval $(2 / L_4, 1 / L_3 + 1 / L_6] = (2 / 7, 11 / 36]$, where $2 / L_4 = 2 / 7$ also exceeds $\mathcal{G}(3/10)$ while `strictGreedyTwoTerm lucasShiftSeq (3 / 10)` remains optimal among distinct-denominator candidates.

#### Sharp repaired characterizations proved in Lean

Both interpretations are formalized cleanly without weakening conclusions or adding artificial hypotheses:

1. **Distinct-denominator characterizations (`1 ≤ m < n`, `g₂ > g₁`)**:
   - General sequences (Theorem 1.1): `Papers.arxiv_2501_14580.isGreatest_strictGreedyTwoTerm_iff` (`MainTheorem.lean`) proves that for every `IsFibTypeSeq a` and $\theta \in (0, 1]$, `strictGreedyTwoTerm a θ` is greatest in `strictTwoTermUnderapproxSet a θ` if and only if $\theta \notin \bigcup_{n=0}^\infty (1/a_{2n+3} + 1/a_{2n+4},\, 1/a_{2n+2} + 1/a_{2n+3+\xi(n)}]$.
   - Shifted Fibonacci & Lucas sequences (Propositions 4.1 & 4.2): `Papers.arxiv_2501_14580.isGreatest_strictGreedyTwoTerm_fibShiftSeq_iff` (equivalently `Papers.arxiv_2501_14580.isGreatest_greedyTwoTerm_mem_strictSet_fibShiftSeq_iff` since `greedyTwoTerm` and `strictGreedyTwoTerm` coincide on `fibShiftSeq` over $(0, 1]$) and `Papers.arxiv_2501_14580.isGreatest_strictGreedyTwoTerm_lucasShiftSeq_iff` (`Applications.lean`).
2. **Repeated-denominator characterizations (`1 ≤ m ≤ n`, `g₂ ≥ g₁`)**:
   - Using the five-step identity $a_n a_{n+5} - a_{n+2} a_{n+3} = 2(-1)^n \chi$ (`Preliminaries.lean`: `IsFibTypeSeq.mul_add_five_sub_mul_add_two_add_three`), the repeated-denominator suboptimal locus `repeatSuboptimalSet a` decomposes explicitly as
     $$\bigcup_{n=0}^\infty \left(\frac{2}{a_{2n+3}},\, \frac{1}{a_{2n+2}} + \frac{1}{a_{2n+4}}\right] \;\cup\; \bigcup_{n=0}^\infty \left(\frac{2}{a_{2n+4}},\, \frac{1}{a_{2n+3}} + \frac{1}{a_{2n+6}}\right] \;\cup\; \begin{cases} \left(\dfrac{2}{a_2},\, \dfrac{1}{a_1} + \dfrac{1}{a_{m_1}}\right] & \text{if } a_0 < a_1, \\[6pt] \emptyset & \text{if } a_0 = a_1, \end{cases}$$
     where $m_1 = \text{firstRepeatThreshold}(a)$ (`= 4`, i.e. $L_6$, for $a_n = L_{n+2}$).
   - `Papers.arxiv_2501_14580.isGreatest_greedyTwoTerm_iff` (`MainTheorem.lean`), `Papers.arxiv_2501_14580.isGreatest_greedyTwoTerm_fibShiftSeq_iff`, and `Papers.arxiv_2501_14580.isGreatest_greedyTwoTerm_lucasShiftSeq_iff` (`Applications.lean`) prove that `greedyTwoTerm a θ` is greatest in `twoTermUnderapproxSet a θ` if and only if $\theta$ avoids the union of the distinct-denominator suboptimal set with `repeatSuboptimalSet a`.

### 2. Binet Odd-Index Signs and Shift Index in the Proofs of Propositions 4.1 and 4.2

#### Source locations (`main.tex`, `arXiv:2501.14580v1`)

- **Section 4, proof of Proposition 4.1 (lines 420–429)**: Writes $F_k = (\varphi^k - \varphi^{-k}) / \sqrt{5}$ for all $k \in \{2n+3, 2n+4, 2n+5\}$, leading to
  $$F_{2n+3} F_{2n+4} F_{2n+5} = \frac{F_{6n+12} - F_{2n+6} - F_{2n+4} - F_{2n+2}}{5} = \frac{3 F_{6n+9} + 2 F_{6n+8} - F_{2n+7} + F_{2n+1}}{5}.$$
- **Section 4, proof of Proposition 4.2 (lines 452–455, 457, and 459–462)**:
  - Lines 452–455 write $L_k = \varphi^k + \varphi^{-k}$ for all $k \in \{2n+4, 2n+5, 2n+6\}$, leading to
    $$\frac{L_{2n+4} L_{2n+5} L_{2n+6}}{5} = \frac{L_{6n+15} + L_{2n+7} + L_{2n+5} + L_{2n+3}}{5} = \frac{3 L_{6n+12} + 2 L_{6n+11} + L_{2n+8} - L_{2n+2}}{5}.$$
  - Line 457 writes $L_{2n+4} F_{\xi(n)} + L_{2n+5} F_{\xi(n)+1} = L_{2n+4+\xi(n)}$.

#### Mathematical explanation

In Binet's formulas $F_k = (\varphi^k - (-\varphi)^{-k}) / \sqrt{5}$ and $L_k = \varphi^k + (-\varphi)^{-k}$, the conjugate root is $\psi = -\varphi^{-1}$, so the second term alternates sign with parity (`ψ^k = (-1)^k φ^{-k}`). Omitting `(-1)^k` at the odd indices $k \in \{2n+3, 2n+5\}$ changes the sign of the lower-order cross terms in both triple-product identities:
- Because $-(-\varphi)^{-(2n+3)} = +\varphi^{-(2n+3)}$ and $-(-\varphi)^{-(2n+5)} = +\varphi^{-(2n+5)}$, the true Fibonacci triple-product identity is $5 F_{2n+3} F_{2n+4} F_{2n+5} = F_{6n+12} + 2 F_{2n+4}$. Since $F_{6n+12} = 3 F_{6n+9} + 2 F_{6n+8}$ and $F_{2n+4} < F_{6n+7}$, the bracketing inequalities $F_{6n+8} \le F_{2n+3} F_{2n+4} F_{2n+5} < F_{6n+9}$ remain true and still give $\xi(n) = 4n + 4$ (when $a_n = F_{n+1}$).
- Similarly, $(-\varphi)^{-(2n+5)} = -\varphi^{-(2n+5)}$ yields the true Lucas triple-product identity $L_{2n+4} L_{2n+5} L_{2n+6} = L_{6n+15} + 2 L_{2n+5}$. Since $L_{6n+15} = 3 L_{6n+12} + 2 L_{6n+11}$ and $L_{2n+5} < L_{6n+10}$, the bracketing inequalities $5 L_{6n+11} \le L_{2n+4} L_{2n+5} L_{2n+6} < 5 L_{6n+12}$ remain true.
- On line 457, substituting $a_m = L_{m+2}$ into Lemma 2.1 (`a_{2n+2} F_{\xi(n)} + a_{2n+3} F_{\xi(n)+1} = a_{2n+3+\xi(n)}`) gives $L_{2n+4} F_{\xi(n)} + L_{2n+5} F_{\xi(n)+1} = L_{2n+5+\xi(n)}$ rather than $L_{2n+4+\xi(n)}$, which aligns the threshold index $2n + 5 + \xi(n) = 6n + 11$ with $\xi(n) = 4n + 6$ in Proposition 4.2.

#### Verified Lean counterexamples and amended identities

1. **Fibonacci triple-product counterexamples & repair** (`Thresholds.lean`: `Papers.arxiv_2501_14580.not_five_mul_fib_cubic_sub_zero`, `Papers.arxiv_2501_14580.not_five_mul_fib_cubic_sub`, repaired by `Papers.arxiv_2501_14580.five_mul_fib_cubic`, `Papers.arxiv_2501_14580.fib_six_mul_add_eight_le_cubic`, and `Papers.arxiv_2501_14580.fib_cubic_lt_fib_six_mul_add_nine`):
   At $n = 0$, $5 F_3 F_4 F_5 = 150 \ne 132 = F_{12} - F_6 - F_4 - F_2 = 3 F_9 + 2 F_8 - F_7 + F_1$, and equality fails for every $n \ge 0$, whereas `five_mul_fib_cubic` proves $5 F_{2n+3} F_{2n+4} F_{2n+5} = F_{6n+12} + 2 F_{2n+4}$ and gives `xiThreshold fibShiftSeq n = 4 * n + 4`.
2. **Lucas triple-product counterexamples & repair** (`Thresholds.lean`: `Papers.arxiv_2501_14580.not_lucas_cubic_add_zero`, `Papers.arxiv_2501_14580.not_lucas_cubic_add`, repaired by `Papers.arxiv_2501_14580.lucas_cubic_eq`, `Papers.arxiv_2501_14580.five_mul_lucas_six_mul_add_eleven_le_cubic`, and `Papers.arxiv_2501_14580.lucas_cubic_lt_five_mul_lucas_six_mul_add_twelve`):
   At $n = 0$, $L_4 L_5 L_6 = 1386 \ne 1408 = L_{15} + L_7 + L_5 + L_3 = 3 L_{12} + 2 L_{11} + L_8 - L_2$, and equality fails for every $n \ge 0$, whereas `lucas_cubic_eq` proves $L_{2n+4} L_{2n+5} L_{2n+6} = L_{6n+15} + 2 L_{2n+5}$.
3. **Lucas linear shift counterexample & repair** (`Thresholds.lean`: `Papers.arxiv_2501_14580.not_lucas_add_fib_eq_lucas_zero`, repaired by `Papers.arxiv_2501_14580.lucas_two_mul_add_four_mul_fib_add_eq` and `Preliminaries.lean`: `Papers.arxiv_2501_14580.IsFibTypeSeq.two_mul_add_three_add_eq`):
   At $n = 0, \xi(0) = 0$, $L_4 F_0 + L_5 F_1 = 11 \ne 7 = L_4$; the exact identity is $L_{2n+4} F_k + L_{2n+5} F_{k+1} = L_{2n+5+k}$, giving `xiThreshold lucasShiftSeq n = 4 * n + 6`.

## Source & Attribution

- **Title**: The Best Two-Term Underapproximation Using Numbers From Fibonacci-Type Sequences
- **Author**: Mark Shiliaev (Department of Mathematics, Texas A&M University)
- **Copyright**: Copyright © 2025 Mark Shiliaev (retained under the Creative Commons license below)
- **Source**: https://arxiv.org/abs/2501.14580 — formalized version: `arXiv:2501.14580v1` (submitted 24 January 2025, `math.NT`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical summary: https://creativecommons.org/licenses/by/4.0/ ; full legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: Pursuant to Section 5 of the Creative Commons Attribution 4.0 International Public License (https://creativecommons.org/licenses/by/4.0/legalcode), the original preprint is provided "as-is" and "as-available", without warranties or representations of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2501_14580/` and the accompanying `README.md` constitute an AI-generated formalization adapted from `arXiv:2501.14580v1`, translating its definitions, theorems, and proofs into Lean 4 (together with formalization notes and repaired characterizations documented in `## Formalization Notes`). No endorsement by, or affiliation with, the original author is implied.

## Mathematical Scope

Every formalizable definition, remark, lemma, corollary, proposition, and theorem in `arXiv:2501.14580v1` is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved conjecture hypotheses. Section 5 (*Further investigation*) consists solely of informal prose remarks on open problems and contains no theorem statements.

For the general-subset greedy construction in Section 1, `greedySeq A θ` uses 0-based indexing (`greedySeq A θ n` corresponds to $c_{n+1}$) over unbounded positive integer subsets `IsUnboundedPosNatSet A`, and the Section 4 specializations (Propositions 4.1 and 4.2) state Section 1's standing domain hypothesis $\theta \in (0, 1]$ explicitly.

For an integer sequence $(a_n)_{n=0}^\infty$ satisfying
1. $a_0 > 0$, $a_1 \ge 1$, $a_0 \le a_1$,
2. $a_n = a_{n-1} + a_{n-2}$ for $n \ge 2$, and
3. $\chi := a_0^2 + a_1 a_0 - a_1^2 > 0$,

and a target real $\theta \in (0, 1]$, the greedy algorithm chooses $g_1(\theta) \ge 1$ minimal with $1 / a_{g_1(\theta)} < \theta$ and $g_2(\theta)$ minimal with $1 / a_{g_2(\theta)} < \theta - 1 / a_{g_1(\theta)}$.

As documented in `## Formalization Notes`, Section 1 (`main.tex`, lines 231 and 237) writes non-strict index bounds $g_2(\theta) \ge g_1(\theta)$ and $1 \le m \le n$ in the candidate set $\mathcal{A}(\theta, 2)$, whereas the converse argument in Section 3 (`main.tex`, lines 389–395) assumes strictly increasing indices $\ell_1 < \ell_2$ (distinct denominators). When repeated indices $m = n$ are allowed in $\mathcal{A}(\theta, 2)$, doubled reciprocals $2 / a_{k+1}$ create additional intervals on which $\mathcal{G}(\theta)$ is strictly exceeded outside the union in Theorem 1.1, Proposition 4.1, and Proposition 4.2. Both sharp formulations are proved in full:
- **Distinct-denominator formulation** ($g_2^{\ne}(\theta) > g_1(\theta)$ and $1 \le m < n$, `strictGreedyTwoTerm` / `strictTwoTermUnderapproxSet`): Theorem 1.1, Proposition 4.1, and Proposition 4.2 hold with the exact half-open interval unions written in the paper.
- **Repeated-denominator formulation** ($g_2(\theta) \ge g_1(\theta)$ and $1 \le m \le n$, `greedyTwoTerm` / `twoTermUnderapproxSet`): Theorem 1.1, Proposition 4.1, and Proposition 4.2 hold after adjoining the explicit repeated-denominator intervals on which $2 / a_{k+1}$ exceeds $\mathcal{G}(\theta)$.

## Section-to-Module Mapping

All declarations live in `namespace Papers.arxiv_2501_14580`.

| Paper Section (`arXiv:2501.14580v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1: Introduction, sequence conditions, greedy definitions, Equation `(1.1)`, Remark 1.2 | `Papers/arxiv_2501_14580/Defs.lean` | `invFloor`, `greedySeq`, `fibTypeDiscr`, `IsFibTypeSeq`, `fibShiftSeq`, `lucasShiftSeq`, `greedyFirstIdx`, `greedySecondIdx`, `greedyTwoTerm`, `twoTermUnderapproxSet`, `strictGreedySecondIdx`, `strictGreedyTwoTerm`, `strictTwoTermUnderapproxSet`, `xiThreshold`, `remark_xiThreshold_zero_lt`, `isGreatest_xiThreshold`, `firstRepeatThreshold` |
| Section 2 & Appendix: Preliminary identities and reciprocal inequalities (Equations `(2.1)`–`(2.5)`, Lemmas 2.1, 2.2, 2.6, Corollaries 2.3–2.5) | `Papers/arxiv_2501_14580/Preliminaries.lean` | `IsFibTypeSeq.apply_eq_intFib_linear`, `IsFibTypeSeq.add_apply_eq_intFib_linear`, `IsFibTypeSeq.mul_add_three_sub_mul_add_one_add_two`, `isGreatest_xiThreshold_inv`, `isGreatest_xiThreshold_twoTerm`, `one_div_odd_sub_even_sub_odd_pos`, `one_div_odd_add_even_sub_even_pos`, `one_div_even_sub_odd_sub_odd_add_two_pos`, `IsFibTypeSeq.mul_add_five_sub_mul_add_two_add_three` (with Equation `(2.1)` provided upstream by `Int.fib_add`) |
| Section 1 & Section 3: Theorem 1.1 and proof of optimality characterizations | `Papers/arxiv_2501_14580/MainTheorem.lean` | `strictSuboptimalSet`, `isGreatest_strictGreedyTwoTerm_iff`, `not_isGreatest_greedyTwoTerm_universalCounterexample`, `not_iff_isGreatest_greedyTwoTerm_of_isFibTypeSeq`, `repeatSuboptimalSet`, `isGreatest_greedyTwoTerm_iff`, `isGreatest_strict_and_compiled_one_div_a1` |
| Section 4: Cubic Fibonacci/Lucas identities, explicit evaluation of $\xi(n)$, and Section 4 proof-step discrepancy witnesses | `Papers/arxiv_2501_14580/Thresholds.lean` | `five_mul_fib_cubic`, `xiThreshold_fibShiftSeq`, `lucas_cubic_eq`, `xiThreshold_lucasShiftSeq`, `firstRepeatThreshold_lucasShiftSeq`, `not_five_mul_fib_cubic_sub_zero`, `not_five_mul_fib_cubic_sub`, `not_lucas_cubic_add_zero`, `not_lucas_cubic_add`, `not_lucas_add_fib_eq_lucas_zero`, `lucas_two_mul_add_four_mul_fib_add_eq` |
| Section 4: Propositions 4.1 and 4.2 (Fibonacci and Lucas characterizations and concrete benchmarks) | `Papers/arxiv_2501_14580/Applications.lean` | `isGreatest_strictGreedyTwoTerm_fibShiftSeq_iff`, `not_isGreatest_greedyTwoTerm_fibShiftSeq_seven_div_ten`, `not_isGreatest_greedyTwoTerm_fibShiftSeq_fortyOne_div_hundred`, `isGreatest_greedyTwoTerm_fibShiftSeq_iff`, `isGreatest_strictGreedyTwoTerm_lucasShiftSeq_iff`, `not_isGreatest_greedyTwoTerm_lucasShiftSeq_nineteen_div_hundred`, `isGreatest_greedyTwoTerm_lucasShiftSeq_iff` |
