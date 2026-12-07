# Certain Representation of the Rationals With Bounded Partial Quotients

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Franciszek Kobus**, *Certain Representation of the Rationals With Bounded Partial Quotients* (compiled LaTeX title: *Collatz Representations With Bounded Partial Quotients*), `arXiv:2504.07970v4`.

## Scope

Every definition, construction, lemma, proposition, theorem, corollary, remark, and numerical example in `main.tex` (`arXiv:2504.07970v4`) is formalized inside `namespace Papers.arxiv_2504_07970` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `megatheorem` dependencies.

- **Open-conjecture hypotheses**: Remark 4.6 (`FurtherResults.lean`) formalizes both the unconditional equivalence `weakCollatzConjecture_iff_absPeriodicRat` (`Nat.WeakCollatzConjecture ↔ ∀ n : ℕ, Odd n → (IsAbsPeriodicRat (n : ℚ) ↔ n = 1)`) and its corollary `weakCollatz_of_collatzConjecture` using `Nat.WeakCollatzConjecture` (`PaperLib.NumberTheory.Collatz.Cycles`).
- **Formalization notes**: Mathematical discrepancies in `arXiv:2504.07970v4` (admissibility of $-1/3$ and its preimages, preperiod/period index order, root vertex degree and hypotenuse segments in $P_n$, the upper bound $-1$ vs. $1$ in Hypothesis 3, an omitted $2^{\mathrm{wordSum}(A)}$ factor in Theorem 3.6, non-strict boundary cases in the proof of Theorem 3.8, nonemptiness $A \neq []$ in Theorem 4.2, and same-sign/distinctness conditions in Remark 4.5) are documented in `## Formalization Notes` alongside machine-checked counterexamples and sharp amended theorems.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Basic.lean`](Papers/arxiv_2504_07970/Basic.lean) | Odd-numerator/odd-denominator rationals `IsQOdd` / `QOdd`, accelerated rational Collatz step `collatzNext` and valuation `collatzExponent`, `IsCollatzAdmissible`, `collatzRep`, periodicity predicates, fixed points `1` and `-1`, and compatibility with `Nat.collatzSyracuseStep` and `Nat.collatzExponentCode`. |
| [`InverseRepresentation.lean`](Papers/arxiv_2504_07970/InverseRepresentation.lean) | Inverse Collatz steps `invStep`, `invWord`, closed-form numerator offsets `invOffset` (`invOffset_eq_sum`), `periodicRat`, `evPeriodicSeq`, `evPeriodicRat`, global $2$-adic injectivity `collatzRep_injective`, Lemma 2.10 (`collatzRep_evPeriodicRat`, `eq_evPeriodicRat_of_collatzRep_eq`), and Corollary 2.11 (`collatzRepEquiv`). |
| [`TriangleStructure.lean`](Papers/arxiv_2504_07970/TriangleStructure.lean) | Bounded-quotient `{1, 2}` words and sequences, related points `pointRelated` in `EuclideanSpace ℝ (Fin 2)`, finite graphs `pictureGraph` and `triangleGraph`, geometric sets `pictureSet` and `triangleSet`, self-similarity homotheties (`triangle_sim_one`, `triangle_sim_two`), Hypothesis 2 (`triangleSet_bounds`), Lemma 3.5 (`lemma_statements_one/two/three`), Theorem 3.6 (`tendsto_evPeriodicRat_append_replicate_one`), and Remark 3.7 (`tendsto_evPeriodicRat_append_replicate_two_atBot`). |
| [`DensityApproximation.lean`](Papers/arxiv_2504_07970/DensityApproximation.lean) | Constructive `{1, 2}` prefix-extension operator `approxStepWord`, `approxPrefixFrom`, `approxSeqFrom`, Theorem 3.8 (`dense_evPeriodicRat_oneTwo_le_neg_one`), the `[1, ∞)` and combined `ℝ \ (-1, 1)` density theorems (`dense_evPeriodicRat_oneTwo_ge_one`, `dense_oneTwo_compl_Ioo`), and the sharp amended Hypothesis 3 (`closure_pictureSet_inter_diag`, `closure_triangleSet_inter_diag`). |
| [`FurtherResults.lean`](Papers/arxiv_2504_07970/FurtherResults.lean) | Theorem 4.1 (`exists_oneTwoSeq_tendsto_of_le_neg_one`, `unique_oneTwoSeq_tendsto_neg_one`, `not_unique_oneTwoSeq_tendsto_of_lt_neg_one`), Theorem 4.2 & Remark 4.3 (`collinear_pointRelated_repeatWord`, `line_pointRelated_inter_diag_eq_periodicRat`, `remark_positive_limit_divergent_iterates`), Remark 4.4 (`diagOneTwoSeq_not_in_range_collatzRep`), Remark 4.5 (`periodicRat_append_eq`, `periodicRat_concat_strict_between`), and Remark 4.6 (`weakCollatzConjecture_iff_absPeriodicRat`, `weakCollatz_of_collatzConjecture`). |
| [`Examples.lean`](Papers/arxiv_2504_07970/Examples.lean) | Verification of $C(5/3) = [1,1,4,(2)]$, $C(-7/5) = [4,1,(3)]$, $C(-7) = [(2,1)]$, $C(-5) = [(1,2)]$, $P([])$, $P([1])$, $P([2])$, and the full $7$-element negative integer cycle `[-17, -25, -37, -55, -41, -61, -91]`. |

## Formalization Notes

All line numbers below refer to `main.tex` in `arXiv:2504.07970v4`. Each item is accompanied by a machine-checked counterexample on the paper's canonical carriers and a sharp amended statement.

1. **Section 2, Remark (`main.tex:83–89`) — Singularity of $3a + 1 = 0$ on $\mathbb{Q}^{\mathrm{odd}}$**
   - **Source statement**: For every $a \in \mathbb{Q}^{\mathrm{odd}}$, the reduced numerator of $3a + 1$ is a nonzero even integer, so $a_1 = v_2(\mathrm{num}(3a+1)) \ge 1$, $B_1 = (3a+1)2^{-a_1} \in \mathbb{Q}^{\mathrm{odd}}$, and by induction $C : \mathbb{Q}^{\mathrm{odd}} \to S^{\mathrm{inf}}$ is total.
   - **Note**: At $a = -1/3 \in \mathbb{Q}^{\mathrm{odd}}$, $3a + 1 = 0$, whose $2$-adic valuation is $+\infty$ and for which $B_1 = 0 \notin \mathbb{Q}^{\mathrm{odd}}$; likewise $a = -5/9 \in \mathbb{Q}^{\mathrm{odd}}$ has $B_1 = -1/3$ and reaches $0$ at step $2$.
   - **Counterexample and formalization**: `isQOdd_neg_one_div_three`, `isCollatzAdmissible_neg_one_div_three`, and `isCollatzAdmissible_neg_five_div_nine` in `Basic.lean` verify $-1/3, -5/9 \in \mathbb{Q}^{\mathrm{odd}}$ fail admissibility. `IsCollatzAdmissible` restricts to $q \in \mathbb{Q}^{\mathrm{odd}}$ whose forward iterates avoid $-1/3$; `isCollatzAdmissible_of_not_three_dvd_den` and `isCollatzAdmissible_evPeriodicRat` prove all rationals with $3 \nmid \mathrm{den}(q)$ and all eventually periodic values $C^{-1}[a, (b)]$ are admissible.

2. **Section 2 (`main.tex:103–104`) — Preperiod and period indices in eventually periodic notation**
   - **Source statement**: If $A_k = A_{n+k}$ with preperiod $k$ and period $n$, then $C(a) = [a_1, \dots, a_n, (a_{n+1}, \dots, a_{n+k})]$.
   - **Note**: The roles of $k$ and $n$ in the bracketed expansion are transposed relative to the definition immediately following ("absolutely periodic if $k = 0$ and eventually periodic if $k > 0$. The number $n$ is called the period of $a$"), as illustrated by Example `examplesevenfive` ($C(-7/5) = [4, 1, (3)]$, preperiod $2$, period $1$).
   - **Counterexample and formalization**: In `example_neg_seven_div_five` (`Examples.lean`), $q = -7/5$ satisfies `collatzNext^[2 + 1] q = collatzNext^[2] q` ($k = 2$, $n = 1$), and its sequence `[4, 1, (3)]` has $2$ preperiodic entries and $1$ periodic entry rather than $1$ preperiodic entry and $2$ periodic entries (`evPeriodicSeq` in `InverseRepresentation.lean`).

3. **Section 3 (`main.tex:158, 210`) — Hypotenuse edges and root degree in $P_n$**
   - **Source statement**: Line 158 connects $P(A)$ to $P(A, 1)$ and $P(A, 2)$, and line 210 states that $P_n$ has $2^{n-1}$ triangles and that every point related to a sequence of length $< n$ has degree $4$.
   - **Note**: Without the hypotenuse segments $P(A, 1)\text{--}P(A, 2)$ (which are drawn in Figures 1–2 and described in Hypothesis 1), the graph is a binary tree with $0$ triangles and maximum degree $3$; even with hypotenuse edges included, the root vertex $P([]) = (1, -1)$ has only the two neighbors $P([1])$ and $P([2])$ (degree $2 \neq 4$ for every $n \ge 1$).
   - **Counterexample and formalization**: `TriangleStructure.lean` defines both the literal tree `pictureGraph` / `pictureSet` and the triangulated graph `triangleGraph` / `triangleSet`. `triangleGraph_neighborSet_nil` and `triangleGraph_degree_nil_ne_four` prove the root `[]` has degree $2$ for $n \ge 1$ ($0$ for $n = 0$), while `triangleGraph_neighborSet_inner` proves every non-empty sequence $A$ with $1 \le |A| < n$ has exact degree $4$.

4. **Section 3, Hypothesis 3 (`main.tex:206`) & Abstract/Introduction (`main.tex:64, 69`) — Diagonal closure bound $x \le -1$ vs. $x \le 1$**
   - **Source statement**: Hypothesis 3 states $\overline{\bigcup_{n=1}^\infty P_n} \cap \{(x, y) : y = x\} = \{(x, y) : y = x \text{ and } x \le 1\}$ (and the abstract/introduction mention density outside $(-1, 1)$).
   - **Note**: Every point $(x, y) \in P_n$ satisfies $y \le -1$ (`triangleSet_bounds`), and because $\{(x, y) : y \le -1\}$ is closed, every point $(x, x)$ in $\overline{\bigcup_{n} P_n} \cap \{y = x\}$ satisfies $x \le -1$. In particular, no point $(x, x)$ with $-1 < x \le 1$ (nor $x > 1$, since $x \le 1$ on $P_n$) lies in the closure.
   - **Counterexample and formalization**: `zero_zero_not_in_closure_triangleSet` and `one_one_not_in_closure_triangleSet` (`DensityApproximation.lean`) prove $(0, 0) \notin \overline{\bigcup_n \text{triangleSet } n}$ and $(1, 1) \notin \overline{\bigcup_n \text{triangleSet } n}$, and `closure_pictureSet_inter_diag` / `closure_triangleSet_inter_diag` establish the exact equality with $\{(x, y) : y = x \text{ and } x \le -1\}$.

5. **Section 3, Proof of Theorem 3.6 (`main.tex:225`) — Omitted $2^{\mathrm{wordSum}(A)}$ factor**
   - **Source statement**: The displayed equation in the proof of Theorem 3.6 writes $C^{-1}[A, \underbrace{1, \dots, 1}_n, (2)] - C^{-1}[A, (1)] = \frac{1}{3^{|A|}}(1 - (-1))\left(\frac{2}{3}\right)^n$.
   - **Note**: Applying the affine inverse word $A$ scales differences by $2^{\mathrm{wordSum}(A)} / 3^{|A|}$ rather than $1 / 3^{|A|}$ whenever $A \neq []$. (The limit $0$ as $n \to \infty$ in Theorem 3.6 itself remains unaffected.)
   - **Counterexample and formalization**: `not_diff_formula_without_two_pow_wordSum` (`TriangleStructure.lean`) disproves the unscaled identity at $A = [1], n = 0$ ($4/3 \neq 2/3$), and `evPeriodicRat_append_replicate_one_sub` proves the exact identity with factor $(2^{\mathrm{wordSum}(A)} / 3^{|A|}) \cdot 2 \cdot (2/3)^n$.

6. **Section 3, Proof of Theorem 3.8 (`main.tex:318, 330, 345`) — Non-strict inequality at dyadic-triadic thresholds**
   - **Source statement**: Selecting the minimal index where $y = C^{-1}[B_1, (2)] - C^{-1}[B_1, 1, (2)] < w$ is claimed to yield the strict inequalities $(3/2)y > w$ and $C^{-1}[B_1, 2, (1)] - z < (1/3)w$.
   - **Note**: Because the previous difference equals $(3/2)y$, minimality of the strict bound $y < w$ yields $(3/2)y \ge w$ rather than $(3/2)y > w$, so equality holds whenever $w$ is an exact power of $2/3$ times the initial gap. (Since $(1/3)^n w \to 0$, Theorem 3.8 itself remains true.)
   - **Counterexample and formalization**: `strict_ineq_counterexample_neg_thirteen_div_nine` (`DensityApproximation.lean`) exhibits $z = -13/9$ with $B = []$, $w = 4/9$, and $B_1 = [1, 1]$, where $y = 8/27 < w$ is the first index below $w$ and $(3/2)y = w$ and $C^{-1}[1, 1, 2, (1)] - z = (1/3)w$ hold with equality. `approxStepWord_spec` and `approxPrefixFrom_spec` prove the contraction bound with $\le (1/3)w$.

7. **Section 4, Theorem 4.2 (`main.tex:368`) — Nonemptiness $A \neq []$ for unique line and periodic point $P((A))$**
   - **Source statement**: For any finite sequence $A$ of $1$'s and $2$'s, the points $(1, -1), P(A), P(A, A), \dots$ lie on a single line whose intersection with $y = x$ is $P((A))$.
   - **Note**: When $A = []$ has length $0$ (`main.tex:148` explicitly treats the empty sequence as a finite sequence), every $P(A^{[k]})$ equals $(1, -1)$, which does not determine a unique line, and the periodic formula $C^{-1}[(A)]$ has denominator $2^0 - 3^0 = 0$.
   - **Counterexample and formalization**: `example_pointRelated_nil` / `repeatWord_zero` show `pointRelated (repeatWord [] k) = (1, -1)` for all $k$, so infinitely many lines pass through `{P([]^[k])}`. `collinear_pointRelated_repeatWord` proves collinearity for all $A$, and `line_pointRelated_inter_diag_eq_periodicRat` (`FurtherResults.lean`) proves unique line determination and intersection at $P((A))$ for all $A \neq []$.

8. **Section 4, Remark 4.5 (`main.tex:378`) — Same-sign denominator and distinct-limit hypotheses for $C^{-1}[(A, B)]$**
   - **Source statement**: Given two finite sequences $A$ and $B$, the numbers $C^{-1}[(A, B)]$ and $C^{-1}[(B, A)]$ lie strictly between $C^{-1}[(A)]$ and $C^{-1}[(B)]$ unless $A = B$.
   - **Note**: $C^{-1}[(A, B)]$ is an affine combination of $C^{-1}[(A)]$ and $C^{-1}[(B)]$ with weights $w_A = 3^{|B|}(2^{\mathrm{wordSum}(A)} - 3^{|A|})$ and $w_B = 2^{\mathrm{wordSum}(A)}(2^{\mathrm{wordSum}(B)} - 3^{|B|})$. When $2^{\mathrm{wordSum}(A)} - 3^{|A|}$ and $2^{\mathrm{wordSum}(B)} - 3^{|B|}$ have opposite signs, the weights have opposite signs and $C^{-1}[(A, B)]$ lies outside the interval between $C^{-1}[(A)]$ and $C^{-1}[(B)]$; furthermore, distinct powers of the same word (e.g. $A = [1] \neq [1, 1] = B$) have $C^{-1}[(A)] = C^{-1}[(B)] = C^{-1}[(A, B)]$.
   - **Counterexample and formalization**: `periodicRat_concat_counterexample_opposite_sign` proves $C^{-1}[(1)] = -1$ and $C^{-1}[(2)] = 1$ while $C^{-1}[(1, 2)] = -5$ and $C^{-1}[(2, 1)] = -7$; `periodicRat_concat_counterexample_equal_limit` proves $[1] \neq [1, 1]$ with $C^{-1}[(1)] = C^{-1}[(1, 1)] = C^{-1}[(1, 1, 1)] = -1$. `periodicRat_concat_strict_between` (`FurtherResults.lean`) proves the strict betweenness theorem whenever $A, B \neq []$, $C^{-1}[(A)] \neq C^{-1}[(B)]$, and $(2^{\mathrm{wordSum}(A)} - 3^{|A|})(2^{\mathrm{wordSum}(B)} - 3^{|B|}) > 0$.

## Source & Attribution

- **Title**: *Certain Representation of the Rationals With Bounded Partial Quotients* (compiled LaTeX title: *Collatz Representations With Bounded Partial Quotients*)
- **Author**: Franciszek Kobus (Department of Mathematics, University College London)
- **Source**: `arXiv:2504.07970v4` — <https://arxiv.org/abs/2504.07970>
- **Copyright**: Copyright © 2026 Franciszek Kobus
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — <https://creativecommons.org/licenses/by/4.0/> (full legal code, including the Section 5 disclaimer of warranties and limitation of liability: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Adaptation Notice**: This directory and `Papers/arxiv-2504.07970.lean` contain an AI-generated Lean 4 formalization and accompanying documentation adapted from the `arXiv:2504.07970v4` preprint. Mathematical definitions, theorems, and proofs were translated into Lean 4 syntax, with minor boundary repairs noted in `## Formalization Notes`.
- **Non-Endorsement**: Nothing in this repository implies that Franciszek Kobus or any licensor endorses this adaptation or its use.
