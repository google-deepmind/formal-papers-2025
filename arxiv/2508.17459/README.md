# Combinatorial Extensions on Andrews and El Bachraoui's Almost-Distinct Partitions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Brian Hopkins, *Combinatorial Extensions on Andrews and El Bachraoui's Almost-Distinct Partitions* (`arXiv:2508.17459v1`).

## Source & Attribution

- **Title**: *Combinatorial Extensions on Andrews and El Bachraoui's Almost-Distinct Partitions*
- **Author**: Brian Hopkins (Department of Mathematics and Statistics, Saint Peter's University, Jersey City, NJ, USA)
- **Copyright**: Copyright © 2025 Brian Hopkins (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2508.17459 (`arXiv:2508.17459v1`, submitted 2025-08-24; staged source `AEBx.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided under `CC BY 4.0` without warranties of any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0 International Public License (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2508_17459.lean` and `Papers/arxiv_2508_17459/*.lean`) together with `README.md` are an AI-generated formalization adapted from the source preprint `arXiv:2508.17459v1`, translating its definitions, combinatorial bijections, theorems, propositions, corollaries, and worked examples into machine-checked Lean 4 definitions and proofs. No endorsement by or affiliation with the original author or copyright holder is implied.

## Mathematical Scope

This directory provides a complete, `sorry`-free formalization of Sections 1–3 of `arXiv:2508.17459v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Integer partitions of $n$ are modeled directly on Mathlib's canonical `Nat.Partition n` type, with strict partitions $Q(n)$ given by `Nat.Partition.distincts n` and extremal parts given by `Nat.Partition.smallestPart` and `Nat.Partition.largestPart`. Both families of almost-distinct partitions—$S_k(n)$ (`Papers.arxiv_2508_17459.repeatedSmallestDistincts k n`, smallest part repeated $k$ times and all larger parts distinct) and $L_k(n)$ (`Papers.arxiv_2508_17459.repeatedLargestDistincts k n`, largest part repeated $k$ times and all smaller parts distinct)—are formalized inside `namespace Papers.arxiv_2508_17459` together with all explicit combinatorial bijections (`≃`), fiber classifications, recurrences, expansions in terms of $q(n) = |Q(n)|$, distinct-partition inequalities, and worked examples across Tables 1–3.

Three minor typographical slips in `arXiv:2508.17459v1` (swapped signs on $2q(n-6)$ and $2q(n-5)$ in the $s_5(n)$ expansion and second inequality of Corollary 3, shifted arguments $-q(n-2) - q(n-1)$ in place of $-q(n+2) - q(n+1)$ in Corollary 5(d), and an omitted element in the $S_2(8)$ and Table 2 displays) are documented with compiling Lean counterexamples and sharp repaired theorems under `## Formalization Notes` below.

## Formalization Notes

All main combinatorial bijections and recurrence theorems in Brian Hopkins's *Combinatorial Extensions on Andrews and El Bachraoui's Almost-Distinct Partitions* (`AEBx.tex`, `arXiv:2508.17459v1`) hold as stated (Proposition 1, Theorem 2, and Theorem 4). The items below document minor typographical slips in `arXiv:2508.17459v1` encountered when unrolling recurrences at $k = 5$ and displaying illustrative examples, together with their Lean counterexamples and sharp repairs:

1. **Swapped signs on $2q(n - 6)$ and $2q(n - 5)$ in `\eqref{s45}` (`AEBx.tex:152–153`) and Corollary 3 (`\label{qS45}`, `AEBx.tex:162`, `arXiv:2508.17459v1`)**:
   - After deriving $s_4(n) = 2q(n-6) - 2q(n-4) + 2q(n-1) - q(n)$ for $n \ge 7$ (`AEBx.tex:151`), `AEBx.tex:152–153` writes $s_5(n) = 2q(n-10) - 2q(n-8) + 2q(n-6) - 2q(n-5) + 2q(n-4) - 2q(n-1) + q(n)$, and `AEBx.tex:162` writes $q(n) \ge 2q(n-1) - 2q(n-4) + 2q(n-5) - 2q(n-6) + 2q(n-8) - 2q(n-10)$ for $n \ge 11$. Substituting the $s_4$ formula into Theorem 2 at $k = 5$ ($s_5(n) = -s_4(n) + s_4(n-4) + q(n-4)$) yields $-2q(n-6) + 2q(n-5)$ rather than $+2q(n-6) - 2q(n-5)$.
   - At $n = 11$ (where every argument $11, 10, 7, 6, 5, 3, 1$ is positive), $S_5(11) = \{(6,1^5), (4,2,1^5)\}$ has $|S_5(11)| = 2$, whereas the printed $s_5$ formula evaluates to $-2$ and the printed lower bound evaluates to $14 > 12 = q(11)$.
   - **Lean counterexamples**: `Papers.arxiv_2508_17459.card_repeatedSmallestDistincts_five_eleven_ne_printed` and `Papers.arxiv_2508_17459.not_printed_card_distincts_ge_at_eleven` in `Papers/arxiv_2508_17459/SmallestPartBounds.lean`.
   - **Repaired statements**: For all integers $n \ge 11$, $s_5(n) = 2q(n-10) - 2q(n-8) - 2q(n-6) + 2q(n-5) + 2q(n-4) - 2q(n-1) + q(n)$ (`Papers.arxiv_2508_17459.card_repeatedSmallestDistincts_five`) and $q(n) \ge 2q(n-1) - 2q(n-4) - 2q(n-5) + 2q(n-6) + 2q(n-8) - 2q(n-10)$ (`Papers.arxiv_2508_17459.card_distincts_ge_of_eleven_le`).

2. **Shifted arguments $-q(n - 2) - q(n - 1)$ in Corollary 5(d) (`\label{qL}`, `AEBx.tex:225`, `arXiv:2508.17459v1`)**:
   - For $n \ge 1$, `AEBx.tex:225` prints $\ell_5(n) = q(n+10) - q(n+9) - q(n+8) + 2q(n+5) - q(n-2) - q(n-1) + q(n)$, whereas applying Theorem 4 at $k = 5$ ($\ell_5(n) = -\ell_4(n) + \ell_4(n+4)$) to Corollary 5(c) gives $-q(n+2) - q(n+1)$ (matching the companion inequality on `AEBx.tex:226`, which holds as stated for all $n \ge 1$). At $n = 3$ and $n = 5$ (where every argument is positive and $L_5(5) = \{(1^5)\}$ is nonempty), the printed RHS evaluates to $3 \ne 0 = \ell_5(3)$ and $6 \ne 1 = \ell_5(5)$.
   - **Lean counterexamples**: `Papers.arxiv_2508_17459.card_repeatedLargestDistincts_five_three_ne_printed` and `Papers.arxiv_2508_17459.card_repeatedLargestDistincts_five_five_ne_printed` in `Papers/arxiv_2508_17459/LargestPart.lean`.
   - **Repaired statement**: For all integers $n \ge 1$, $\ell_5(n) = q(n+10) - q(n+9) - q(n+8) + 2q(n+5) - q(n+2) - q(n+1) + q(n)$ (`Papers.arxiv_2508_17459.card_repeatedLargestDistincts_five`), paired with `Papers.arxiv_2508_17459.card_distincts_ge_add_one_two_sub_five_add_eight_nine_sub_ten`.

3. **Omitted entries in $S_2(8)$ (`AEBx.tex:45`) and Table 2 (`\label{genSnex}`, `AEBx.tex:130–138`), and index slip in the proof of Theorem 2 (`AEBx.tex:121`, `arXiv:2508.17459v1`)**:
   - `AEBx.tex:45` displays $S_2(8) = \{(6,1,1), (4,4), (4,2,2))\}$, omitting the fourth partition $(4, 2, 1, 1)$ (which appears in Table 2 at `AEBx.tex:131` and gives $s_2(8) = 2q(7) - q(8) = 4$). Table 2 (`AEBx.tex:130–138`) correspondingly omits the fourth right-hand pair $(5, 5) \leftrightarrow (4, 4)$ between $D(10)$ and $S_2(8)$. Formalized in `Papers.arxiv_2508_17459.four_two_one_one_mem_repeatedSmallestDistincts_two_eight`, `Papers.arxiv_2508_17459.card_repeatedSmallestDistincts_two_eight_ne_three`, `Papers.arxiv_2508_17459.five_five_mem_smallestGtOneUnion_three_ten`, `Papers.arxiv_2508_17459.smallestGtOneUnionEquiv_five_five`, `Papers.arxiv_2508_17459.table_two_counts_ten`, `Papers.arxiv_2508_17459.table_two_bijection_examples_ten`, `Papers.arxiv_2508_17459.repeatedSmallestDistincts_two_eight`, and `Papers.arxiv_2508_17459.card_repeatedSmallestDistincts_two_eight`.
   - Separately, the concluding summary line of Theorem 2's proof (`AEBx.tex:121`) prints $s_{k-1}(n-k-1)$ for $s_{k-1}(n-k+1)$, whereas lines 109 and 114 state $n - k + 1$ (`Papers.arxiv_2508_17459.card_repeatedSmallestDistincts_sub_eq`).

## Section-to-Module Mapping

| Source section (`AEBx.tex`, `arXiv:2508.17459v1`) | Lean 4 module | Key contents |
| :--- | :--- | :--- |
| Section 1 (Definition 1, lines 41–43) & Section 3 (Definition 2, lines 173–175) | `Papers/arxiv_2508_17459/Defs.lean` | `Papers.arxiv_2508_17459.repeatedSmallestDistincts`, `Papers.arxiv_2508_17459.repeatedLargestDistincts`, membership lemmas, boundary vanishing at $n = 0$ and $k = 0$, pairwise disjointness, `mkOfPosList`, and `distinctsMaxCount`. |
| Section 1 ($S_1(n) = Q(n)$, $S_2(8)$, line 45) & Section 3 ($L_1(n) = Q(n)$, $L_2(8)$, line 177) | `Papers/arxiv_2508_17459/Structure.lean` | Extremal-part formulas, multiset decompositions, sub-diagonal vanishing ($n < k$), diagonal singletons $S_k(k) = L_k(k) = \{(1^k)\}$, $k = 1$ specializations $S_1(n) = L_1(n) = Q(n)$, complete evaluations of $S_2(8)$ and $L_2(8)$, and $q(n)$ evaluations for $0 \le n \le 15$. |
| Section 2 (combinatorial proof of `\eqref{cor5a}`, Theorem 2 `\label{genSn}`, lines 74–122) | `Papers/arxiv_2508_17459/SmallestPart.lean` | Split $C(n) \sqcup D(n) = S_k(n) \cup S_{k-1}(n)$, explicit bijections $C(n) \simeq Q(n-k+1)$ and $D(n) \simeq S_{k-1}(n-k+1)$ (`smallestOneUnionEquiv`, `smallestGtOneUnionEquiv`), fiber classifications, $k = 2$ bijections $A(n) \simeq Q(n-1) \simeq B(n)$, and general recurrence for $s_k(n)$. |
| Section 1 (Proposition 1 `\label{s3}`, lines 49–62) & Section 2 (Table 1 `\label{5aex}`, Table 2 `\label{genSnex}`, `\eqref{s45}`, Corollary 3 `\label{qS45}`, lines 90–163) | `Papers/arxiv_2508_17459/SmallestPartBounds.lean` | Closed formulas for $s_2(n), s_3(n), s_4(n), s_5(n)$, alternating inequalities on $q(n)$, all 12 bijection pairs of Table 1 (`n = 9, k = 2`), all 10 bijection pairs of Table 2 (`n = 10, k = 3`), and $S_2(8)$ / $n = 11$ counterexamples and repairs. |
| Section 3 (Theorem 4 `\label{genLs}`, Table 3 `\label{tabLs}`, Corollary 5 `\label{qL}`, descending-argument equivalence, lines 181–233) | `Papers/arxiv_2508_17459/LargestPart.lean` | Explicit bijection $L_k(n) \cup L_{k-1}(n) \simeq L_{k-1}(n+k-1)$ (`repeatedLargestUnionEquiv`), fiber classifications, recurrence for $\ell_k(n)$, closed formulas for $\ell_2(n), \ell_3(n), \ell_4(n), \ell_5(n)$, alternating bounds on $q(n)$, descending-argument equivalence for $n \ge 7$, all 5 Table 3 bijection pairs, $n = 3, 5$ counterexamples, and joint intended-domain witnesses. |
| Paper umbrella | `Papers/arxiv_2508_17459.lean` | Public re-export of `Defs`, `Structure`, `SmallestPart`, `SmallestPartBounds`, and `LargestPart`. |
