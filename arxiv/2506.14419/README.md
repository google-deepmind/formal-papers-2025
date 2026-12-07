# Proof of a Conjecture on Eigenvalues of the Transposition Graph (`arXiv:2506.14419v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Cheng Yeaw Ku** and **Leyou Xu**, *Proof of a conjecture on eigenvalues of
transposition graph*, `arXiv:2506.14419v1` (`math.CO`, 2025), proved under standard Lean axioms on
the canonical transposition Cayley graph
`SimpleGraph.transpositionGraph n : SimpleGraph (Equiv.Perm (Fin n))`.

## Overview & Result Correspondence

Let $S_n = \mathrm{Perm}(\mathrm{Fin}\; n)$ be the symmetric group on $n$ elements and $T_n$ the set
of transpositions. The transposition graph $\mathrm{Cay}(S_n, T_n)$ has vertex set $S_n$, with two
permutations $f, g \in S_n$ adjacent if and only if $f g^{-1} \in T_n$. Ku and Xu resolve Kravchuk's
conjecture by proving that for all $n \ge 76$, every integer in the quadratic interval
$\bigl[-\binom{\lfloor (2n + 1) / 3 \rfloor}{2}, \binom{\lfloor (2n + 1) / 3 \rfloor}{2}\bigr]$ is
an adjacency eigenvalue of $\mathrm{Cay}(S_n, T_n)$.

| Source item (`transposition_eigenvalue_V3.tex`) | Lean declaration (`Papers.arxiv_2506_14419`) | Module |
| :--- | :--- | :--- |
| Section 1: $\mathrm{Cay}(S_n, T_n)$, $\binom{n}{2}$-regularity, bipartiteness, integrality & $[-\binom{n}{2}, \binom{n}{2}]$ bounds | `transpositionGraph`, `transpositionGraph_adj_iff`, `transpositionGraph_isRegular`, `transpositionGraph_bipartite`, `isEigenvalue_neg_iff`, `isEigenvalue_choose_two`, `abs_le_choose_two_of_isEigenvalue`, `exists_int_eq_of_mem_spectrumMultiset` | `Defs.lean` |
| Theorem 1.1 (`EK`, Kravchuk linear segment) | `theorem_EK` | `MainTheorem.lean` |
| Theorem 1.2 (`Kra`, Kravchuk quadratic segment) | `theorem_Kra` | `MainTheorem.lean` |
| Conjecture 1.1 (Kravchuk's conjecture) | `conjecture_kravchuk` | `MainTheorem.lean` |
| Theorem 1.3 (`c`, main theorem, $n \ge 76$) | `theorem_c`, `mem_spectrumMultiset_transpositionGraph_conjecture` | `MainTheorem.lean` |
| Theorem 1.4 (`x`, quadratic segment around $0$, $n \ge 27$) | `exists_partition_x`, `theorem_x` | `MainTheorem.lean` |
| Theorem 2.1 (`eigen`, normal Cayley character formula) | `isEigenvalue_normalCayley_iff` | `Defs.lean` |
| Equation (5.6) & Theorem 2.2 (`eigencal`, tableau content sum) | `two_mul_totalContent_eq_sum_rowLen`, `isEigenvalue_iff_exists_partition` | `Defs.lean` |
| Figure 1 (`fig:eigenvalue`, $\lambda = (4, 3, 1) \vdash 8$) | `figure1_tableau_example` | `Defs.lean` |
| Theorem 3.1 (`x1`, odd case) | `exists_partition_x1`, `theorem_x1` | `OddCase.lean` |
| Theorem 3.2 (`x2`, even case) | `exists_partition_x2`, `theorem_x2` | `EvenCase.lean` |
| Lemma 3.1 (`odd`), Lemma 3.2 (`odd1`), Lemma 3.3 (`odd2`), Corollary 3.1 (`corodd`) | `lemma_odd`, `lemma_odd1`, `lemma_odd2`, `corollary_corodd` | `OddCase.lean` |
| Lemma 3.4 (`odd3`), Lemma 3.5 (`odd4`), Tables 1–2 | `lemma_odd3`, `lemma_odd4` | `OddCase.lean` |
| Lemma 3.6 (`even`), Lemma 3.7 (`even1`), Lemma 3.8 (`even2`), Lemma 3.9 (`even3`), Lemma 3.10 (`even4`), Corollary 3.2 (`coreven`) | `lemma_even`, `lemma_even1`, `lemma_even2`, `lemma_even3`, `lemma_even4`, `corollary_coreven` | `EvenCase.lean` |
| Lemma 3.11 (`even5`), Lemma 3.12 (`even6`), Tables 3–4 | `lemma_even5`, `lemma_even6` | `EvenCase.lean` |
| Section 3.3 small eigenvalues $0, 1, 2, 3$ & sharpness ($n \in \{8, 9, 10, 11\}$) | `eigenvalue_zero`, `eigenvalue_one`, `small_eigenvalue_two_odd`, `small_eigenvalue_two_even`, `small_eigenvalue_three_odd`, `small_eigenvalue_three_even`, `small_eigenvalue_sharpness` | `SmallEigenvalues.lean` |
| Theorem 3.3 (`xx`, $n \ge 15$) | `exists_partition_xx`, `theorem_xx` | `MainTheorem.lean` |
| Lemma 4.1 (`l`) & Section 4 middle segment | `lemma_l`, `lemma_l_prepend`, `section4_middle_segment` | `MainTheorem.lean` |

## Formalization Notes

### Boundary Refinement in Lemma 3.2 (`odd1`)

In Lemma 3.2 (`odd1`, `transposition_eigenvalue_V3.tex:237-242` in `arXiv:2506.14419v1`),
the printed upper bound $a \le \lfloor (n - 1) / 3 \rfloor$ includes the boundary line $n = 3a + 1$,
where the first entry $\frac{1}{2}(n - a - 1) = a$ is strictly smaller than the second entry $a + 1$.
At $(n, a) = (10, 3)$, $2 = \binom{3}{2} - 1$ is not an eigenvalue of $\mathrm{Cay}(S_{10}, T_{10})$,
as verified in `Papers.arxiv_2506_14419.odd1_ten_counterexample` (matching Section 3.3's remark at
`transposition_eigenvalue_V3.tex:740`); at $(n, a) = (13, 4)$, sorting the printed tuple $(4, 5, 3,
1)$ yields $(5, 4, 3, 1)$ with total content $6 \ne 5$, whereas $(6, 3, 2, 1 \times 2) \vdash 13$
realizes $5$, as verified in `Papers.arxiv_2506_14419.odd1_boundary_counterexample`. On the rest
of the boundary line $n = 3a + 1$ ($a \ge 4$), alternative valid partitions realize
$\binom{a}{2} - 1$—namely $(6, 3, 2, 1 \times 2)$ at $a = 4$, $(7, 3 \times 2, 2, 1)$ at $a = 5$,
and $(a, a - 1, 5, 3, 1 \times (a - 6))$ for $a \ge 6$—so
`Papers.arxiv_2506_14419.lemma_odd1` and `Papers.arxiv_2506_14419.exists_partition_odd1`
preserve the printed upper bound $a \le \lfloor (n - 1) / 3 \rfloor$ while excluding only the
sole false case $(n, a) = (10, 3)$.

### Proof-Level Partition Adjustments in Section 3.2 and Section 4

All theorem, lemma, and corollary statements in Section 3.2 and Section 4 hold as stated; four
printed proof-level partition tuples at isolated cases are replaced by valid partitions of $n$:

1. In the proof of Corollary 3.2 (`coreven`, `transposition_eigenvalue_V3.tex:534`), for
   $a = 4$ the printed tuple $\bigl(\frac{1}{2}(n - a - 8), 6, 2 \times 3, \frac{1}{2}(n - a -
   18)\bigr)$ sums to $n - 5$ rather than $n$ (witnessed at $(n, a) = (28, 4)$ by
   `Papers.arxiv_2506_14419.coreven_a4_printed_sum_counterexample`) and is replaced by
   $\bigl(\frac{1}{2}(n - 8), 6, 3, 2 \times 2, 1 \times \frac{1}{2}(n - 18)\bigr)$, together with
   explicit partitions at $(n, a) \in \{(28, 6), (31, 7)\}$ where $a > \lfloor (n - 12) / 3 \rfloor$.
2. In Table 3 of Lemma 3.11 (`even5`, `transposition_eigenvalue_V3.tex:559`), the printed
   even-$b$ tuple for $c = b / 2$ sums to $n + 5$ instead of $n$ (witnessed at
   $(n, a, b, c) = (51, 11, 10, 5)$ by
   `Papers.arxiv_2506_14419.even5_table3_even_b_counterexample`) and is replaced by
   $(a, a - 1, b / 2 + 4, b / 2 + 2, 5, 3 \times (b / 2 - 3), 2, 1 \times (a - b / 2 - 5))$.
3. In Table 3 Row 3 of Lemma 3.11 (`even5`, `transposition_eigenvalue_V3.tex:560`), at the
   boundary $a = b + 1, c = b - 1$ ($n = 5a - 4$) the multiplicity $a - c - 3 = -1$ is negative
   (witnessed at $(n, a, b, c) = (46, 10, 9, 8)$ by
   `Papers.arxiv_2506_14419.even5_row3_boundary_counterexample`) and is replaced by
   $(a, (a - 1) \times 2, 7, 3 \times 2, 2 \times (a - 8), 1)$.
4. In Table 4 Row 2 of Lemma 3.12 (`even6`, `transposition_eigenvalue_V3.tex:641`), at the
   boundary $3a = n - 2$ ($b = 2$) and $c = a - 2$ the third part $a + b - c = 4 < 5$ and
   $a + b - c - 5 = -1$ (witnessed at $(n, a, b, c) = (47, 15, 2, 13)$ by
   `Papers.arxiv_2506_14419.even6_row2_boundary_counterexample`) and is replaced by
   $(a + 1, a - 4, 6, 3 \times 2, 2, 1 \times (a - 9))$.

In the final sentence of Section 4 (`transposition_eigenvalue_V3.tex:776`),
$\binom{\lceil n / 3 \rceil}{2}$ is a minor typographical slip for $\binom{\lfloor n / 3 \rfloor}{2}$,
matching the target interval stated at `transposition_eigenvalue_V3.tex:763` and the inequality
proved at `transposition_eigenvalue_V3.tex:774`.

## Module Map

- `Papers/arxiv_2506_14419/Defs.lean`: Transposition graph `transpositionGraph n`, spectral
  membership `isEigenvalue n k`, normal Cayley character formula (`eigen`), Young-tableau
  box-content characterization (`eigencal`), integrality and $[-\binom{n}{2}, \binom{n}{2}]$
  bounds, Figure 1 example, and multiplicity-block partition formulas.
- `Papers/arxiv_2506_14419/OddCase.lean`: Section 3.1 odd-case partition constructions
  (Lemmas 3.1–3.5: `odd`, `odd1`, `odd2`, `odd3`, `odd4`; Corollary 3.1: `corodd`; Theorem 3.1:
  `x1`) and Lemma 3.2 (`odd1`) boundary counterexamples.
- `Papers/arxiv_2506_14419/EvenCase.lean`: Section 3.2 even-case partition constructions
  (Lemmas 3.6–3.12: `even`, `even1`, `even2`, `even3`, `even4`, `even5`, `even6`; Corollary 3.2:
  `coreven`; Theorem 3.2: `x2`) and proof-level boundary witnesses.
- `Papers/arxiv_2506_14419/SmallEigenvalues.lean`: Section 3.3 bounded-partition realizations of
  eigenvalues $0, 1, 2, 3$ and small-$n$ threshold sharpness for $n \in \{8, 9, 10, 11\}$.
- `Papers/arxiv_2506_14419/MainTheorem.lean`: Theorems 1.1 (`EK`), 1.2 (`Kra`),
  1.4 (`x`), 3.3 (`xx`), Lemma 4.1 (`l`), Section 4 gap-bridging segment,
  Theorem 1.3 (`c`), and Conjecture 1.1 (`conjecture_kravchuk`).

## Source & Attribution

- **Title:** *Proof of a conjecture on eigenvalues of transposition graph*
- **Authors / Creators:** Cheng Yeaw Ku and Leyou Xu
- **Copyright:** Copyright © 2025 Cheng Yeaw Ku, Leyou Xu
- **Source:** `arXiv:2506.14419v1` (`https://arxiv.org/abs/2506.14419`)
- **Source License:** Creative Commons Attribution 4.0 International (`CC BY 4.0` / `CC-BY-4.0`,
  canonical URL: `https://creativecommons.org/licenses/by/4.0/`, legal code:
  `https://creativecommons.org/licenses/by/4.0/legalcode`), provided without warranties as set forth
  in Section 5 of CC BY 4.0.
- **Adaptation & Non-Endorsement Notice:** This directory contains an AI-generated Lean 4
  formalization and accompanying documentation adapted from the `arXiv:2506.14419v1` preprint by
  Cheng Yeaw Ku and Leyou Xu (mathematical statements, partition constructions, and proofs
  translated and machine-checked in Lean 4). No endorsement by the original authors is implied.
