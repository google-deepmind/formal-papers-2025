# Formalization of *On the Number of Disconnected Character Degree Graphs Satisfying Pálfy's Inequality* (`arXiv:2504.01158`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following sign discrepancies appear in the compiled LaTeX source of Mark L. Lewis and Andrew Summers, *On the Number of Disconnected Character Degree Graphs Satisfying Pálfy's Inequality* (`arXiv:2504.01158`, `MainPaper.tex`). For each item, a compiling counterexample to the literal text and the repaired formalization are provided in `Papers/arxiv_2504_01158/`.

1. **Section 2, Lemma 2 display (`MainPaper.tex:79`, `arXiv:2504.01158`) — `+ 1` instead of `- 1` in $c(n)$**:
   The statement of Lemma 2 displays
   $$c(n) = \max\{\alpha \in \mathbb{Z}^+ : n \ge 2^\alpha + \alpha + 1\}$$
   with $+ 1$ in place of $- 1$. This contradicts the proof immediately below at `MainPaper.tex:82` (which derives $n = \alpha + \beta \ge \alpha + (2^\alpha - 1) = 2^\alpha + \alpha - 1$), the difference identity at `MainPaper.tex:98`, and all numerical values in Tables 1 and 2 (`MainPaper.tex:117–163`).
   - At $n = 2$, the literal set $\{\alpha \in \mathbb{Z}^+ : 2 \ge 2^\alpha + \alpha + 1\}$ is empty (so its maximum does not exist and its natural-number supremum `palfyComponentCountLiteral 2` is $0$), whereas `(1, 1)` is a valid pair realized by $K_1 \sqcup K_1$ (and by $\Delta(S_4)$), so there is $1 \ne 0$ valid pair.
   - At $n = 5$, the literal set $\{\alpha \in \mathbb{Z}^+ : 5 \ge 2^\alpha + \alpha + 1\} = \{1\}$ is nonempty with maximum $1$, whereas both $(1, 4)$ and $(2, 3)$ satisfy Pálfy's inequality, giving $2 \ne 1$ valid pairs.
   - **Counterexamples**: `Papers.arxiv_2504_01158.erratum_lemma2_counterexample_n_two` and `Papers.arxiv_2504_01158.erratum_lemma2_counterexample_n_five` in [CalculationsAndErrata.lean](Papers/arxiv_2504_01158/CalculationsAndErrata.lean).
   - **Formalization**: `Papers.arxiv_2504_01158.palfyComponentCount`, `Papers.arxiv_2504_01158.card_palfyComponentSizePairs`, and `Papers.arxiv_2504_01158.ncard_realizedPalfyComponentSizePairs` in [ComponentCounting.lean](Papers/arxiv_2504_01158/ComponentCounting.lean) use $n \ge 2^\alpha + \alpha - 1$.

2. **Section 2, Proof of Main Result (`MainPaper.tex:93`, `arXiv:2504.01158`) — `+ 1` instead of `- 1` for minimal $n$ with $c(n) = \alpha$**:
   The first paragraph of the proof states that the minimal $n \ge 2$ satisfying $c(n) = \alpha$ occurs at $n = 2^\alpha + \alpha + 1$, whereas the second paragraph (`MainPaper.tex:98`) immediately substitutes $n_2 = 2^{\alpha + 1} + (\alpha + 1) - 1$ and $n_1 = 2^\alpha + \alpha - 1$. At $\alpha = 1$, $2^1 + 1 + 1 = 4$, whereas $c(2) = 1$ with $2 < 4$ (matching Table 2's interval $2\text{–}4$ for $\alpha = 1$).
   - **Counterexample**: `Papers.arxiv_2504_01158.erratum_mainResult_proof_minimal_n_counterexample` in [CalculationsAndErrata.lean](Papers/arxiv_2504_01158/CalculationsAndErrata.lean).
   - **Formalization**: `Papers.arxiv_2504_01158.isLeast_palfyComponentCount_eq` in [ComponentCounting.lean](Papers/arxiv_2504_01158/ComponentCounting.lean) proves that $2^\alpha + \alpha - 1$ is the least $n \ge 2$ with $c(n) = \alpha$.

## Source & Attribution

- **Title**: *On the Number of Disconnected Character Degree Graphs Satisfying Pálfy's Inequality*
- **Author(s)**: Mark L. Lewis, Andrew Summers
- **Copyright**: Copyright © 2025 Mark L. Lewis, Andrew Summers (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.01158 (`arXiv:2504.01158v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of the mathematical definitions, lemmas, main theorem, and numerical calculations in Mark L. Lewis and Andrew Summers, *On the Number of Disconnected Character Degree Graphs Satisfying Pálfy's Inequality* (`arXiv:2504.01158`, `MainPaper.tex`). All declarations live inside `namespace Papers.arxiv_2504_01158` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [Papers/arxiv_2504_01158.lean](Papers/arxiv_2504_01158/): Root umbrella exporting all formalization modules.
- [CharacterDegreeGraph.lean](Papers/arxiv_2504_01158/CharacterDegreeGraph.lean): Character degree sets $\mathrm{cd}(G)$, prime sets $\rho(G)$, character degree graphs $\Delta(G)$, Pálfy's condition and the two-complete-components theorem, Pálfy's inequality (`SatisfiesPalfyInequality`), and the non-abelian finite solvable witness $S_4$ (`symmetricGroupFour_characterDegreeGraph_witness`).
- [ComponentCounting.lean](Papers/arxiv_2504_01158/ComponentCounting.lean): Ordered component-size pairs (`twoComponentSizePairs`), disjoint clique realizations (`twoCliqueGraph`), graph-realized component-size pairs (`realizedTwoComponentSizePairs`, `realizedPalfyComponentSizePairs`), Lemma 1, the repaired counting function $c(n)$ (`palfyComponentCount`), Lemma 2, and the Main Result ($2^\alpha + 1$ graph orders).
- [CalculationsAndErrata.lean](Papers/arxiv_2504_01158/CalculationsAndErrata.lean): Exact evaluations for Tables 1 and 2, the Section 3 remarks for $n = 10^{30}$, orders $36$–$68$, and threshold $n \ge 2058$, and compiling counterexamples to the `+ 1` sign discrepancies in `MainPaper.tex`.
- `## Formalization Notes`: Verified mathematical sign discrepancies in `MainPaper.tex` with formal counterexamples and repairs.

## Source Correspondence

| Source Location (`arXiv:2504.01158`) | Mathematical Content | Formalized Declarations |
|---|---|---|
| Section 1 (`MainPaper.tex:46`) | Character degree set $\mathrm{cd}(G)$, prime set $\rho(G)$, character degree graph $\Delta(G)$ | `characterDegreeSet`, `characterDegreePrimes`, `characterDegreeGraph`, `characterDegreeGraph_adj_iff_dvd_and_dvd` |
| Section 1 (`MainPaper.tex:48`) | Pálfy's condition ($\overline{\Gamma}$ triangle-free) and disconnected graphs having two complete components | `SatisfiesPalfyCondition`, `satisfiesPalfyCondition_iff_three_vertices`, `card_connectedComponent_eq_two_of_palfy`, `isClique_connectedComponent_supp_of_palfy`, `connectedComponent_toSimpleGraph_eq_top_of_palfy`, `satisfiesPalfyCondition_of_card_connectedComponent_le_two` |
| Section 1 (`MainPaper.tex:50`) | Pálfy's inequality $1 \le a \le b$, $b \ge 2^a - 1$, realized on $S_4$ | `SatisfiesPalfyInequality`, `satisfiesPalfyInequality_iff`, `symmetricGroupFour_characterDegreeGraph_witness` |
| Section 1 (`MainPaper.tex:52–54`) | Main Result (Introduction): $2^\alpha + 1$ graph orders with $\alpha$ valid component-size pairs | `ncard_setOf_card_palfyComponentSizePairs_eq`, `ncard_setOf_ncard_realizedPalfyComponentSizePairs_eq`, `ncard_setOf_ncard_realizedPalfyComponentSizePairs_eq_unrestricted` |
| Section 2 (`MainPaper.tex:66–74`) | Lemma 1: $\lfloor n / 2 \rfloor$ distinct component-size pairs for two-component graphs of order $n \ge 2$ | `twoComponentSizePairs`, `card_twoComponentSizePairs`, `card_twoComponentSizePairs_eq_floor`, `ncard_realizedTwoComponentSizePairs`, `lemma_one_realizedTwoComponentSizePairs` |
| Section 2 (`MainPaper.tex:78–86`) | Lemma 2 (repaired from $+1$ to $-1$): $c(n) = \max\{\alpha \in \mathbb{Z}^+ : n \ge 2^\alpha + \alpha - 1\}$ | `palfyComponentSizePairs`, `palfyComponentCount`, `palfyComponentSizePairs_eq_image_Icc`, `palfyComponentSizePairs_image_swap_eq`, `card_palfyComponentSizePairs`, `ncard_realizedPalfyComponentSizePairs` |
| Section 2 (`MainPaper.tex:88–106`) | Main Result (Section 2): $2^\alpha + 1$ integers $n \ge 2$ with $c(n) = \alpha$ | `isLeast_palfyComponentCount_eq`, `setOf_palfyComponentCount_eq_Ico`, `ncard_setOf_palfyComponentCount_eq` |
| Section 3 (`MainPaper.tex:113–142`) | Table 1 values ($n = 10$ to $10^{30}$) and $5 \times 10^{29}$ vs. $99 < 100$ at $n = 10^{30}$ | `table1_palfyComponentCount_values`, `calculations_order_ten_pow_30` |
| Section 3 (`MainPaper.tex:148–167`) | Table 2 order intervals ($\alpha = 1$ to $10$), orders $36$–$68$ ($5$ pairs), $> 10$ iff $n \ge 2058$ | `table2_order_intervals`, `calculations_orders_36_to_68`, `calculations_more_than_ten_iff` |

## Scope Notes

- All combinatorial theorems, definitions, and numerical computations in `arXiv:2504.01158` are proved under standard Lean axioms.
- The counting lemmas `card_twoComponentSizePairs`, `card_twoComponentSizePairs_eq_floor`, `card_palfyComponentSizePairs`, and `ncard_realizedPalfyComponentSizePairs` generalize the paper's `n \ge 2` assumption to all `n : ℕ` (where both sides equal `0` for `n < 2`), while `lemma_one_realizedTwoComponentSizePairs` and the Section 2 Main Result retain `2 \le n` directly (`ncard_setOf_ncard_realizedPalfyComponentSizePairs_eq_unrestricted` shows `2 \le n` is automatic when the pair count is `α \ge 1`).
- Pálfy's group-theoretic theorems cited in Section 1 for finite solvable groups (`MR1684505`, `MR1877790` Theorem 3) serve as background motivation in the source paper (`MainPaper.tex:56`) and are not invoked in the proofs of Lemma 1, Lemma 2, the Main Result, or Section 3; Section 1 includes the direct verification of both properties for the concrete solvable group $S_4$ (`symmetricGroupFour_characterDegreeGraph_witness`).
- Lemma 2 and the minimal-order step of the Main Result proof formalize the intended threshold `2^\alpha + \alpha - 1` rather than the literal `+ 1` sign typo printed at `MainPaper.tex:79` and `MainPaper.tex:93`; see `## Formalization Notes` for formal counterexamples.
