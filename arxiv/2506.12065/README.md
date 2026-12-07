# Segre Characteristic Equivalence

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *Segre Characteristic Equivalence* (`arXiv:2506.12065v1`) by Jessie Pitsillides, carried out under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Appendix A Mathematica summation helper `P[n_]` (`MAIN.tex`, Appendix A, lines 381–382)**:
   - **Compiled source statement**: In Appendix A, the Mathematica snippet defines
     `p[a_] := Product[PartitionsP[a[[k]]], {k, Length[a]}];`
     `P[n_] := Total[Map[p, IntegerPartitions[n]]];`
     which computes $\sum_{\lambda \vdash n} \prod_{a \in \lambda} p(a)$, taking a simple product of $p(a)$ over all parts $a$ of $\lambda$ without accounting for unordered multisets when a part size $k$ appears with multiplicity $m_k(\lambda) > 1$. (By contrast, the generating-series helper `PP[m_]` on lines 383–385 and the explicit enumeration `SortedSegre[n_]` on line 405 compute the true partition-of-partitions count $P(n)$.)
   - **Counterexample ($n = 4$)**: For $n = 4$, the partition $\lambda = (2, 2)$ has $m_2(\lambda) = 2$ and $p(2) = 2$. Unordered pairs of partitions of $2$ give $\binom{p(2) + 2 - 1}{2} = \binom{3}{2} = 3$ Segre characteristics with eigenvalue multiplicities $(2, 2)$, whereas the product formula gives $p(2)^2 = 4$, yielding total $5 + 3 + 4 + 2 + 1 = 15 \ne 14 = P(4)$.
   - **Formalized witness and corrected identity**:
     - `Papers.arxiv_2506_12065.appendixNaiveFormula_four` and `Papers.arxiv_2506_12065.appendixNaiveFormula_four_ne_partitionOfPartition_four` (`Papers/arxiv_2506_12065/Examples.lean`) prove `appendixNaiveFormula 4 = 15` and `appendixNaiveFormula 4 ≠ partitionOfPartition 4`.
     - `Papers.arxiv_2506_12065.partitionOfPartition_eq_sum_partition` (`Papers/arxiv_2506_12065/Enumeration.lean`) proves the exact fiber-counting formula $P(n) = \sum_{\lambda \vdash n} \prod_{k=1}^n \binom{p(k) + m_k(\lambda) - 1}{m_k(\lambda)}$.

## Source & Attribution

- **Title**: *Segre Characteristic Equivalence*
- **Author(s)**: Jessie Pitsillides
- **Copyright**: Copyright © 2025 Jessie Pitsillides (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.12065 (`arXiv:2506.12065v1`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Main Results

1. **Definitions & Generating Series (`MAIN.tex`, Section 1)**:
   - `SegreCharacteristic n` represents a Segre characteristic of dimension $n$ as a finite multiset of eigenvalue-grouped Jordan block-size partitions $(m, \mu)$ with $m > 0$ and $\sum m = n$.
   - `rankPattern A lam k` ($R_A(\lambda, k) = \mathrm{rank}((A - \lambda I)^k)$), `nullityPattern A lam k` ($Q_A(\lambda, k) = n - R_A(\lambda, k)$), `nullityGrowth A lam k` ($q_A(\lambda, k) = Q_A(\lambda, k + 1) - Q_A(\lambda, k)$), `jordanBlockPartitionFromRank A lam` (the conjugate of the nullity growth partition), and `segreCharacteristic A` construct the Segre characteristic of any square matrix $A \in M_n(K)$ over an algebraically closed field $K$.
   - `SegreEquiv A B` and `segreSetoid n K` formalize Segre equivalence of $n \times n$ matrices.
   - `partitionOfPartition n` ($P(n)$, OEIS A001970) counts partitions of partitions of $n$, and `hasProd_partitionOfPartitionSeries` / `partitionOfPartitionSeries_eq_tprod` establish its formal Euler product generating series $\sum_{n=0}^\infty P(n) X^n = \prod_{k=1}^\infty (1 - X^k)^{-p(k)}$.

2. **Theorem 1 — Rank Pattern Determines Segre Characteristic (`MAIN.tex`, Section 2)**:
   - `jordanBlockPartitionFromRank_jordanNormalMatrix_parts` proves that on a Jordan normal form matrix, the conjugate of the nullity growth partition at $\lambda$ recovers the exact multiset of Jordan block sizes for $\lambda$.
   - `segreCharacteristic_eq_of_rankPattern_eq`, `segreCharacteristic_eq_of_rankPatternList_eq`, `isSimilar_iff_rankPattern_eq`, and `segreEquiv_of_exists_eigenvalue_perm` show that the rank pattern $R_A(\lambda)$ explicitly determines the Segre characteristic and similarity class of $A$, and that two matrices are Segre equivalent whenever their rank patterns agree up to a bijection of eigenvalues.

3. **Theorem 2 — Enumeration of Segre Equivalence Classes (`MAIN.tex`, Section 2)**:
   - `exists_segreCharacteristic_eq` and `segreEquivQuotientEquiv` construct a canonical bijection `Quotient (segreSetoid n K) ≃ SegreCharacteristic n` over any algebraically closed field $K$.
   - `card_segreCharacteristic`, `natCard_segreEquiv_quotient`, `card_segreEquiv_quotient`, and `natCard_segreEquiv_quotient_complex` prove that there are $P(n)$ Segre equivalence classes of $n \times n$ matrices over $K$ (and specifically over $\mathbb{C}$).
   - `partitionOfPartition_eq_sum_partition` proves the fiber-counting identity $P(n) = \sum_{\lambda \vdash n} \prod_{k=1}^n \binom{p(k) + m_k(\lambda) - 1}{m_k(\lambda)}$.

4. **Worked Examples & OEIS A001970 (`MAIN.tex`, Sections 1–2 & Figures 1–3)**:
   - `segreCharacteristic_tenExampleMatrix` and `segreCharacteristic_tenExampleMatrix_complex` verify that the $10 \times 10$ Jordan matrix $\mathrm{diag}(J_2(\alpha), J_1(\alpha), J_3(\beta), J_1(\gamma), J_2(\delta), J_1(\delta))$ has Segre characteristic $[(2, 1), 3, 1, (2, 1)]$.
   - `nullityGrowthList_of_tenRankPattern`, `jordanBlockPartitionFromRank_of_tenRankPattern`, and `exists_matrix_tenRankPattern` verify the $10 \times 10$ Ferrers-diagram rank-pattern example $R_A(\lambda) = [10, 7, 5, 3, 2, 1, 0, \dots]$ with conjugate Jordan block partition $(6, 3, 1)$.
   - `card_partition_four`, `partitionOfPartition_four`, `allFourteenSegre4`, and `mem_allFourteenSegre4` explicitly enumerate all $p(4) = 5$ partitions of $4$ and all $P(4) = 14$ Segre characteristics of dimension $4$ (`FIGURES/2segre4.png`).
   - `oeis_A001970_prefix`, `partitionOfPartition_five`, and `partitionOfPartition_six` verify $P(0), \dots, P(11) = [1, 1, 3, 6, 14, 27, 58, 111, 223, 424, 817, 1527]$ (`FIGURES/2segre5.png`, `FIGURES/2segre6.png`).

## Module Map

- `Papers/arxiv_2506_12065.lean`: Root export module importing all submodules below.
- `Papers/arxiv_2506_12065/Defs.lean`: Core definitions (`SegreCharacteristic`, `partitionOfPartition`, `partitionOfPartitionSeries`, `rankPattern`, `nullityPattern`, `nullityGrowth`, `jordanBlockPartitionFromRank`, `segreCharacteristic`, `SegreEquiv`, `segreSetoid`).
- `Papers/arxiv_2506_12065/RankPattern.lean`: Similarity invariance, Jordan block partition recovery, and Theorem 1 (`segreCharacteristic_eq_of_rankPattern_eq`, `isSimilar_iff_rankPattern_eq`, `segreEquiv_of_exists_eigenvalue_perm`).
- `Papers/arxiv_2506_12065/Enumeration.lean`: Realizability over algebraically closed fields, quotient bijection, Theorem 2 (`natCard_segreEquiv_quotient`, `natCard_segreEquiv_quotient_complex`), and the multichoose partition-fiber formula.
- `Papers/arxiv_2506_12065/Examples.lean`: Computable dynamic-programming evaluator, OEIS A001970 verification, worked $10 \times 10$ and $4 \times 4$ examples, and the Appendix A summation discrepancy witness.

## Scope & Verification

- Every theorem, definition, and worked numerical example in `MAIN.tex` (`arXiv:2506.12065v1`) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Purely graphical Mathematica rendering commands (`MatrixPlot`, `GraphicsGrid`) in Appendix A are outside the mathematical scope; one formula discrepancy in the Appendix A Mathematica helper `P[n_]` is recorded in `## Formalization Notes`.
