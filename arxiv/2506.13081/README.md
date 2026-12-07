# The Combinatorial Rank of Subsets: Metric Density in Finite Hamming Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (`v4.36.0`, `module` system, under standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`) of Jamolidin K. Abdurakhmanov, *The Combinatorial Rank of Subsets: Metric Density in Finite Hamming Spaces*, `arXiv:2506.13081v1`.

## Formalization Notes

### Statement Notes for `arXiv:2506.13081v1`

This note documents a notational discrepancy in Jamolidin K. Abdurakhmanov, *The Combinatorial Rank of Subsets: Metric Density in Finite Hamming Spaces*, `arXiv:2506.13081v1`.

### 1. Unordered vs. Ordered Pairwise Distance Sum $D_A$ (Sections 1.1, 2.2, 3, and 4)

- **Compiled source location (`arXiv:2506.13081v1`)**:
  - Section 1.1 (`main.tex:59`, Main Contributions, item 2) and Section 2.2 (`main.tex:135`, Isometry and Distance Sum):
    $$D_A = \sum_{\substack{x, y \in A \\ x \neq y}} d_H(x, y).$$
  - Section 3, Proof of Theorem 3.1 (`main.tex:172`, column contribution formula), Example 3.2 (`main.tex:203,205`, tightness examples), and Section 4, Proof of Theorem 4.3 (`main.tex:232,237`, uniform column distribution).
- **Note**: Under standard summation conventions, $\sum_{\substack{x, y \in A \\ x \neq y}} d_H(x, y)$ sums over all *ordered* pairs $(x, y) \in A \times A$ with $x \neq y$, which equals $2 \sum_{\{x, y\} \subseteq A} d_H(x, y)$ by symmetry of $d_H$. However, every subsequent formula and calculation in `arXiv:2506.13081v1` evaluates $D_A$ as the *unordered* pairwise Hamming distance sum
  $$D_A = \sum_{\{x, y\} \subseteq A} d_H(x, y) = \frac{1}{2} \sum_{\substack{x, y \in A \\ x \neq y}} d_H(x, y):$$
  1. In the proof of Theorem 3.1 (`main.tex:172`), the contribution of a column with symbol counts $y_0, \dots, y_{q-1}$ ($\sum_j y_j = m$) is written as $d_i = \sum_{0 \le k < j \le q-1} y_k y_j = \frac{1}{2}\bigl(m^2 - \sum_{j=0}^{q-1} y_j^2\bigr)$, which sums over unordered pairs $\{x, y\} \subseteq A$ (the ordered sum over $(x, y) \in A \times A$ with $x \neq y$ is $m^2 - \sum_{j=0}^{q-1} y_j^2$).
  2. In Example 3.2(1) (`main.tex:203`), for $A = \{(0,0,0,0), (0,1,1,1)\} \subseteq E_2^4$ ($m = 2$, $q = 2$, $R(A) = 3$), the paper states $D_A = 3$, whereas the ordered sum over $x \neq y$ is $3 + 3 = 6$. Similarly, in Example 3.2(2) (`main.tex:205`), for $A = \{(0,0,0), (0,2,2)\} \subseteq E_3^3$, the paper states $D_A = 2$, whereas the ordered sum over $x \neq y$ is $2 + 2 = 4$.
  3. If $D_A$ is taken to be the ordered sum $D_A^{\mathrm{ord}} = \sum_{(x, y) \in A \times A,\, x \neq y} d_H(x, y)$, then on $A = \{(0,0,0,0), (0,1,1,1)\} \subseteq E_2^4$ (which satisfies $n = 4 \ge 2$, $q = 2 \ge 2$, $m = 2 \ge 2$, and $m/q = 1 \ge 1$), one has $D_A^{\mathrm{ord}} = 6$ and
     $$\frac{2 q D_A^{\mathrm{ord}}}{(q - 1) m^2} = \frac{2 \cdot 2 \cdot 6}{(2 - 1) \cdot 4} = 6 \not\le 3 = R(A),$$
     refuting the lower bound of Theorem 3.1(1) (`main.tex:150`). Likewise, on $A = \{(0,0,0), (0,2,2)\} \subseteq E_3^3$ ($n = 3 \ge 2$, $q = 3 > 2$, $m = 2 \ge 2$, $m/q = 2/3 < 1$), one has $D_A^{\mathrm{ord}} = 4$ and
     $$\frac{2(q - 2) D_A^{\mathrm{ord}}}{(m^2 - 2)(q - 2) - (m - 2)^2} = \frac{2 \cdot 1 \cdot 4}{2 \cdot 1 - 0} = 4 \not\le 2 = R(A),$$
     refuting the lower bound of Theorem 3.1(2) (`main.tex:154`) (and similarly refuting the identity $D_A = R(A) \frac{(q-1)m^2}{2q}$ in Theorem 4.3, `main.tex:237`, by a factor of $2$).
- **Lean counterexample and repaired formalization**:
  - `Papers.arxiv_2506_13081.orderedDistanceSum_counterexample` and `Papers.arxiv_2506_13081.orderedDistanceSum_counterexample_lt` in `Papers/arxiv_2506_13081/RankBounds.lean` prove (under standard Lean axioms) that for `tightnessEx1 : Finset (Fin 4 → Fin 2)` and `tightnessEx2 : Finset (Fin 3 → Fin 3)`, `orderedDistanceSum` (shown equal to $\sum_{(x, y) \in A^{\mathrm{offDiag}}} d_H(x, y)$ in `Papers.arxiv_2506_13081.orderedDistanceSum_eq_sum_offDiag`) violates the lower bounds of Theorem 3.1(1) and Theorem 3.1(2), respectively.
  - Using the unordered pairwise distance sum `distanceSum A` ($D_A = \sum_{\{x, y\} \subseteq A} d_H(x, y)$), `Papers.arxiv_2506_13081.main_rank_bounds` (`rank_bounds_ge`, `rank_bounds_lt`), `Papers.arxiv_2506_13081.tightness_example_one`, `Papers.arxiv_2506_13081.tightness_example_two`, and `Papers.arxiv_2506_13081.isMetricallyDense_of_hasUniformColumnDist` establish all bounds, tightness equalities, and metric-density theorems with the exact constants stated in `arXiv:2506.13081v1` (alongside `rank_bounds_ordered_ge` and `rank_bounds_ordered_lt` for `orderedDistanceSum`).

## Source & Attribution

- **Title**: *The Combinatorial Rank of Subsets: Metric Density in Finite Hamming Spaces*
- **Author(s)**: Jamolidin K. Abdurakhmanov
- **Copyright**: Copyright © 2025 Jamolidin K. Abdurakhmanov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.13081 (`arXiv:2506.13081v1`); arXiv cs.DM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, theorems, remarks, examples, and open questions of `arXiv:2506.13081v1` unconditionally under standard Lean axioms (no custom axioms or external pillar assumptions):

- **Preliminaries (`Papers.arxiv_2506_13081.Preliminaries`, Section 2)**:
  - Finite Hamming spaces $E_q^n$ (`Fin n → Fin q`), $k$-dimensional faces, and exact face enumeration $\binom{n}{k} q^{n - k}$ (`card_face_dim`, `ncard_setOf_isFaceOfDim`).
  - Combinatorial rank $R(A)$ (`rank`), proved equivalent both to the minimum dimension of a coordinate face containing $A$ (`rank_eq_sInf_faceDim`) and to the number of non-constant columns in a row matrix $M_A$ (`rank_eq_nonConstantCols_rowMatrix`).
  - Comparison between linear dimension $\dim L$ and combinatorial rank $R(L)$ for linear subspaces (Remark 2.2: `linearSubspace_finrank_le_rank`, `linearSubspace_rank_le_sub_one_of_hyperplane`, and concrete separation witness `remark_subspace_rank_ne_finrank`).
  - Hamming isometry between subsets (`IsIsometric`), Example 2.3 showing isometric subsets of $E_2^4$ with ranks $3$ and $4$ (`isIsometric_exampleIsoA_exampleIsoB`, `rank_exampleIsoA`, `rank_exampleIsoB`, `rank_exampleIsoA_ne_exampleIsoB`), and the pairwise Hamming distance sum $D_A$ (`distanceSum`, `orderedDistanceSum`, `orderedDistanceSum_eq_sum_offDiag`, `IsIsometric.distanceSum_eq`).
- **Bounds for Rank (`Papers.arxiv_2506_13081.RankBounds`, Section 3)**:
  - Division-free and ordered-sum bounds on $R(A)$ in terms of $D_A$ and $|A|$ (`rank_mul_sub_one_le_distanceSum`, `two_mul_q_mul_distanceSum_le`, `two_mul_q_sub_two_mul_distanceSum_le`, `rank_bounds_ordered_ge`, `rank_bounds_ordered_lt`).
  - Theorem 3.1 (`main_rank_bounds`, `rank_bounds_ge`, `rank_bounds_lt`): for $m = |A| \ge 2$,
    - when $m / q \ge 1$ and $q \ge 2$: $\frac{2 q D_A}{(q - 1) m^2} \le R(A) \le \frac{D_A}{m - 1}$;
    - when $m / q < 1$ and $q > 2$: $\frac{2(q - 2) D_A}{(m^2 - 2)(q - 2) - (m - 2)^2} \le R(A) \le \frac{D_A}{m - 1}$.
  - Example 3.2 (`tightness_example_one`, `tightness_example_two`): exact attainment of both bounds on $E_2^4$ and $E_3^3$, together with formal disproofs (`orderedDistanceSum_counterexample`, `orderedDistanceSum_counterexample_lt`) showing why $D_A$ must sum over unordered pairs rather than ordered pairs (see `## Formalization Notes`).
- **Metrically Dense Subsets (`Papers.arxiv_2506_13081.MetricDensity`, Sections 4–5)**:
  - Metrically dense subsets (`IsMetricallyDense`, Definition 4.1) and uniform column distribution (`HasUniformColumnDist`, Definition 4.2).
  - Theorem 4.3 (`distanceSum_eq_of_hasUniformColumnDist`, `rank_eq_of_hasUniformColumnDist`, `isMetricallyDense_of_hasUniformColumnDist`): every subset with uniform column distribution and $q \mid |A|$ is metrically dense.
  - Theorem 4.4 (`linearSubspace_hasUniformColumnDist`, `linearSubspace_isMetricallyDense`, `fin_field_linearSubspace_isMetricallyDense`, `linearSubspace_equiv_isMetricallyDense`, `isPrimePow_linearSubspace_isMetricallyDense`): when $q$ is a prime power, every linear subspace $L \subseteq E_q^n$ with $|L| > 1$ has uniform column distribution and is metrically dense.
  - Remark 4.5 (`nonLinearUniformSet_hasUniformColumnDist`, `nonLinearUniformSet_isMetricallyDense`, `nonLinearUniformSet_not_linear`): explicit $6$-element subset of $E_2^4$ that has uniform column distribution and is metrically dense without being a linear subspace.
  - Question 4.6 (`UniformColumnDistributionQuestion`, `not_uniformColumnDistributionQuestion`): formal statement of Section 4's question asking whether every metrically dense subset with $q \mid |A|$ has uniform column distribution, together with an explicit $4$-element counterexample in $E_2^3$ (`counterexampleUniformQuestionSet`) resolving the question in the negative.
