# A Note on Polynomials for Character Degrees (`arXiv:2509.13190v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Yuval Roichman, *A note on polynomials for character degrees* (`arXiv:2509.13190v1`, `math.CO`).

## Formalization Notes

The notes below record one intermediate proof-step discrepancy identified while formalizing Yuval Roichman, *A note on polynomials for character degrees* (`arXiv:2509.13190v1`, `Note_on_Rasala_polynomials_250915.tex`). All theorem statements in the source manuscript hold without modification; the counterexample and repaired intermediate equality below are formalized in [`Papers/arxiv-2509.13190/PaddedCycleCharacter.lean`](Papers/arxiv_2509_13190/PaddedCycleCharacter.lean).

### 1. Upper Summation Bound for $b_1$ in the Proof of the Padded-Cycle Polynomiality Proposition (`Note_on_Rasala_polynomials_250915.tex:437-444`)

- **Source step (`arXiv:2509.13190v1`, Section 3, proof of unlabelled Proposition, lines 421–445)**:
  For $\lambda = (\lambda_1, \dots, \lambda_t) \vdash k$, $\nu = (1^{a_1}, 2^{a_2}, \dots, m^{a_m}) \vdash m$, and $(\nu, 1^{n + k - m}) = (1^{n + k - m + a_1}, 2^{a_2}, \dots, m^{a_m}) \vdash n + k$, the second displayed equality in the proof writes
  $$\chi^{(n, \lambda)}_{(\nu, 1^{n + k - m})} = \sum_{j=0}^t (-1)^j \sum_{0 \le b_1 \le \min\{k - j,\, n + k - m\}} \binom{n + k - m + a_1}{b_1} \sum_{\substack{(2^{b_2}, \dots, m^{b_m}) \vdash k - j - b_1 \\ \forall i > 1,\; 0 \le b_i \le a_i}} \prod_{i=2}^m \binom{a_i}{b_i}\, \chi^{\lambda / (1^j)}(1^{b_1}, \dots, m^{b_m}).$$
- **Note**: In Lemma 3.1 applied to $\alpha = (1^{n + k - m + a_1}, 2^{a_2}, \dots, m^{a_m})$, the multiplicity of $1$ in $\alpha$ is $n + k - m + a_1$, so sub-partitions $(1^{b_1}, 2^{b_2}, \dots, m^{b_m}) \vdash k - j$ satisfy $0 \le b_1 \le \min\{k - j,\, n + k - m + a_1\}$ rather than $0 \le b_1 \le \min\{k - j,\, n + k - m\}$. When $a_1 > 0$ and $n + k - m < k$, summands with $n + k - m < b_1 \le \min\{k - j,\, n + k - m + a_1\}$ have nonzero binomial factor $\binom{n + k - m + a_1}{b_1}$ and cannot be omitted.
- **Formalized counterexample and resolution**:
  - *Counterexample when $a_1 > 0$*: `Papers.arxiv_2509_13190.paddedCycle_unadjusted_bound_counterexample` evaluates both sides at $\lambda = (2, 1) \vdash 3$, $\nu = (1^5) \vdash 5$ ($a_1 = 5$), and $n = 3$ (satisfying $n = 3 \ge \lambda_1 = 2$ and $n + k - m = 1 > 0$), where $(\nu, 1^{n + k - m}) = (1^6)$ and $(n, \lambda) = (3, 2, 1) \vdash 6$. Here $\chi^{(3, 2, 1)}_{(1^6)} = f^{(3, 2, 1)} = 16$, whereas the unadjusted sum (`unadjustedPaddedCycleSum`) with $0 \le b_1 \le \min\{3 - j, 1\}$ omits the $(j = 0, b_1 = 3)$ and $(j = 1, b_1 = 2)$ terms ($40 - 30 = 10$) and evaluates to $6 \neq 16$.
  - *Agreement when $1 \notin \nu$*: `Papers.arxiv_2509_13190.spechtCharValue_eq_unadjustedPaddedCycleSum_of_notMem_one` confirms that whenever $a_1 = 0$ ($1 \notin \nu.\mathrm{parts}$), the unadjusted bound agrees with the character value.
  - *Amended identity and polynomiality*: `Papers.arxiv_2509_13190.spechtCharValue_prependPart_paddedCyclePartition_eq_repaired_sum` and `spechtCharValue_prependPart_paddedCyclePartition_eq_range_sum` establish the equality with upper bound $\min\{k - j,\, n + k - m + a_1\}$ (and equivalently the $n$-independent bound $k - j$, since $\binom{n + k - m + a_1}{b_1} = 0$ for $b_1 > n + k - m + a_1$), from which `eval_paddedCycleCharPoly` and `exists_poly_spechtCharValue_paddedCyclePartition` prove the Proposition statement unconditionally for all $\lambda \vdash k$, $\nu \vdash m$, and $n \ge \lambda_1$ with $m \le n + k$.

## Source & Attribution

- **Title**: *A note on polynomials for character degrees*
- **Author(s)**: Yuval Roichman
- **Copyright**: Copyright © 2025 Yuval Roichman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.13190 (`arXiv:2509.13190v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, lemmas, propositions, theorems, and proofs in the compiled manuscript `Note_on_Rasala_polynomials_250915.tex` (`arXiv:2509.13190v1`, lines 1–510) strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorem axioms or unproved conjecture hypotheses:

- **Symmetric function identity (Section 2, Theorem 2.1, Eq. (2.1))**: For every partition $\lambda = (\lambda_1, \dots, \lambda_t) \vdash k$ and $n \ge \lambda_1$, proves $s_{(n, \lambda)} = \sum_{j=0}^t (-1)^j s_{(n + j)} s_{\lambda / (1^j)}$ both in finite alphabets (`schurPoly_prependPart_eq_sum`) and in the graded ring of symmetric functions (`of_stableSchur_prependPart_eq_sum`) by Laplace expansion along the top row of the Jacobi–Trudi matrix of $(n, \lambda)$ and identification of the $(1, j)$-minors with the skew Jacobi–Trudi matrices of $\lambda / (1^j)$ (`det_jacobiTrudi_submatrix_prependPart_eq_skewSchurPoly`).
- **Induced character identity and Cohen–Zemel degree expansion (Section 1, Theorem 1.1; Section 2, Eq. (2.2))**: Applies the inverse stable Frobenius characteristic map to deduce the alternating outer-induction expansion of $\chi^{(n, \lambda)}$ on $S_{n + k}$ (`spechtChar_prependPart_eq_sum`, `spechtChar_prependPart_eq_sum_swap`), evaluates outer induction products at the identity (`outerIndProd_apply_one`, `outerIndProd_skewSpechtClassFunction_apply_one`), and derives the Cohen–Zemel formula $f^{(n, \lambda)} = \sum_{j=0}^t (-1)^j \binom{n + k}{k - j} f^{\lambda / (1^j)}$ both for character degrees (`cohen_zemel_spechtChar_one`), for standard Young tableau counts (`cohen_zemel_standardCount`), and as an explicit polynomial in $\mathbb{Q}[X]$ (`cohenZemelDegreePoly`, `eval_cohenZemelDegreePoly`).
- **Cycle-type evaluation of outer induction products (Section 3, Lemma 3.1)**: Formalizes Serre's centralizer-ratio formula for induced class functions (`indClassFunction_eq_sum_conjClasses_centralizer_ratio`), proves the centralizer binomial product identity $z_\alpha = \bigl(\prod_{i=1}^n \binom{a_i}{b_i}\bigr) z_\beta z_{\alpha - \beta}$ (`zPart_eq_prod_choose_mul_zPart_mul_zPart`), and establishes Lemma 3.1 over arbitrary commutative rings (`evalCyclePartition_outerIndProd`, `outerIndProd_evalCyclePartition_sub`).
- **Uniform cycle-type character expansion and polynomiality (Section 3, Proposition 3.2, Eq. (3.1))**: Proves the alternating binomial formula for $\chi^{(n, \lambda)}_{r^{(n + k)/r}}$ when $r > 0$ divides $n + k$ (`spechtCharValue_prependPart_uniformCyclePartition`) and constructs the explicit rational polynomial `uniformCycleCharPoly` evaluating to $\chi^{(n, \lambda)}_{r^{(n + k)/r}}$ at $X = n$ (`eval_uniformCycleCharPoly`, `exists_poly_spechtCharValue_uniformCyclePartition`).
- **Ones-padded cycle-type character polynomiality (Section 3, Proposition at lines 403–410)**: Proves the repaired alternating binomial expansion (`spechtCharValue_prependPart_paddedCyclePartition_eq_repaired_sum`; see `## Formalization Notes`) and constructs the explicit rational polynomial `paddedCycleCharPoly` evaluating to $\chi^{(n, \lambda)}_{(\nu, 1^{n + k - m})}$ for all $n \ge \lambda_1$ with $m \le n + k$ (`eval_paddedCycleCharPoly`, `exists_poly_spechtCharValue_paddedCyclePartition`).

The concluding Question at lines 472–474 (*"Find explicit nice expansions for such (and similar) polynomials of character values"*) is an open-ended qualitative research prompt rather than a mathematical theorem or conjecture predicate; post-`\end{document}` draft notes (lines 511–559) are uncompiled and outside source scope.

## Module Organization

| Module | Source Reference | Key Declarations |
|:--- |:--- |:--- |
| `PaperLib.RepresentationTheory.Symmetric.SkewCharacter` | Background (Stanley *EC2* §7.18; Macdonald Ch. I §7) | `YoungDiagram.skewSpechtModuleℚ`, `YoungDiagram.skewSpechtModuleℂ`, `YoungDiagram.skewSpechtChar`, `YoungDiagram.skewSpechtCharValue`, `YoungDiagram.skewSpechtClassFunction`, `YoungDiagram.stableFrobeniusCharacteristic_skewSpechtClassFunction`, `YoungDiagram.skewSpechtChar_one` |
| `Papers.arxiv_2509_13190.Defs` | Notations & Partition Constructions (lines 158–168, 252, 316, 401) | `prependRowDiagram`, `prependPart`, `ofPartition_ones_le_ofPartition`, `subPartition`, `uniformCyclePartition`, `appendOnesPartition`, `paddedCyclePartition` |
| `Papers.arxiv_2509_13190.SymmetricIdentity` | Theorem 1.1, Theorem 2.1, Eq. (2.1), Eq. (2.2) | `det_jacobiTrudi_submatrix_prependPart_eq_skewSchurPoly`, `schurPoly_prependPart_eq_sum`, `of_stableSchur_prependPart_eq_sum`, `spechtChar_prependPart_eq_sum`, `spechtChar_prependPart_eq_sum_swap`, `outerIndProd_apply_one`, `cohen_zemel_spechtChar_one`, `cohen_zemel_standardCount` |
| `Papers.arxiv_2509_13190.InducedCharacter` | Lemma 3.1 (lines 256–312) | `evalCyclePartition`, `indClassFunction_eq_sum_conjClasses_centralizer_ratio`, `zPart_eq_prod_choose_mul_zPart_mul_zPart`, `evalCyclePartition_outerIndProd`, `outerIndProd_apply_of_parts_eq`, `outerIndProd_evalCyclePartition_sub` |
| `Papers.arxiv_2509_13190.UniformCycleCharacter` | Rasala degree polynomial (line 159), Proposition 3.2, Eq. (3.1) (lines 318–356) | `cohenZemelDegreePoly`, `eval_cohenZemelDegreePoly`, `spechtCharValue_prependPart_uniformCyclePartition`, `uniformCycleCharPoly`, `eval_uniformCycleCharPoly`, `exists_poly_spechtCharValue_uniformCyclePartition`, `uniformCycleCharPoly_one` |
| `Papers.arxiv_2509_13190.PaddedCycleCharacter` | Proposition (lines 403–459) | `paddedCycleSubpartitionEquiv`, `spechtCharValue_prependPart_paddedCyclePartition_eq_repaired_sum`, `paddedCycleCharPoly`, `eval_paddedCycleCharPoly`, `exists_poly_spechtCharValue_paddedCyclePartition`, `paddedCycle_unadjusted_bound_counterexample` |
| `Papers.arxiv_2509_13190` | Root entry point | Re-exports all paper modules |
