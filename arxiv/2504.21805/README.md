# On a Conjecture About the Sum-Freedom of the Binary Multiplicative Inverse Function

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Xiang-dong Hou and Shujun Zhao, *"On a Conjecture About the
Sum-Freedom of the Binary Multiplicative Inverse Function"* (`arXiv:2504.21805`), proving that
Carlet's sum-freedom conjecture holds whenever $n$ is not prime. Every theorem, lemma, and small-case
witness is verified completely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero extra axioms.

## Formalization Notes

Notes on statement discrepancies encountered when formalizing Xiang-dong Hou and Shujun Zhao,
*"On a Conjecture About the Sum-Freedom of the Binary Multiplicative Inverse Function"*
(`arXiv:2504.21805`, submitted 2025-04-30) from `main.tex`.

### 1. Theorem 2.3: Upper-Endpoint Exclusion in $\mathcal{K}_n$

- **Source location**: `main.tex` (`arXiv:2504.21805`),
  Section 2, Theorem 2.3 (`\label{T2.3}`, lines 126–131), displayed inclusion on lines 128–130.
- **Note**: In Section 2, eqs. `(2.1)`–`(2.2)` (lines 106–114) define $\mathcal{K}_n =
  \{1, \dots, n - 1\} \setminus \mathrm{SF}_n$, so every element of $\mathcal{K}_n$ satisfies
  $1 \le k \le n - 1$. Theorem 2.3 first proves that for $l \ge 2$ dividing $n$, an
  $r$-dimensional zero-sum $\mathbb{F}_2$-subspace $F \le \mathbb{F}_{2^n}$ with $s =
  \dim_{\mathbb{F}_{2^l}}(\mathbb{F}_{2^l} F)$, and each $0 \le t \le n / l - s$,
  $\mathbb{F}_{2^n}$ contains a $(t l + r)$-dimensional zero-sum subspace $F_t$ with
  $\dim_{\mathbb{F}_{2^l}}(\mathbb{F}_{2^l} F_t) = t + s$. It then asserts:
  $$\{t l + r : 0 \le t \le n / l - s\} \subset \mathcal{K}_n.$$
  While the subspace existence statement holds for all $0 \le t \le n / l - s$, the upper
  endpoint $t = n / l - s$ yields $t l + r = n \notin \mathcal{K}_n$ whenever $F$ is already an
  $\mathbb{F}_{2^l}$-subspace (so $r = s l$ and $F_t = \mathbb{F}_{2^n}$).
- **Compiling counterexample**:
  `Papers.arxiv_2504_21805.theorem_2_3_endpoint_counterexample` in
  `Papers/arxiv_2504_21805/Preliminaries.lean` proves that for $n = 6$, $l = 2$, and
  $F = \mathbb{F}_4 \le \mathbb{F}_{64}$, all standing hypotheses of Theorem 2.3 hold with
  $r = 2$, $s = 1$, and $t = 2 \le 6 / 2 - 1$, while $2 \cdot 2 + 2 = 6 \notin
  \mathrm{zeroSumDimSet}\ 6$.
- **Amended formalization**:
  - `Papers.arxiv_2504_21805.theorem_2_3` and
    `Papers.arxiv_2504_21805.theorem_2_3_frobeniusPow` formalize the exact subspace existence
    claim for all $0 \le t \le n / l - s$.
  - `Papers.arxiv_2504_21805.theorem_2_3_mem_zeroSumDimSet` adds the tight side condition
    $1 \le t l + r \le n - 1$, and `Papers.arxiv_2504_21805.theorem_2_3_mem_zeroSumDimSet_of_lt`
    proves the unclipped inclusion $\{t l + r : 0 \le t \le n / l - s\} \subseteq \mathcal{K}_n$
    whenever $r < s l$ (the case used in the proofs of Theorems 2.2 and 1.2).

## Source & Attribution

- **Title**: *On a Conjecture About the Sum-Freedom of the Binary Multiplicative Inverse Function*
- **Author(s)**: Xiang-dong Hou, Shujun Zhao
- **Copyright**: Copyright © 2025 Xiang-dong Hou, Shujun Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.21805 (`arXiv:2504.21805v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Results proved**:
  - Carlet's sum-freedom conjecture formulation and its zero-sum subspace equivalence
    (`FiniteField.CarletSumFreeConjecture`, `binInv`, `sumFreeSet`, `zeroSumDimSet`).
  - Dimension complement symmetry (`theorem_2_1`: $k \in \mathcal{K}_n \iff n - k \in \mathcal{K}_n$).
  - Subfield lifting (`theorem_2_3`, `theorem_2_3_frobeniusPow`) and the sharp endpoint analysis
    documented in `## Formalization Notes`.
  - Moore determinant and Dickson quotient criterion (`theorem_2_4`), specialization degree
    formulas (`lemma_3_1`, `totalDegree_fklPoly`, `degreeOf_fklPoly`), squarefreeness and
    coprimality (`squarefree_fklPoly`, `isRelPrime_fklPoly_deltaSpec`), and non-zero-sum
    extension (`lemma_3_2`).
  - Absolute irreducibility of $F_{k, l}$ over $K$ (`fklPoly_isAbsolutelyIrreducible`, Lemma 3.3).
  - Two-dimensional zero-sum extension (`theorem_3_4`, Theorem 3.4) via the Aubry–Perret singular
    plane curve bound (`MvPolynomial.abs_affineHypersurfaceCard_sub_card_le_sq_mul_sqrt`) and
    affine Bézout intersection bound (`MvPolynomial.IsRelPrime.natCard_commonAffineZeros_le`).
  - Kernel-verified small-case witnesses for $(n, k) \in \{(8, 3), (10, 3), (9, 4), (25, 7)\}$,
    full proof of the $2 \mid n \lor 3 \mid n \lor 5 \mid n$ theorem (`theorem_2_2`), and the main
    theorem for all non-prime $n$ (`theorem_1_2`, `theorem_1_2_zeroSumDimSet`,
    `theorem_1_2_exists_zeroSumSubspace`).
- **Open conjecture boundary**: Conjecture 1.1 (`FiniteField.CarletSumFreeConjecture`) remains
  open for general prime $n$ and is defined cleanly as a `Prop` rather than proved globally;
  Theorem 1.2 settles all non-prime $n$.

## Module Map

- `Papers/arxiv_2504_21805.lean` — Top-level export module for all formalized results.
- `Papers/arxiv_2504_21805/Preliminaries.lean` — `binInv`, `sumFreeSet`, `zeroSumDimSet`,
  Theorem 2.1, Theorem 2.3, and the Theorem 2.3 endpoint counterexample.
- `Papers/arxiv_2504_21805/MooreCriteria.lean` — `mooreDelta`, `mooreDeltaSkip`,
  `dicksonQuotient`, `fkPoly`, `fklPoly`, `deltaSpec`, `deltaSkipSpec`, and Theorem 2.4.
- `Papers/arxiv_2504_21805/MooreEvaluation.lean` — Linear independence and non-zero-sum
  evaluation characterizations and `totalDegree_deltaSpec`.
- `Papers/arxiv_2504_21805/MooreDegrees.lean` — Lemma 3.1 (`lemma_3_1`), total degree
  `totalDegree_fklPoly`, and partial degrees (`degreeOf_deltaSpec`, `degreeOf_fklPoly`).
- `Papers/arxiv_2504_21805/MooreSquarefree.lean` — Derivative in $X_0$, squarefreeness,
  coprimality (`isRelPrime_fklPoly_deltaSpec`), and Lemma 3.2 (`lemma_3_2`).
- `Papers/arxiv_2504_21805/AbsoluteIrred.lean` — Lemma 3.3 (`fklPoly_isAbsolutelyIrreducible`).
- `Papers/arxiv_2504_21805/TwoDimExtension.lean` — Theorem 3.4 (`theorem_3_4`,
  `theorem_3_4_subspace`).
- `Papers/arxiv_2504_21805/SmallCases.lean` — Explicit kernel-verified zero-sum witnesses for
  $(8, 3)$, $(10, 3)$, $(9, 4)$, and $(25, 7)$.
- `Papers/arxiv_2504_21805/SmallFactors.lean` — Subfield lifting bridges and Theorem 2.2
  (`theorem_2_2`).
- `Papers/arxiv_2504_21805/MainTheorem.lean` — Main Theorem 1.2 (`theorem_1_2`,
  `theorem_1_2_zeroSumDimSet`, `theorem_1_2_exists_zeroSumSubspace`).
- `## Formalization Notes` — Statement discrepancy note on Theorem 2.3.
