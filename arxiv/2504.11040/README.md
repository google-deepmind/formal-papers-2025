# Infinite topological entropy, positive mean dimension, and factors of subshifts (`arXiv:2504.11040v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lei Jin and Yixiao Qiao, *"Infinite topological entropy, positive mean
dimension, and factors of subshifts"* (`arXiv:2504.11040v1`).

## Scope

Every $\mathbb{Z}$-action theorem, lemma, remark, and example in the compiled paper is formalized
and proved with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). In particular, the underlying full-shift rigidity theorem of Lindenstrauss–Weiss
(2000), Li (2013), and Coornaert (2015) for path-connected compact metrizable alphabets is proved
in full under standard Lean axioms in `PaperLib/Dynamics/Amenable/FullShiftFactor.lean` using
Brouwer's fixed point theorem and the Knaster–Kuratowski–Mazurkiewicz theorem. The one-sentence
comment at the end of Section 2 (`main.tex:92`) noting that Lemma 2.1 also extends to actions of
amenable or sofic groups is informal commentary outside the $\mathbb{Z}$-action results of the
paper and is not formalized separately.

One minor discrepancy in an unnumbered Section 2 remark on rectangular blocks (`main.tex:94`) is
documented with a formal counterexample and square specialization in
[Formalization Notes](#formalization-notes); all numbered results (Theorem 1.1, Lemma 2.1, Theorem 3.1, Theorem 3.2)
and all Section 3.1 examples are unaffected and proved verbatim.

## Module Map

- **`PaperLib/Dynamics/Amenable/FullShiftFactor.lean`**: reusable topological dynamics
  foundation defining `Dynamics.HasCompletelyPositiveMeanDim`,
  `Dynamics.HasCompletelyInfiniteEntropy`, and `Dynamics.FactorEntropyMeanDimConjecture`
  (Conjecture 3.3) on top of the canonical `Dynamics.IsTopologicalSemiconj` /
  `Dynamics.IsTopologicalFactor` interface, together with open-cover entropy monotonicity under
  semiconjugacy, the cube-face separation width-dimension bound, and the full proof that every
  nontrivial compact metrizable factor of a two-sided full shift $(K^\mathbb{Z}, \sigma)$ over a
  path-connected compact metrizable alphabet $K$ has positive mean dimension and infinite
  topological entropy.
- **`Papers/arxiv_2504_11040/Defs.lean`**: block extraction, phase subsets $X_r$, subshift of
  block type $(X, \sigma)$, phase decomposition $X = \bigcup_{r=0}^{q-1} X_r$, topological
  conjugacy $(X_r, \sigma^q) \cong (B^\mathbb{Z}, \sigma_B)$, and diagonal intersections.
- **`Papers/arxiv_2504_11040/MainTheorem.lean`**: Lemma 2.1 (union lemma for completely positive
  mean dimension) and its topological entropy counterparts, Theorem 1.1 (Main theorem) and its
  pairwise equivalences, the general (iii) $\implies$ (ii)/(i) implication for arbitrary compact
  metrizable alphabets and positive block lengths, and the Section 2 rectangle remark (square
  conjugacy and non-square counterexample).
- **`Papers/arxiv_2504_11040/Variants.lean`**: Theorem 3.2 (zero-entropy vs.
  positive-mean-dimension and infinite-entropy dichotomy for every factor of a subshift of block
  type), Theorem 3.1 (equivalence of completely infinite entropy and completely positive mean
  dimension for arbitrary subshifts of block type), and verification of Conjecture 3.3 for
  subshifts of block type.
- **`Papers/arxiv_2504_11040/Examples.lean`**: Section 3.1 sharpness examples referenced by
  Remarks 1.2–1.4 (disconnected alphabet $[0, 1] \cup [2, 3]$ with zero-dimensional $\log 2$
  entropy factor, one-dimensional torus $\mathbb{T} = \mathrm{UnitAddCircle}$ block disjoint from
  the diagonal, length-$3$ necessity of meeting $D_1 \cup D_2 \cup D_3$, triangle boundary block,
  pairwise-intersecting triple-disjoint segment block, and half-slope segment block meeting all
  three $D_i$).
- **`Papers/arxiv_2504_11040.lean`**: top-level umbrella importing all paper modules.

## Statement Mapping

| Paper item (`main.tex`) | Lean declaration |
|:--- |:--- |
| Subshift of block type (§1, `main.tex:34`) | `Papers.arxiv_2504_11040.blockSubshiftSet`, `blockSubshift`, `blockSubshiftHomeomorph` |
| Theorem 1.1 / Main theorem (`\label{main1}`, `main.tex:36–43`) | `Papers.arxiv_2504_11040.main_theorem` |
| Lemma 2.1 (`\label{general}`, `main.tex:84–89`) | `Papers.arxiv_2504_11040.hasCompletelyPositiveMeanDim_of_union` |
| §2 entropy union remarks (`main.tex:92`) | `Papers.arxiv_2504_11040.hasCompletelyInfiniteEntropy_of_union`, `hasCompletelyPositiveEntropy_of_union` |
| §2 rectangle remark (`main.tex:94`, see `## Formalization Notes`) | `Papers.arxiv_2504_11040.isTopologicallyConjugate_blockSubshift_iterate_two_of_square`, `not_isTopologicallyConjugate_twoSidedShift_of_rectangle` |
| §3.1 disconnected alphabet `[0,1] ∪ [2,3]` (`main.tex:98`) | `Papers.arxiv_2504_11040.exists_zeroDim_logTwo_factor_of_disconnectedAlphabet` |
| §3.1 one-dimensional torus example (`main.tex:100–101`) | `Papers.arxiv_2504_11040.torusShiftBlock_example` |
| §3.1 length-$3$ $D_1, D_2, D_3$ necessity (`main.tex:104` fn) | `Papers.arxiv_2504_11040.exists_inter_cubeDiag_of_hasCompletelyInfiniteEntropy` |
| §3.1 triangle boundary example (`main.tex:106`) | `Papers.arxiv_2504_11040.triangleBoundaryBlock_example` |
| §3.1 pairwise-intersecting segment example (`main.tex:106` fn) | `Papers.arxiv_2504_11040.unitSegmentBlock_example` |
| §3.1 half-slope segment example (`main.tex:108`) | `Papers.arxiv_2504_11040.halfSegmentBlock_example` |
| Theorem 3.1 (`\label{main2}`, `main.tex:114–116`) | `Papers.arxiv_2504_11040.hasCompletelyInfiniteEntropy_iff_hasCompletelyPositiveMeanDim_blockSubshift` |
| Theorem 3.2 (`\label{main3}`, `main.tex:120–122`) | `Papers.arxiv_2504_11040.dichotomy_factor_of_blockSubshift`, `theorem_main3` |
| Conjecture 3.3 (`\label{conjecture}`, `main.tex:127–135`) | `Dynamics.FactorEntropyMeanDimConjecture`, `Papers.arxiv_2504_11040.factorEntropyMeanDim_blockSubshiftHomeomorph` |

## Formalization Notes

The following minor discrepancy was observed in the remark at the end of Section 2 of Lei Jin and
Yixiao Qiao, *"Infinite topological entropy, positive mean dimension, and factors of subshifts"*
(`arXiv:2504.11040v1`, `main.tex`). All numbered results of the
paper (Theorem 1.1, Lemma 2.1, Theorem 3.1, and Theorem 3.2) and all Section 3.1 examples are
unaffected and hold verbatim.

### 1. Section 2 remark on rectangular blocks (`main.tex:94`, `arXiv:2504.11040v1`)

- **Statement in source**: In the second paragraph of *Some remarks* (`main.tex:94`), the authors
  assume that $B = [c_1, c_1'] \times [c_2, c_2'] \subset [0, 1]^2$ is a rectangle intersecting the
  diagonal of $[0, 1]^2$, and remark that in this case $(X, \sigma^2) = (X_0 \cup X_1, \sigma^2)$
  is topologically conjugate ("isomorphic") to a two-sided full shift $(A^\mathbb{Z}, \sigma)$ for
  some path-connected alphabet $A \subset [0, 1]^2$.
- **Note**: The conjugacy to a full shift holds for a square $B = [c, c'] \times [c, c']$
  (where $X_0 = X_1 = X$), but fails for non-square rectangles. For example, taking
  $B = [0, 1] \times [0, 1/2] \subset [0, 1]^2$, the block $B$ is closed, path-connected, and
  intersects the diagonal (e.g. at $(0, 0)$), yet the two open $\sigma^2$-invariant subsets
  $X \setminus X_1$ and $X \setminus X_0$ are nonempty and disjoint. Hence $(X, \sigma^2)$ is not
  topologically transitive, whereas every two-sided full shift $(A^\mathbb{Z}, \sigma)$ is
  topologically transitive; consequently $(X, \sigma^2)$ is not topologically conjugate to
  $(A^\mathbb{Z}, \sigma)$ for any topological space $A$.
- **Formalization**:
  - Counterexample (proved under standard Lean axioms):
    `Papers.arxiv_2504_11040.not_isTopologicallyConjugate_twoSidedShift_of_rectangle` in
    `Papers/arxiv_2504_11040/MainTheorem.lean`.
  - Valid square specialization:
    `Papers.arxiv_2504_11040.isTopologicallyConjugate_blockSubshift_iterate_two_of_square` in
    `Papers/arxiv_2504_11040/MainTheorem.lean`.

## Source & Attribution

- **Title**: *Infinite topological entropy, positive mean dimension, and factors of subshifts*
- **Author(s)**: Lei Jin, Yixiao Qiao
- **Copyright**: Copyright © 2025 Lei Jin, Yixiao Qiao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.11040 (`arXiv:2504.11040v1`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
