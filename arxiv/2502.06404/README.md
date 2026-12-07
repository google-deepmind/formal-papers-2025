# Center of Distances and Bernstein Sets (`arXiv:2502.06404`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Mateusz Kula's *Center of distances and Bernstein sets* (`arXiv:2502.06404`, dated 2025-02-10).

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: Center of distances and Bernstein sets
- **Author**: Mateusz Kula
- **Copyright**: Copyright © 2025 Mateusz Kula (retained under the Creative Commons license; no separate copyright line appears in `main.tex`).
- **Source**: <https://arxiv.org/abs/2502.06404> (`arXiv:2502.06404v1`, dated 2025-02-10; no DOI supplied).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — <https://creativecommons.org/licenses/by/4.0/> (legalcode: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: Provided without warranties of any kind (see Section 5 of CC BY 4.0 at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 formalization in `Papers/arxiv_2502_06404.lean` and `Papers/arxiv_2502_06404/`, together with `README.md`, is an AI-generated adaptation translated from the source preprint.
- **Non-endorsement Notice**: No endorsement by or affiliation with the original author is implied.

## Mathematical Overview

Given a pseudometric space `(E, dist)` and a subset `X ⊆ E`, the **center of distances** of `X` is

$$S(X) := \{a \in [0, \infty) \mid \forall x \in X,\, \exists y \in X,\, \mathrm{dist}(x, y) = a\}.$$

For `X ⊆ ℝ`, this reduces to `{a ≥ 0 | ∀ x ∈ X, x + a ∈ X ∨ x - a ∈ X}`. Answering a question of M. Filipczak, Kula proves that every subset `A ⊆ [0, ∞)` containing `0` is realized as `S(X)` for a subset `X ⊆ ℝ`, and in fact `X` can be chosen to be a **Bernstein set** (meeting, along with its complement, every uncountable closed subset of `ℝ`).

All results of `main.tex` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on `Descriptive.IsBernsteinSet` and the enumeration `Descriptive.bernsteinEnumClosed` of uncountable closed subsets of `ℝ`.

## Module & Source Mapping

| Source location | Mathematical content | Lean declaration(s) | Module |
|:--- |:--- |:--- |:--- |
| Section 1 | Center of distances `S(X)` and real characterization | `Metric.centerOfDistances`, `Metric.mem_centerOfDistances_real_iff` | `Papers/arxiv_2502_06404/CenterOfDistances.lean` |
| Section 2 (`\eqref{eq1}`) | Average operator `T_C`, iterates `T_C^n`, union `T_C^∞`, fixed-point identity | `Real.avgOp`, `Real.avgOpIter`, `Real.avgOpOmega`, `Real.avgOp_avgOpOmega` | `Papers/arxiv_2502_06404/CenterOfDistances.lean` |
| Section 2 | Binary-tree representation on `2^{≤ n}`, leaf-average identity, constantness on `{x - b, x + b}` | `Real.exists_binaryTree_of_mem_avgOpIter`, `Real.eq_average_sum_of_binaryTree`, `Real.binaryTree_const_of_subset_pair` | `Papers/arxiv_2502_06404/CenterOfDistances.lean` |
| Section 3 | Span cardinality bound `< 𝔠` and surjectivity of `S` onto subsets `0 ∈ A ⊆ [0, ∞)` | `Real.card_submodule_span_rat_lt_continuum`, `Real.exists_centerOfDistances_eq` | `Papers/arxiv_2502_06404/Surjectivity.lean` |
| Section 4 | Existence of a Bernstein set `X ⊆ ℝ` with `S(X) = [0, ∞)` | `Real.exists_bernsteinSet_centerOfDistances_Ici` | `Papers/arxiv_2502_06404/BernsteinCenter.lean` |
| Section 4 | Existence of a Bernstein set `X ⊆ ℝ` with `S(X) = A` for `0 ∈ A ⊆ [0, ∞)` | `Real.exists_bernsteinSet_centerOfDistances_eq` | `Papers/arxiv_2502_06404/BernsteinCenter.lean` |
