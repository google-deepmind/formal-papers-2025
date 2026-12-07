# Combinatorial Identities Using the Matrix Tree Theorem (`arXiv:2504.21319v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nayana Shibu Deepthi and Chanchal Kumar, *"Combinatorial Identities Using the Matrix Tree Theorem"* (`arXiv:2504.21319v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Combinatorial Identities Using the Matrix Tree Theorem*
- **Author(s)**: Nayana Shibu Deepthi, Chanchal Kumar
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2504.21319 (`arXiv:2504.21319v2`); arXiv math.CO (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Conventions

- All definitions, intermediate lemmas, propositions, theorems, and combinatorial identities in Sections 1–5 of `arXiv:2504.21319v2` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Vertex sets $[n] = \{1, \dots, n\}$ of complete graphs $K_n$ and $K_n \setminus \{e_{1,n}\}$ are indexed 0-based by `Fin n` with its canonical linear order (`n - k` corresponds to `⟨n - 1 - k, _⟩`, and $e_{1,n}$ corresponds to `{0, n - 1}`).
- Vertex sets $[m+n] = \{1, \dots, m\} \cup \{m+1, \dots, m+n\}$ of complete bipartite graphs $K_{m,n}$ are indexed by the lexicographic sum `Fin m ⊕ₗ Fin n` (`completeBipartiteLex m n`), placing the left part `Sum.inl i` ($0 \le i < m$) strictly below the right part `Sum.inr j` ($0 \le j < n$).
- All declarations live inside `namespace Papers.arxiv_2504_21319`.

## Module Overview

### `Papers.arxiv_2504_21319.Preliminaries` (Section 1)

- **Reduced Laplacian & Matrix-Tree Theorem (Theorem 1.1)**: `reducedLapMatrix` and `det_reducedLapMatrix_eq_spanningTreeCount`, establishing $\det(\widetilde{L}(G)) = |\mathrm{SPT}(G)|$ on finite simple graphs over a linearly ordered vertex set.
- **Edge-Deletion Decomposition (Equation (1.1)) & Modified Matrix-Tree Theorem (Theorem 1.2)**: `spanningTreesWithEdge`, `spanningTreesWithoutEdgeEquiv`, `spanningTreeCount_eq_deleteEdges_add_withEdge`, `edgeWeightedLapMatrix`, `reducedEdgeWeightedLapMatrix`, and `coeff_one_det_reducedEdgeWeightedLapMatrix`.
- **Uprooted Spanning Trees ($\mathcal{U}_G$, $\mathcal{T}_r$, $\mathcal{T}_r^{c_0}$)**: `IsUprootedAt`, `UprootedSpanningTree`, `UprootedSpanningTreeAt`, `UprootedSpanningTreeWithMaxChild`, `uprootedSpanningTreeEquivSigma`, `uprootedSpanningTreeAtEquivSigmaMaxChild`, `uprootedSpanningTreeAtEquivDeleteEdges`, and `uprootedSpanningTreeWithMaxChildEquivWithEdge`.
- **Rank-One Perturbed Diagonal Determinants**: `det_diagonal_add_vecMulVec` and `coeff_one_det_diagonal_add_single_X_sub_const`.

### `Papers.arxiv_2504_21319.CompleteGraph` (Sections 1–2)

- **Cayley's Formula & Top Root**: `det_reducedLapMatrix_top`, `spanningTreeCount_top` ($|\mathrm{SPT}(K_n)| = n^{n-2}$), and `card_uprootedSpanningTreeAt_top_last` ($|\mathcal{T}_n| = n^{n-2}$).
- **Root-Sliced Subgraphs & Theorem 2.1**: `graphKnSub` ($G_{n-k}$), `uprootedSpanningTreeAtTopEquivGraphKnSub` (Equation (2.2)), `det_reducedLapMatrix_graphKnSub` (Equation (2.3)), and `card_uprootedSpanningTreeAt_top` / `card_uprootedSpanningTreeAt_top_nat`, proving $|\mathcal{T}_{n-k}| = (n - 1 - k)\, n^{n - 2 - k}\, (n - 1)^{k - 1}$.

### `Papers.arxiv_2504_21319.CompleteBipartite` (Section 1 & Section 3)

- **Spanning Trees of $K_{m,n}$ (Equation (3.2))**: `completeBipartiteLex`, `det_reducedLapMatrix_completeBipartiteLex`, and `spanningTreeCount_completeBipartiteLex` ($|\mathrm{SPT}(K_{m,n})| = m^{n-1} n^{m-1}$).
- **Highest-Child Enumeration (Equation (3.3), Theorem 3.1, Equations (3.1) and (3.4))**: `graphKmnSub` ($G_{m+n}^k$), `uprootedSpanningTreeWithMaxChildKmnEquivWithEdge`, `card_uprootedSpanningTreeWithMaxChild_kmn` / `card_uprootedSpanningTreeWithMaxChild_kmn_nat`, and `sum_uprootedSpanningTreeWithMaxChild_kmn_eq`.

### `Papers.arxiv_2504_21319.RefinedCompleteGraph` (Section 4 & Equation (2.1))

- **Highest-Child Partition (Equation (4.1)) & Theorem 4.1**: `card_uprootedSpanningTreeAt_top_eq_sum_maxChild`, `graphKnRefined` ($G_{n-k}^j$), `uprootedSpanningTreeWithMaxChildTopEquivWithEdge` (Equation (4.2)), and `card_uprootedSpanningTreeWithMaxChild_top` / `card_uprootedSpanningTreeWithMaxChild_top_nat`, proving $|\mathcal{T}_{n-k}^j| = n^{n - k - j - 2}\, (n - 1)^{k + j - 2}\, (2n - k - j - 1)$.
- **Combinatorial Identities**: `sum_refined_uprooted_kn` (Proposition 4.2, Equation (4.3)), `double_sum_refined_uprooted_kn` (Equation (4.4)), `parametric_identity_kn` (Equation (4.8)), `identity_kn_divided` and `identity_kmn_divided` (Proposition 4.3, Equations (4.5)–(4.6)), `identity_refined_divided` (Equation (4.7)), `sum_uprootedSpanningTreeAt_top_eq` (Equation (2.1)), and `card_uprootedSpanningTree_top` (Remark 4.4, $|\mathcal{U}_{K_n}| = (n-1)^{n-1}$).

### `Papers.arxiv_2504_21319.EdgeDeletedCompleteGraph` (Section 5)

- **Single-Edge Deletion $K_n \setminus \{e_{1,n}\}$**: `knDeleteEdge`, `uprootedSpanningTreeAtTopEquivKnDeleteEdge` (Equation (5.3)), `det_reducedLapMatrix_knDeleteEdge` and `spanningTreeCount_knDeleteEdge` (Equation (5.4)), `graphKnDeleteEdgeSub` ($G'_{n-k}$), `uprootedSpanningTreeAtKnDeleteEdgeEquivSub` (Equation (5.5)), and `det_reducedLapMatrix_graphKnDeleteEdgeSub` (Equation (5.6)).
- **Theorem 5.1 & Decomposition**: `card_uprootedSpanningTreeAt_knDeleteEdge_top`, `card_uprootedSpanningTreeAt_knDeleteEdge`, `isEmpty_uprootedSpanningTreeAt_knDeleteEdge_zero`, and `card_uprootedSpanningTree_knDeleteEdge_eq_sum` (Equations (5.2) and (5.7)).
- **Identities & Kumar–Roy–Saha Formula (Equation (5.1))**: `parametric_identity_knDeleteEdge` (Equation (5.9)), `identity_knDeleteEdge_divided` (Proposition 5.2, Equation (5.8)), `identity_knDeleteEdge_expanded` (Equation (5.10)), and `card_uprootedSpanningTree_knDeleteEdge` ($|\mathcal{U}'_{K_n}| = (n-1)^{n-3}(n-2)^2$).

## Formalization Notes

- **Theorem 1.1 (`det_reducedLapMatrix_eq_spanningTreeCount`)**: Formalized over any commutative ring `R` and finite linearly ordered vertex type without requiring the graph to be connected (both sides vanish when the graph is disconnected).
- **Theorem 3.1 (`card_uprootedSpanningTreeWithMaxChild_kmn`) and Equations (3.1)/(3.4) (`sum_uprootedSpanningTreeWithMaxChild_kmn_eq`)**: Proved for all $m \ge 1$, $n \ge 1$, and $1 \le k \le m$ (covering the star case $n = 1$ under Lean's $0^0 = 1$ convention). The auxiliary `ℕ`-valued variant `card_uprootedSpanningTreeWithMaxChild_kmn_nat` is restricted to the interior range $1 \le k < m$ and $n \ge 2$ where all exponents $n - 2$, $m - k - 1$, and $k - 1$ are non-negative as natural numbers.
- **Rational vs. natural-number statements**: The main enumeration theorems (Theorems 2.1, 3.1, and 4.1) are stated over `ℚ` with integer exponents to cover boundary indices uniformly, accompanied by `ℕ`-valued variants (`*_nat`) on the parameter ranges where all exponents are non-negative.
