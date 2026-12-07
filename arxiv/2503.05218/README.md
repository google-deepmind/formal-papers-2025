# Density Conditions for $k$ Vertex-Disjoint Triangles in Tripartite Graphs (`arXiv:2503.05218v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mingyang Guo and Klas Markström, *"Density conditions for $k$ vertex-disjoint triangles in tripartite graphs"* (`arxiv.tex`), strictly inside `namespace Papers.arxiv_2503_05218` and proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero custom `axiom`, and zero `megatheorem`s.

## Source & Attribution

- **Title**: *Density Conditions for k Vertex‐Disjoint Triangles in Tripartite Graphs*
- **Author(s)**: Mingyang Guo, Klas Markström
- **Copyright**: Copyright © 2026 Mingyang Guo, Klas Markström (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.05218 (`arXiv:2503.05218v1`); DOI: https://doi.org/10.1002/jgt.70079; Journal of Graph Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every theorem, proposition, lemma, corollary, and counterexample is verified in Lean `v4.36.0` (`module` system) under **standard Lean axioms** only (`propext`, `Classical.choice`, `Quot.sound`).
- Canonical `Mathlib` and `PaperLib` carriers are reused directly (`SimpleGraph`, `SimpleGraph.IsNClique`, `SimpleGraph.cliqueFinset`, `SimpleGraph.edgeDensity`, `SimpleGraph.turanGraph`, `SimpleGraph.extremalNumber`, `SimpleGraph.join`, `SimpleGraph.card_edgeFinset_join`, `SimpleGraph.cliqueUnion`, `SimpleGraph.IsTripartiteWith`, `SimpleGraph.IsMultipartiteWith`, `SimpleGraph.crossNeighbors`, `SimpleGraph.crossDegree`, `SimpleGraph.exists_isMatching_and_isVertexCover_between`, `SimpleGraph.IsBipartiteWith.exists_isMatching_iff_hall`, `Hypergraph.IsPartite`, `Hypergraph.matchingNum`, `SimpleGraph.isBipartite_of_cliqueFree_three_of_two_mul_lt_five_mul_minDegree`, `SimpleGraph.mantel_card_edgeFinset_le`).
- Open conjectures and problems (`Conjecture 1.1`, the Section 1 `Problem`, and the ordered `Conjecture 2.1`) are represented faithfully as named `Prop` definitions (`LinearThresholdDisjointTrianglesConjecture`, `MultipartiteCliquePackingThresholdProblem`, `BJT10TriangleDensityConjecture`) rather than axioms.
- Discrepancies in literal Section 1/2/4 statements (missing parameter/nonnegativity constraints and typos) are refuted via public counterexample theorems under standard Lean axioms and proved in repaired form; see [Formalization Notes](#formalization-notes).
- For Figure 1 (`boundplot.pdf`, `arxiv.tex:143-148`), the formalization proves the unconditional hypergraph bound `hasDisjointTriangles_of_hypergraph_uniform_bound` (`(2 + c) / 3` for all `0 ≤ c < 1`) and strict separation `tauC_lt_linear_interp_lt_hypergraph` (`τ_c < (1 - c) * ((√5 - 1) / 2) + c < (2 + c) / 3` for `0 < c < 1`). Note that the plotted curve in `boundplot.pdf` switches on `[0, 1/4]` to the conditional BJT10 `R₂` curve `2 d √(1 - d) + 2 d - 2 = c`, which joins `(0, (√5 - 1)/2)` to `(1/4, 3/4)`.

## Module Map

| Module | Contents | Source lines |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2503_05218/Defs.lean) | Core definitions (`HasDisjointTriangles`, `HasTriangleFactor`, `IsTripartiteWeight`, `IsCyclicTriple`, `IsKNCyclic`, `tauKN`, `tauC`, `FactorDensityCond`, `FactorEdgeCond`, `RSet`, `TMin`) | `arxiv.tex:60-212, 595-617` |
| [DeletionLemmas.lean](Papers/arxiv_2503_05218/DeletionLemmas.lean) | Vertex-deletion density lemmas (`delete1`, `delete2`, `delete3`) | `arxiv.tex:307-470` |
| [Preliminaries.lean](Papers/arxiv_2503_05218/Preliminaries.lean) | `Lemma 2.2`, `Lemma 2.3`, `Proposition 2.4`, `Proposition 2.5`, `Conjecture 1.1`, `Problem 1.1` | `arxiv.tex:130-154, 203-299` |
| [BSTT06.lean](Papers/arxiv_2503_05218/BSTT06.lean) | Weighted cyclic tripartite theorem (`Theorem 1.2`) and `(√5 - 1)/2` / `3/4` consequences | `arxiv.tex:69-82` |
| [BackgroundExtremal.lean](Papers/arxiv_2503_05218/BackgroundExtremal.lean) | Erdős (1962) `Theorem 1.1` (`K_k ∨ T(n - k, 2)`) and literal `K_t` refutation | `arxiv.tex:61-66` |
| [BJT10.lean](Papers/arxiv_2503_05218/BJT10.lean) | BJT10 `Theorem 2.1`, ordered `Conjecture 2.1`, `TMin` symmetry, unordered counterexample | `arxiv.tex:190-199` |
| [Section3Claims12.lean](Papers/arxiv_2503_05218/Section3Claims12.lean) | Seeing-vertex pigeonhole lemmas, Eq. (14) (`S₁` cover bound), `Claim 1` | `arxiv.tex:472-525` |
| [Section3Claim3.lean](Papers/arxiv_2503_05218/Section3Claim3.lean) | `IsS3Triangle`, `Claim 2` | `arxiv.tex:532-566` |
| [MainTheorem.lean](Papers/arxiv_2503_05218/MainTheorem.lean) | `Theorem 1.3` and sharpness `Remark` | `arxiv.tex:119-127, 474-589` |
| [MainCorollaries.lean](Papers/arxiv_2503_05218/MainCorollaries.lean) | `Corollary 1.4`, `τ_k(n) → τ_c`, hypergraph bound comparison, Figure 1 separation | `arxiv.tex:135-148` |
| [TriangleFactor.lean](Papers/arxiv_2503_05218/TriangleFactor.lean) | `Proposition 4.1`, `Claim 3`, `Claim 4` | `arxiv.tex:597-602, 635-670` |
| [TriangleFactorMain.lean](Papers/arxiv_2503_05218/TriangleFactorMain.lean) | Repaired `Theorem 4.2` and `Theorem 1.5`, Section 1 `Remark` tightness, literal counterexamples & non-vacuity | `arxiv.tex:163-180, 605-676` |

## Source Statement Coverage

- `Theorem 1.1` (`arxiv.tex:61-66`) → `erdos_1962_extremal_disjoint_triangles`, `erdos_1962_extremalNumber_eq` (with literal `t ≠ k` refutation `literal_density_graph_false`)
- `Theorem 1.2` (`arxiv.tex:78-80`) → `weighted_exists_triangle_of_isWeightedCyclic`, `hasDisjointTriangles_one_of_isWeightedCyclic`, `exists_triangle_of_bipartiteDensity_gt_golden`
- `Theorem 1.3` (`arxiv.tex:119-124`) → `main_theorem`
- Section 1 `Remark` (`arxiv.tex:126-127`) → `sharpnessGraph`, `cyclic_condition_sharpness`, `cyclic_condition_sharpness_strict_other`
- `Conjecture 1.1` (`arxiv.tex:130-132`) → `LinearThresholdDisjointTrianglesConjecture`
- `Corollary 1.4` & asymptotic limit (`arxiv.tex:135-141`) → `exists_disjointTriangles_of_tauKN_lt_bipartiteDensity`, `tendsto_tauKN_of_tendsto_div`, `tauC_zero`, `tauC_one`, `hasDisjointTriangles_iff_matchingNum_triangleHypergraph`, `hasDisjointTriangles_of_hypergraph_bound`, `tauC_lt_hypergraph_threshold`, `tauKN_lt_hypergraph_threshold`
- Figure 1 (`arxiv.tex:143-148`, `boundplot.pdf`) → `tauC_lt_linear_interp_lt_hypergraph`
- `Problem 1.1` (`arxiv.tex:152-154`) → `MultipartiteCliquePackingThresholdProblem`
- `Theorem 1.5` (`arxiv.tex:163-175`) → `triangleFactor_of_factorEdgeCond` (repaired; literal disproof `not_literal_triangleFactor_of_edgeCond`)
- Section 1 `Remark` on `Theorem 1.5` (`arxiv.tex:178-180`) → `factorTightGraph`, `factorEdgeCond_tightness`
- `Theorem 2.1` (`arxiv.tex:194-196`) → `bjt_triangle_density_r1`, `bjt_triangle_density_r2_upper`
- `Conjecture 2.1` (`arxiv.tex:197-199`) → `BJT10TriangleDensityConjecture` (ordered form; literal unordered disproof `literal_bjt_conjecture_false`)
- `Lemma 2.2` (`arxiv.tex:203-205`) → `aharoni_howard_balanced_partite_matching`, `aharoni_howard_balanced_partite_matching_tight`
- Seeing Definition (`arxiv.tex:210-212`) → `EdgeSeesVertex`, `EdgeSeesTriangle`
- `Lemma 2.3` (`arxiv.tex:216-218`) → `exists_deleteEdges_cliqueFree_of_intersecting_triangles`
- `Proposition 2.4` (`arxiv.tex:238-240`) → `isKNCyclic_of_ordered_ineqs`
- `Proposition 2.5` (`arxiv.tex:290-292`) → `isKNCyclic_iff_isKNCyclicPrime`
- `Lemma 3.1`, `Lemma 3.2`, `Lemma 3.3` (`arxiv.tex:307-470`) → `edgeDensity_delete_two_parts`, `edgeDensity_delete_one_part`, `edgeDensity_delete_balanced`, `edgeDensity_delete_balanced_of_perm`
- Eq. (14) (`S₁` cover bound), `Claim 1`, `Claim 2` (`arxiv.tex:504-566`) → `claim_s1_cover`, `claim_s2_empty`, `claim_s3_cover`
- `Proposition 4.1` (`arxiv.tex:597-599`) → `triangleFactor_of_complete_and_perfectMatchings`
- `Theorem 4.2` (`arxiv.tex:605-617`) → `triangleFactor_of_factorDensityCond` (repaired; literal disproof `not_literal_triangleFactor_of_densityCond`)
- `Claim 3` (`arxiv.tex:635-637`) → `mem_triangle_of_factorDensityCond`
- `Claim 4` (`arxiv.tex:645-647`) → `exists_disjoint_triangles_cover_small_degree`

## Formalization Notes

All items below concern compiled statements in `arxiv.tex` (`arXiv:2503.05218v1`, DOI `10.1002/jgt.70079`). Every literal counterexample theorem and repaired positive theorem below is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Typographical Index in Erdős (1962) Extremal Formula (`arxiv.tex:64`)

- **Compiled claim**: `Theorem 1.1` (`arxiv.tex:61-66`) writes $EX(n, (k+1)K_3) = \{K_t \vee T(n-k, 2)\}$ with parameter $t$ instead of $k$ (the intended unique extremal graph has $k + (n-k) = n$ vertices, namely $K_k \vee T(n-k, 2)$).
- **Disproof under standard Lean axioms**: For any $t \ne k$ (`n = 400, k = 1, t = 0`), an extremal $(k+1)K_3$-free graph on `Fin n` cannot be isomorphic to $K_t \vee T(n-k, 2)$ (`Papers.arxiv_2503_05218.literal_density_graph_refutation`, `Papers.arxiv_2503_05218.literal_density_graph_false` in `BackgroundExtremal.lean`).
- **Repair**: Formalized for $K_k \vee T(n-k, 2)$ in `Papers.arxiv_2503_05218.erdos_1962_extremal_disjoint_triangles` and `Papers.arxiv_2503_05218.erdos_1962_extremalNumber_eq`.

### 2. Omitted Minimality Hypothesis in BJT10 `Conjecture 2.1` (`arxiv.tex:197-199`)

- **Compiled claim**: `Conjecture 2.1` (`arxiv.tex:197-199`) states that for every $(\alpha, \beta, \gamma) \in R_2$, $T_{\min}(\alpha, \beta, \gamma) = 2\sqrt{\alpha\beta(1-\gamma)} + 2\gamma - 2$, without assuming $\gamma \le \alpha$ and $\gamma \le \beta$.
- **Disproof under standard Lean axioms**: Since $T_{\min}$ is symmetric in $(\alpha, \beta, \gamma)$ (`tMin_symm_ab`, `tMin_symm_bc`) and the $R_2$ upper bound `bjt_triangle_density_r2_upper` holds on $(4/5, 4/5, 3/5) \in R_2$, at $(4/5, 3/5, 4/5) \in R_2$ we have
  $$T_{\min}(4/5, 3/5, 4/5) = T_{\min}(4/5, 4/5, 3/5) \le \frac{8}{5}\sqrt{\frac{2}{5}} - \frac{4}{5} < \frac{4}{5}\sqrt{\frac{3}{5}} - \frac{2}{5}.$$
  This is proved by `Papers.arxiv_2503_05218.literal_bjt_conjecture_counterexample` and `Papers.arxiv_2503_05218.literal_bjt_conjecture_false` in `BJT10.lean`.
- **Repair**: `Papers.arxiv_2503_05218.BJT10TriangleDensityConjecture` includes the ordering condition $\gamma \le \alpha \wedge \gamma \le \beta$.

### 3. Omitted Nonnegativity Hypotheses in `Theorem 1.5` (`arxiv.tex:163-175`) and `Theorem 4.2` (`arxiv.tex:605-617`)

- **Compiled claim (density form, `Theorem 4.2`, `arxiv.tex:605-617`)**: Asserts that $(\alpha n - (n-1))(\beta n - (n-1)) + \gamma > 1$ (and cyclic permutations) suffice for a triangle-factor when $n > 240$, without requiring $1 - 1/n \le \alpha, \beta, \gamma$.
- **Compiled claim (edge-number form, `Theorem 1.5`, `arxiv.tex:163-175`)**: Parameterizes edge counts as $n^2 - n + \alpha' n^{\delta_a}, \dots$ with $\alpha' \beta' n^{\delta_a + \delta_b - 1} + \gamma' n^{\delta_c - 1} > 1$, etc., without requiring $0 \le \alpha', \beta', \gamma'$.
- **Disproofs under standard Lean axioms**: When two negative factors multiply, their product exceeds $1$: on the empty tripartite graph `⊥ : SimpleGraph (Fin (3 * 241))`, $\alpha = \beta = \gamma = 0$ satisfies `LiteralFactorDensityCond 241 0 0 0` ($(240)^2 = 57600 > 1$), and $(\alpha', \beta', \gamma', \delta_a, \delta_b, \delta_c) = (-240, -240, -240, 1, 1, 1)$ matches `0 = 241^2 - 241 + (-240) * 241` edges and satisfies `LiteralFactorEdgeCond`, yet `⊥` has zero triangles (`Papers.arxiv_2503_05218.literalFactorDensityCond_counterexample`, `Papers.arxiv_2503_05218.not_literal_triangleFactor_of_densityCond`, `Papers.arxiv_2503_05218.literalFactorEdgeCond_counterexample`, `Papers.arxiv_2503_05218.not_literal_triangleFactor_of_edgeCond` in `TriangleFactorMain.lean`).
- **Repairs & non-vacuity**: Adding $1 - 1/n \le \alpha, \beta, \gamma$ (`FactorDensityCond`) and $0 \le \alpha', \beta', \gamma'$ (`FactorEdgeCond`) recovers both theorems (`triangleFactor_of_factorDensityCond`, `triangleFactor_of_factorEdgeCond`), with joint satisfiability witnessed on the complete tripartite graph on `Fin (3 * 241)` by `exists_nonvacuous_factorDensityCond_and_factorEdgeCond`.

### 4. Typographical Slips in Section 1 `Remark` on `Theorem 1.5` (`arxiv.tex:180`)

- **Compiled text**: `arxiv.tex:180` writes $|C_1| = \beta^2 - n(n-1)$ instead of $|C_1| = \beta n^2 - n(n-1)$ and leaves implicit that $E(G[B, C]) = (B \times C) \setminus (B_1 \times C_1)$. Both are incorporated in the formalized tightness construction `factorTightGraph` and theorem `factorEdgeCond_tightness` (`TriangleFactorMain.lean`).

### 5. Deletion Lemma Typographical and Proof Details (`Lemma 3.1`–`Lemma 3.3`, `arxiv.tex:307-470`)

- **Set-difference notation**: In `Lemma 3.1` (`arxiv.tex:314, 318, 320`) and `Lemma 3.2` (`arxiv.tex:401`), `V \ T`, `W \ T`, and `A \ T` denote `V \ S`, `W \ S`, and `A \ S`.
- **Algebraic step in `Lemma 3.2` (`arxiv.tex:423-429`)**: The intermediate lines omit the factor $t = |S|$ in $(\alpha |A| - t) / (|A| - t) = \alpha - t (1 - \alpha) / (|A| - t)$, and the strict inequality in the final line holds even when $\alpha = 1$, $\beta = 1$, or $|S| = 0$ because the subtracted hypothesis expression already exceeds $1$ strictly.
- **Orientation repair in `Lemma 3.3` (`arxiv.tex:461`)**: In the proof of `Lemma 3.3`, $G_1 = G - (V_0 \cap (V \cup W))$ need not satisfy $\alpha_1 \ge \gamma_1$ and $\beta_1 \ge \gamma_1$ when vertices in $V_0 \cap U$ have low degree into $(V \setminus V_0) \cup (W \setminus V_0)$. The formalization in `DeletionLemmas.lean` repairs this step by augmenting $G$ with all cross-edges between $V_0 \cap U$ and $(V \setminus V_0) \cup (W \setminus V_0)$ (`augCrossGraph`) before deleting $V_0 \cap (V \cup W)$ and $V_0 \cap U$.

### 6. Minor Notation and Counting Normalizations (`Lemma 2.3`, `Claim 4`, `Theorem 4.2`)

- **Part labels in `Lemma 2.3` (`arxiv.tex:217`)**: `arxiv.tex:217` writes $E(G[A_i, A_{i+1}])$ for $E(G[V_i, V_{i+1}])$ and states $|V_i| \ge n > 1$; `exists_deleteEdges_cliqueFree_of_intersecting_triangles` (`Preliminaries.lean`) uses the tripartition $(V_1, V_2, V_3)$ directly.
- **Boundary and adjacency cases in `Claim 4` (`arxiv.tex:655-669`)**: When $d_{23}(x) = 1$ and $e(G[V_2, V_3]) = n(n-1)+1$ (`arxiv.tex:655`), `d_{23}(y_3) ≥ n - 1` still suffices to find a common neighbor of $y_1, y_3$ outside $T_1$; `exists_disjoint_triangles_cover_small_degree` (`TriangleFactor.lean`) also handles opposite-part non-adjacency (`arxiv.tex:661, 669`) and $y \in V(T_1)$ with $z \notin V(T_1)$.
- **Large-deficit count in `Theorem 4.2` (`arxiv.tex:673`)**: Each $S'_{ij} = \{v \in V_i \cup V_j : d_{ij}(v) \le 4n/5\}$ satisfies $|S'_{ij}| \le 5$ (giving $|\mathcal{T}_1 \cup \mathcal{T}_2| \le 18$ rather than $12$), which still yields common-neighborhood size at least $m/2$ in the remaining $m$-balanced parts for all $n > 240$ (`TriangleFactorMain.lean`).

