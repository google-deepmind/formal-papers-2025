# On Randić energy of a vertex (`arXiv:2509.22539v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Idweep J. Gogoi, J. Buragohain, A. Bharali, and E. Devi, *"On Randić energy of a vertex"* (`arXiv:2509.22539v1`, compiled through `\end{document}` of `Randic_energy_of_a_vertex.tex`).

## Formalization Notes

Statement discrepancies and clarifications identified while formalizing Idweep J. Gogoi, J. Buragohain, A. Bharali, and E. Devi, *"On Randić energy of a vertex"* (`Randic_energy_of_a_vertex.tex`, `arXiv:2509.22539v1`). All counterexamples and amended statements below are formalized in Lean 4 under standard Lean axioms inside `namespace Papers.arxiv_2509_22539`.

### 1. Corollary 3.1 (`Randic_energy_of_a_vertex.tex:229-236`, `arXiv:2509.22539v1`) — Necessity of $G \cong K_n$ for regular-graph equality

- **Compiled statement**: For a connected $k$-regular graph $G$ on $n$ vertices, $\mathcal{RE}_G(v_i) \le \frac{1}{n} + \sqrt{\left(\frac{1}{k} - \frac{1}{n}\right)\left(1 - \frac{1}{n}\right)}$, with *"equality holds if and only if $G \cong K_n$"*.
- **Note**: The sufficiency direction ($G \cong K_n \implies$ equality) holds (`Papers.arxiv_2509_22539.randicVertexEnergy_eq_of_completeGraph_regular`), whereas the necessity direction (*only if $G \cong K_n$*) is false. Equality holds whenever all eigenvalues of $R(G)$ other than $\lambda_1 = 1$ have equal absolute value, which occurs for non-complete regular graphs such as the $4 \times 4$ rook's graph $K_4 \square K_4$ (a connected $6$-regular graph on $16$ vertices with Randić eigenvalues $\{1, 1/3, -1/3\}$ and vertex energy $3/8$ at every vertex).
- **Lean witness**: `Papers.arxiv_2509_22539.rookFourGraph_counterexample_cor31` in [DegreeBounds.lean](Papers/arxiv_2509_22539/DegreeBounds.lean).

### 2. Theorem 3.7 (`Randic_energy_of_a_vertex.tex:243-252`, `arXiv:2509.22539v1`) — Global vs. per-vertex equality

- **Compiled statement**: For a connected graph $G$ with at least two vertices, $\forall v_i \in V$, $\mathcal{RE}_G(v_i) \ge \frac{1}{d_i}\sum_{i\sim j}\frac{1}{d_j}$, *"equality holds if and only if $G$ is a complete bipartite graph $K_{n_1,n_2}$."*
- **Scope note**: When *"equality holds"* is interpreted globally across all $v_i \in V$, the equivalence with $G \cong K_{n_1,n_2}$ holds (`Papers.arxiv_2509_22539.randicVertexEnergy_eq_sq_diag_iff`). At a single vertex $v_i$, however, equality can hold on connected graphs not isomorphic to any $K_{n_1,n_2}$, such as the midpoint vertex `2` of the $5$-vertex path $P_5$, where $\mathcal{RE}_{P_5}(2) = \frac{1}{d_2}\sum_{u \sim 2}\frac{1}{d_u} = \frac{1}{2}$.
- **Lean witness**: `Papers.arxiv_2509_22539.pathFive_mid_counterexample_thm37` in [LowerBounds.lean](Papers/arxiv_2509_22539/LowerBounds.lean).

### 3. Corollary 3.3 (`Randic_energy_of_a_vertex.tex:296-303`, `arXiv:2509.22539v1`) — Upper equality characterization for total Randić energy

- **Compiled statement**: For $2R^{(-1)}(G) \le \mathcal{RE}(G) \le \sum_{i=1}^n \sqrt{\frac{1}{d_i}\sum_{i\sim j}\frac{1}{d_j}}$, *"the lower bound attains if and only if $G \cong K_{n_1,n_2}$ and the upper bound attains if and only if $v_i$ is the central vertex of the star graph."*
- **Note**: Attaining equality in the summed upper bound requires Theorem 3.5 equality at every vertex $v_i \in V(G)$ simultaneously, forcing every vertex to be a center of the spanning star. For connected graphs with $n \ge 2$ vertices, this holds if and only if $|V(G)| = 2$ (i.e. $G \cong K_2$). On the star $S_3$ ($n = 3$), $\mathcal{RE}(S_3) = 2 \ne 1 + \sqrt{2} = \sum_{u \in V(S_3)} \sqrt{(R^2)_{uu}}$.
- **Adjusted formulation & Lean witness**: `Papers.arxiv_2509_22539.randicEnergy_eq_sum_sqrt_sq_diag_iff` and `Papers.arxiv_2509_22539.starThree_counterexample_cor33` in [BipartiteAndSeriesBounds.lean](Papers/arxiv_2509_22539/BipartiteAndSeriesBounds.lean).

### 4. Proposition 4.2 (`Randic_energy_of_a_vertex.tex:468-483`, `arXiv:2509.22539v1`) — Omitted residue class $n \equiv 3 \pmod 4$

- **Compiled statement**: The piecewise formula for $\mathcal{RE}_{C_n}(v_i)$ lists only $n \equiv 0 \pmod 4$, $n \equiv 1 \pmod 4$, and $n \equiv 2 \pmod 4$.
- **Formalization**: For $n \ge 3$ with $n \equiv 3 \pmod 4$, the same closed form $\mathcal{RE}_{C_n}(v_i) = \frac{1}{n\sin(\pi/(2n))}$ holds as for $n \equiv 1 \pmod 4$. Formalized across all four residue classes in `Papers.arxiv_2509_22539.randicVertexEnergy_cycleGraph_mod_zero`, `_mod_one`, `_mod_two`, and `_mod_three` in [TransitiveGraphs.lean](Papers/arxiv_2509_22539/TransitiveGraphs.lean).

### 5. Proposition 4.4 (`Randic_energy_of_a_vertex.tex:508-566`, `arXiv:2509.22539v1`) — Vertex count of the friendship graph $F_n$

- **Compiled statement**: Line 511 writes *"Let $F_n$ be the Friendship graph with $n$ vertices"*, whereas the defining paragraph (line 508, *"joining $n$ copies of the cycle graph $C_3$ with a common vertex"*) and proof matrix $R(F_n)$ (order $1 + 2n$, spectrum $\{1, 1/2, -1/2\}$ with multiplicities $1, n - 1, n + 1$) use the $n$-triangle friendship graph $F_n$ on $2n + 1$ vertices.
- **Formalization**: Proved for the canonical $n$-triangle friendship graph `SimpleGraph.friendshipGraph` ($2n + 1$ vertices) in `randicVertexEnergy_friendshipGraph_center`, `randicVertexEnergy_friendshipGraph_petal`, and `randicEnergy_friendshipGraph` in [SymmetricFamilies.lean](Papers/arxiv_2509_22539/SymmetricFamilies.lean).

### 6. Theorem 5.1 (`Randic_energy_of_a_vertex.tex:578-582`, `arXiv:2509.22539v1`) — Sign exponent in the Sachs expansion

- **Compiled statement**: $(-1)^k a_k = \sum_{G'} (-1)^{n - c(G')} 2^{s(G')} \prod_{v_i \in V(G')} \frac{1}{d_i}$, where $G'$ ranges over elementary subgraphs of order $k$ and $n = |V(G)|$.
- **Note**: Each elementary subgraph $G'$ of order $k$ contributes the sign $(-1)^{k - c(G')}$ rather than $(-1)^{n - c(G')}$. On $K_3$ ($n = 3$) at $k = 2$, the actual signed coefficient is $(-1)^2 a_2 = -3/4$, whereas the formula with $(-1)^{n - c(G')}$ evaluates to $+3/4$.
- **Adjusted formulation & Lean witness**: `Papers.arxiv_2509_22539.sachs_coeff_randicCharpoly` and `Papers.arxiv_2509_22539.k3_counterexample_thm51` in [Sachs.lean](Papers/arxiv_2509_22539/Sachs.lean).

### 7. Theorems 5.2, 5.3, and 5.4 (`Randic_energy_of_a_vertex.tex:589-629`, `arXiv:2509.22539v1`) — Principal submatrix $R(G)_{(v)}$ vs. induced subgraph $R(G - v)$

- **Compiled statement**: Theorem 5.2 writes $\psi_R(G - v_i; z)$ as *"the characteristic polynomial of $R(G - v_i)$"*, and Theorems 5.3–5.4 apply the bipartite quasi-order to $G - w$, $G - v$, $G_1 \cup (G_2 - w)$, and $G_2 \cup (G_1 - v)$.
- **Note**: The Coulson identity and bipartite quasi-order comparisons hold for the vertex-deleted principal submatrix $R(G)_{(v)}$ obtained by deleting row and column $v$ from $R(G)$ (retaining the degrees of $G$), whereas using the Randić matrix $R(G - v)$ of the induced subgraph (with recomputed subgraph degrees) fails for all three theorems:
  - **Theorem 5.2**: On $P_3$ at leaf vertex `0`, replacing $\psi_R((P_3)_{(0)}; z)$ with $\psi_R(P_3 - 0; z) = z^2 - 1$ makes the Coulson integral equal to $0$, whereas $\mathcal{RE}_{P_3}(0) = 1/2$ (`Papers.arxiv_2509_22539.pathThree_counterexample_thm52` in [Coulson.lean](Papers/arxiv_2509_22539/Coulson.lean)).
  - **Theorems 5.3–5.4**: On $P_4$, the induced subgraphs $P_4 - 0 \cong P_3$ and $P_4 - 1 \cong K_1 \sqcup K_2$ are both bipartite and share the identical induced Randić characteristic polynomial $x^3 - x$ (so $R(P_4 - 1) \succeq R(P_4 - 0)$ and $R(P_4 \sqcup (P_4 - 1)) \succeq R(P_4 \sqcup (P_4 - 0))$ hold with cospectrality), yet $\mathcal{RE}_{P_4}(0) = 2/3 < 5/6 = \mathcal{RE}_{P_4}(1)$ (`Papers.arxiv_2509_22539.pathFour_counterexample_thm53` and `Papers.arxiv_2509_22539.pathFour_counterexample_thm54` in [BipartiteComparison.lean](Papers/arxiv_2509_22539/BipartiteComparison.lean)).
- **Sharp theorems**: Theorem 5.2 is proved for $R(G)_{(v)}$ in `randicVertexEnergy_eq_coulson_integral` and `randicVertexEnergy_eq_coulson_complex_integral` ([Coulson.lean](Papers/arxiv_2509_22539/Coulson.lean)); Theorems 5.3–5.4 are proved for $R(G)_{(v)}$ in `randicVertexEnergy_le_of_matrixCharpolyQuasiLE`, `randicVertexEnergy_eq_iff_cospectral_of_matrixCharpolyQuasiLE`, `randicVertexEnergy_le_of_disjointUnion_quasiLE`, and `randicVertexEnergy_sum_le_of_matrixCharpolyQuasiLE` ([BipartiteComparison.lean](Papers/arxiv_2509_22539/BipartiteComparison.lean)).

## Source & Attribution

- **Title**: *On Randić energy of a vertex*
- **Author(s)**: Idweep J. Gogoi, J. Buragohain, A. Bharali, E. Devi
- **Copyright**: Copyright © 2025 Idweep J. Gogoi, J. Buragohain, A. Bharali, E. Devi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.22539 (`arXiv:2509.22539v1`); arXiv math.SP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

All compiled definitions, lemmas, propositions, theorems, corollaries, and illustrative graph examples of `arXiv:2509.22539v1` are formalized inside `namespace Papers.arxiv_2509_22539` and proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s. Statement discrepancies identified during formalization are documented with amended statements and verified standard-Lean-axioms counterexamples in `## Formalization Notes`.

The formalization builds directly on canonical shared carriers from `Mathlib` (`SimpleGraph`, `completeBipartiteGraph`, `SimpleGraph.cycleGraph`, `SimpleGraph.starGraph`, `SimpleGraph.pathGraph`, `SimpleGraph.IsBipartite`, `SimpleGraph.Coloring`, `Matrix`, Bochner integration, and continuous functional calculus) and `PaperLib` (`SimpleGraph.randicWeight`, `SimpleGraph.weightedAdjMatrix`, `SimpleGraph.weightedAdjEigenvalues`, `SimpleGraph.degreeWeightedEnergy`, `SimpleGraph.generalRandicIndex`, `SimpleGraph.completeEquipartiteGraph`, `SimpleGraph.friendshipGraph`, and `SimpleGraph.ElemSubgraph`).

## Module Map

- [Papers/arxiv_2509_22539.lean](Papers/arxiv_2509_22539/) — public umbrella module re-exporting all submodules.
- [Defs.lean](Papers/arxiv_2509_22539/Defs.lean) — Section 1–2 definitions (`randicMatrix`, `randicEigenvalues`, `randicEnergy`, `absRandicMatrix`, `randicVertexEnergy`), isomorphism/disjoint-union invariance, Lemma 2.1 (`randicVertexEnergy_eq_sum_sq_mul_abs`), Lemma 2.2 (`randicMatrix_pow_diag_eq_sum_sq_mul_pow`, `randicMatrix_sq_diag_eq`, `randicMatrix_pow_four_diag_eq`), and Example 2.1 / Figure 1 (`exampleSevenGraph` degrees, eigenvalues `1, 0, -1/2`, and vertex-energy symmetries).
- [Spectrum.lean](Papers/arxiv_2509_22539/Spectrum.lean) — Theorems 3.1–3.3: Randić spectral radius `1` (`abs_randicEigenvalues_le_one`, `randicEigenvalues_zero_eq_one`), simplicity of `1` for connected graphs (`finrank_ker_randicMatrix_sub_one_eq_one`, `randicEigenvalues_one_lt_one`), and bipartite spectral symmetry (`randicEigenvalues_symm_iff_isBipartite`).
- [UpperBounds.lean](Papers/arxiv_2509_22539/UpperBounds.lean) — Theorems 3.4–3.5: global upper bound `randicVertexEnergy_le_one` with star-center equality (`randicVertexEnergy_eq_one_of_isStarCenter`), and neighborhood quadratic bound with star-center characterization (`randicVertexEnergy_le_sqrt_sq_diag`, `randicVertexEnergy_eq_sqrt_sq_diag_iff`).
- [DegreeBounds.lean](Papers/arxiv_2509_22539/DegreeBounds.lean) — Theorem 3.6 and Corollary 3.1: degree-edge upper bound (`randicVertexEnergy_le_degree_bound`), $K_n$ and $S_n$ equality cases, regular-graph bound (`randicVertexEnergy_le_of_isRegularOfDegree`, `randicVertexEnergy_eq_of_completeGraph_regular`), and the $K_4 \square K_4$ counterexample to necessity of $G \cong K_n$ (`rookFourGraph_counterexample_cor31`).
- [LowerBounds.lean](Papers/arxiv_2509_22539/LowerBounds.lean) — Theorems 3.7–3.9 and Corollary 3.2: quadratic diagonal lower bound (`randicVertexEnergy_ge_sq_diag`, `randicVertexEnergy_eq_sq_diag_iff`, `pathFive_mid_counterexample_thm37`), minimum connected energy at star leaves (`one_div_card_sub_one_le_randicVertexEnergy`, `randicVertexEnergy_starGraph_leaf_eq_min`), Hölder lower bound (`randicVertexEnergy_ge_holder_bound`), and adjacent-vertex product bound (`mul_randicVertexEnergy_ge_of_adj`).
- [BipartiteAndSeriesBounds.lean](Papers/arxiv_2509_22539/BipartiteAndSeriesBounds.lean) — Corollary 3.3, Lemma 3.1, Corollary 3.4, Lemma 3.2, and Propositions 3.1–3.2: total energy bounds via `SimpleGraph.generalRandicIndex` (`two_mul_generalRandicIndex_neg_one_le_randicEnergy`, `randicEnergy_le_sum_sqrt_sq_diag`), corrected upper equality (`randicEnergy_eq_sum_sqrt_sq_diag_iff`) and $S_3$ counterexample (`starThree_counterexample_cor33`), bipartite partition equidistribution (`sum_randicVertexEnergy_bipartite_eq_half`, `bipartite_half_randicEnergy_bounds`), and binomial series expansion with linear and quadratic truncated bounds (`randicVertexEnergy_hasSum_binomial`, `randicVertexEnergy_eq_tsum_binomial`, `randicVertexEnergy_le_half_sq_diag_add_one`, `randicVertexEnergy_le_three_eighths_bound`).
- [TransitiveGraphs.lean](Papers/arxiv_2509_22539/TransitiveGraphs.lean) — Section 4 vertex-transitive formula (`randicVertexEnergy_eq_of_iso`, `randicVertexEnergy_eq_of_orbit`), Proposition 4.1 & Figure 2 ($K_n$, $K_5$, $K_8$), and Proposition 4.2 (cycle graphs $C_n$ across all four residue classes mod 4, including the omitted $n \equiv 3 \pmod 4$ case).
- [SymmetricFamilies.lean](Papers/arxiv_2509_22539/SymmetricFamilies.lean) — Propositions 4.3–4.4: complete bipartite graphs $K_{n_1,n_2}$, star graphs $S_n$, and friendship graphs $F_n$ on $2n + 1$ vertices (`randicVertexEnergy_friendshipGraph_center`, `randicVertexEnergy_friendshipGraph_petal`, `randicEnergy_friendshipGraph`).
- [BipartiteCharpoly.lean](Papers/arxiv_2509_22539/BipartiteCharpoly.lean) — Randić characteristic polynomial `randicCharpoly` and bipartite alternating even-codimension identities (`signed_charpoly_coeff_odd_eq_zero`, `isSymm_signed_charpoly_coeff_even_nonneg`, `signed_charpoly_eval_I_mul`).
- [Sachs.lean](Papers/arxiv_2509_22539/Sachs.lean) — Theorem 5.1: Sachs coefficient expansion `sachs_coeff_randicCharpoly` with exponent $(-1)^{k - c(G')}$ and $K_3$ counterexample `k3_counterexample_thm51` to $(-1)^{n - c(G')}$.
- [Coulson.lean](Papers/arxiv_2509_22539/Coulson.lean) — Theorem 5.2: vertex-deleted principal submatrix `randicVertexDeletedSubmatrix` and Coulson integral formulas (`randicVertexEnergy_eq_coulson_integral`, `randicVertexEnergy_eq_coulson_complex_integral`), with $P_3$ counterexample `pathThree_counterexample_thm52`.
- [BipartiteComparison.lean](Papers/arxiv_2509_22539/BipartiteComparison.lean) — Theorems 5.3–5.4: bipartite quasi-order (`charpolyEvenCoeff`, `matrixCharpolyQuasiLE`, `randicQuasiLE`), same-graph comparison and cospectrality equivalence (`randicVertexEnergy_le_of_matrixCharpolyQuasiLE`, `randicVertexEnergy_eq_iff_cospectral_of_matrixCharpolyQuasiLE`), disjoint-union comparison (`randicVertexEnergy_le_of_disjointUnion_quasiLE`, `randicVertexEnergy_sum_le_of_matrixCharpolyQuasiLE`), and $P_4$ counterexamples to the induced-subgraph reading (`pathFour_counterexample_thm53`, `pathFour_counterexample_thm54`).
