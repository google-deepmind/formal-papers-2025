# The $k$-Sudoku Number of Graphs (`arXiv:2505.04920v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of all results in Manju S Nair, Aparna Lakshmanan S., and S Arumugam, *The $k$-Sudoku Number of Graphs* (`arXiv:2505.04920v1`, `k-sudoku_number.tex`).

## Source & Attribution

- **Title**: *The k-Sudoku Number of Graphs*
- **Author(s)**: Manju S Nair, Aparna Lakshmanan S, S Arumugam
- **Copyright**: Copyright © 2025 Manju S Nair, Aparna Lakshmanan S, S Arumugam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.04920 (`arXiv:2505.04920v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2505.04920v1` (`k-sudoku_number.tex`, lines 1–411, together with the 10 companion diagram figures `P6.jpg`, `C6.jpg`, `K1,6.jpg`, `K3,4.jpg`, `B3,2.jpg`, `GoK1.jpg`, `Go2K1.jpg`, `subgraphs.jpg`, `P6K5.jpg`, and `P6K3.jpg`, including the Figure 8 case analysis `subgraphs.jpg` in Theorem 3.3).
- **Namespace**: Every declaration in `Papers/arxiv_2505_04920/` lives inside `namespace Papers.arxiv_2505_04920` and is re-exported by `Papers/arxiv_2505_04920.lean`.
- **Source discrepancies**: Four boundary or scope discrepancies in the compiled preprint (`arXiv:2505.04920v1`) are documented in [Formalization Notes](#formalization-notes), together with compiling Lean counterexamples and sharp repaired statements.

## Module & Source Correspondence

| Source Result (`k-sudoku_number.tex`) | Lean Module(s) | Main Declarations |
|---|---|---|
| Definition 1.1 & Lemmas 1.1–1.4 | `PaperLib.Combinatorics.SimpleGraph.SudokuColoring.*`, `Forcing` | `IsKSudokuColoring`, `kSudokuNumber`, `chromaticSudokuNumber`, `not_isKSudokuColoring_of_isLeaf_notMem`, `subset_of_isKSudokuColoring_of_three_le`, `not_isKSudokuColoring_of_adj_degree_le`, `exists_two_respectsList_pathGraph_of_pos`, `exists_two_respectsList_cycleGraph_of_subset` |
| Theorem 2.1(i)–(v) | `BipartiteFamilies` | `kSudokuNumber_pathGraph_three`, `kSudokuNumber_pathGraph_three_eq_ceil`, `kSudokuNumber_cycleGraph_two_mul_three`, `kSudokuNumber_starGraph_three`, `kSudokuNumber_completeBipartiteGraph_one_three`, `kSudokuNumber_completeBipartiteGraph_three`, `kSudokuNumber_doubleStar_one_one_three`, `kSudokuNumber_doubleStar_three_of_ne_one_one`, `kSudokuNumber_doubleStar_three` |
| Theorem 2.2 (corona $G \circ lK_1$) | `BipartiteCorona` | `kSudokuNumber_corona_bot_three_of_two_le`, `card_le_kSudokuNumber_corona_bot_one_three`, `kSudokuNumber_corona_bot_one_three_le_card_add_one`, `kSudokuNumber_corona_bot_one_three_of_isTree`, `kSudokuNumber_cycleGraph_two_mul_corona_bot_one_three`, `chromaticSudokuNumber_pathGraph_two_corona_bot_one_counterexample`, `kSudokuNumber_coronaCounterexampleBipartite_corona_bot_one_three_ne` |
| Theorem 3.1 | `MaxDegree` | `kSudokuNumber_eq_card_iff`, `kSudokuNumber_eq_card_iff_of_connected` |
| Theorem 3.2(i)–(ii) | `ExtremalForcing` | `card_leafFinset_le_kSudokuNumber_three_and_le_card`, `kSudokuNumber_three_eq_card_iff`, `kSudokuNumber_three_eq_card_sub_one_iff`, `kSudokuNumber_completeBipartiteGraph_one_one_three_counterexample` |
| Theorem 3.3 ($\mathrm{sn}(G, 3) = n - 2$) | `AttachedFamilies`, `ExtremalSubTwoThreeNonLeaf`, `ExtremalSubTwoFourCycle`, `ExtremalSubTwoChar` | `kSudokuNumber_attachGraph_cycleGraph_four_unit_three_at`, `kSudokuNumber_attachGraph_pathGraph_four_three`, `kSudokuNumber_attachGraph_pathGraph_five_center_three`, `char_of_ncard_isNonLeaf_eq_three`, `eq_cycleGraph_four_or_attachGraph_of_fourCycle`, `kSudokuNumber_three_eq_card_sub_two_iff` |
| Theorem 3.4 & Note | `PathCliqueCaseFourLe`, `PathCliqueCaseThree` | `chromaticSudokuNumber_attachCliqueOnEdge_pathGraph_of_four_le`, `chromaticSudokuNumber_attachCliqueOnEdge_pathGraph_eq_kSudokuNumber_add`, `chromaticSudokuNumber_attachCliqueOnEdge_pathGraph_two_four_counterexample`, `chromaticSudokuNumber_attachCliqueOnEdge_pathGraph_lt`, `chromaticSudokuNumber_attachCliqueOnEdge_pathGraph_three_eq` |
| Theorem 3.5 | `CliqueExtension` | `attachCliqueOnEdge`, `chromaticSudokuNumber_attachCliqueOnEdge_le` |
| Theorem 3.6 & Corollary 3.7 | `CliqueExtension`, `CliqueExtCounterexample` | `chromaticSudokuNumber_attachGraph_clique_le`, `kSudokuNumber_le_chromaticSudokuNumber_attachGraph_clique_add`, `chromaticSudokuNumber_attachGraph_clique_eq_of_sub_le_one`, `chromaticSudokuNumber_attachGraph_edge_le`, `kSudokuNumber_three_le_chromaticSudokuNumber_attachGraph_edge_add_one`, `counterexample_cliqueExtension_chromaticSudokuNumber` |
| Theorem 3.8 | `InducedSupergraph` | `exists_induced_supergraph_triple` |

## Formalization Notes

This file documents four statement discrepancies in the compiled source `k-sudoku_number.tex` (`arXiv:2505.04920v1`) of Manju S Nair, Aparna Lakshmanan S., and S Arumugam, *The $k$-Sudoku Number of Graphs*, together with the corresponding Lean 4 counterexamples and repaired theorems in `namespace Papers.arxiv_2505_04920`.

---

### 1. Theorem 2.2 (`k-sudoku_number.tex`, lines 171–178): Missing $k = 3$ Parameter and $l = 1$ Lower Bound on General Bipartite Graphs

- **Compiled source statement (`arXiv:2505.04920v1`, lines 172–177)**:
  > For any bipartite graph $G$ of order $n$,
  > $$\mathrm{sn}(G \circ lK_1) = \begin{cases} n + 1; & \text{if } l = 1 \\ ln; & \text{if } l \ge 2. \end{cases}$$

- **Discrepancies**:
  1. **Missing parameter $k = 3$**: Throughout the proof (lines 183–192), the parameter evaluated is the $3$-Sudoku number $\mathrm{sn}(G \circ lK_1, 3)$, whereas the display omits `, 3` and writes the chromatic Sudoku number $\mathrm{sn}(G \circ lK_1)$ (for $G = P_2$, $\chi(P_2 \circ K_1) = 2$ and $\mathrm{sn}(P_2 \circ K_1) = 1 \ne 3 = 2 + 1$).
  2. **Statement discrepancy in Case I ($l = 1$) for general connected bipartite graphs**: In Case I ($l = 1$, line 183), the proof argues that when only the $n$ pendant vertices are colored, any two vertices of $G$ lie on a path whose vertices each have two available colors, and invokes Lemma 1.3 (`exists_two_respectsList_pathGraph_of_pos`). While every finite tree and every even cycle is $2$-choosable with non-unique list colorings (so $\mathrm{sn}(G \circ K_1, 3) = n + 1$ holds for all trees and even cycles), a cyclic bipartite graph $G$ need not have non-unique $2$-list colorings: Lemma 1.3 applies to induced path components rather than cyclic graphs where multiple paths constrain the same endpoints. On the $6$-vertex, $7$-edge connected bipartite graph $G = K_{3, 3} \setminus \{(1, 5), (2, 4)\}$ on `Fin 6` (bipartition $\{0, 1, 2\} \sqcup \{3, 4, 5\}$), coloring only the $6$ pendant vertices with $(2, 1, 0, 1, 0, 2)$ uniquely forces the base $3$-coloring $(1, 0, 1, 2, 2, 0)$ (if vertex $0$ took color $0$, the $4$-cycle $0 - 3 - 2 - 5 - 0$ would force $3 \mapsto 2$, $2 \mapsto 1$, $5 \mapsto 0$, contradicting the edge $\{0, 5\}$, hence $0 \mapsto 1$ and unit propagation forces $4, 5, 1, 3, 2$). Thus $\mathrm{sn}(G \circ K_1, 3) = 6 = n \ne n + 1$.

- **Lean counterexamples (`Papers/arxiv_2505_04920/BipartiteCorona.lean`)**:
  - `chromaticSudokuNumber_pathGraph_two_corona_bot_one_counterexample`: `(pathGraph 2).corona (⊥ : SimpleGraph (Fin 1))` has chromatic Sudoku number `1 ≠ 2 + 1`.
  - `kSudokuNumber_coronaCounterexampleBipartite_corona_bot_one_three` and `kSudokuNumber_coronaCounterexampleBipartite_corona_bot_one_three_ne`: `coronaCounterexampleBipartite` ($K_{3, 3} \setminus \{(1, 5), (2, 4)\}$ on `Fin 6`) is connected and bipartite of order `6` with `(coronaCounterexampleBipartite.corona (⊥ : SimpleGraph (Fin 1))).kSudokuNumber 3 = 6 ≠ 6 + 1`.

- **Repaired Lean statements (`Papers/arxiv_2505_04920/BipartiteCorona.lean`)**:
  - `kSudokuNumber_corona_bot_three_of_two_le`: for every finite connected bipartite graph $G$ of order $n$ and every $l \ge 2$, $\mathrm{sn}(G \circ lK_1, 3) = ln$.
  - `card_le_kSudokuNumber_corona_bot_one_three` and `kSudokuNumber_corona_bot_one_three_le_card_add_one`: for every finite connected bipartite graph $G$ of order $n$, $n \le \mathrm{sn}(G \circ K_1, 3) \le n + 1$.
  - `kSudokuNumber_corona_bot_one_three_of_isTree` and `kSudokuNumber_cycleGraph_two_mul_corona_bot_one_three`: $\mathrm{sn}(G \circ K_1, 3) = n + 1$ holds for every finite tree $G$ and every even cycle $C_{2m}$ ($m \ge 2$).

---

### 2. Theorem 3.2(ii) (`k-sudoku_number.tex`, line 229): Missing $n \ge 2$ Condition on the Star $K_{1, n}$

- **Compiled source statement (`arXiv:2505.04920v1`, line 229)**:
  > (ii) $\mathrm{sn}(G, 3) = n(G) - 1$ if and only if $G$ is either a star $K_{1, n}$ or a path $P_4$.

- **Discrepancy**: Theorem 2.1(iii) (line 99) states $\mathrm{sn}(K_{1, n}, 3) = n$ under the restriction $n \ge 2$, whereas Theorem 3.2(ii) omits $n \ge 2$. For $n = 1$, $K_{1, 1} \cong K_2$ is connected and bipartite of order $2$, and by Theorem 3.2(i) satisfies $\mathrm{sn}(K_{1, 1}, 3) = 2 \ne 2 - 1 = 1$.

- **Lean counterexample (`Papers/arxiv_2505_04920/ExtremalForcing.lean`)**:
  - `kSudokuNumber_completeBipartiteGraph_one_one_three_counterexample`: `completeBipartiteGraph (Fin 1) (Fin 1)` is connected and bipartite of order `2` with `kSudokuNumber 3 = 2 ≠ 2 - 1`.

- **Repaired Lean statement (`Papers/arxiv_2505_04920/ExtremalForcing.lean`)**:
  - `kSudokuNumber_three_eq_card_sub_one_iff`: restricts the star branch to `∃ m : ℕ, 2 ≤ m ∧ Nonempty (G ≃g completeBipartiteGraph (Fin 1) (Fin m))`.

---

### 3. Theorem 3.4 (`\label{th2}`, `k-sudoku_number.tex`, lines 323–328): Edge Case $n = 2$ and Scope of the Second Sentence

- **Compiled source statement (`arXiv:2505.04920v1`, lines 324–326)**:
  > Let $H$ be the graph obtained from a path $P_n$ by attaching a complete graph $K_m$ on any edge of $P_n$. Then,
  > $$\mathrm{sn}(H) = \mathrm{sn}(P_n, m) + m - 4 = n + m - 4, \text{ where } m \ge 4.$$
  > Also, $\mathrm{sn}(H) = \mathrm{sn}(P_n, 3)$.

- **Discrepancies**:
  1. **Edge case $n = 2$ in Case I ($m \ge 4$)**: For $n = 2$, $P_2$ has a single edge and attaching $K_m$ produces $H \cong K_m$, which has $\chi(H) = m$ and $\mathrm{sn}(H) = m - 1 = n + m - 3$. Meanwhile, since $\Delta(P_2) = 1$, Theorem 3.1 gives $\mathrm{sn}(P_2, m) = 2$ for all $m \ge 3$, so $\mathrm{sn}(P_2, m) + m - 4 = m - 2 \ne m - 1 = \mathrm{sn}(H)$. For all $n \ge 3$ and $m \ge 4$, both $\mathrm{sn}(H) = n + m - 4$ and $\mathrm{sn}(H) = \mathrm{sn}(P_n, m) + m - 4$ hold.
  2. **Scope of the second sentence**: `"Also, sn(H) = sn(P_n, 3)"` holds specifically when $m = 3$ (Case II of the proof, line 342), not for $m \ge 4$.

- **Lean counterexamples (`Papers/arxiv_2505_04920/PathCliqueCaseFourLe.lean`)**:
  - `chromaticSudokuNumber_attachCliqueOnEdge_pathGraph_two_four_counterexample`: for `n = 2`, `m = 4`, `(attachCliqueOnEdge (pathGraph 2) 0 1 4).chromaticSudokuNumber = 3` and `(attachCliqueOnEdge (pathGraph 2) 0 1 4).chromaticSudokuNumber ≠ 2 + 4 - 4` (whereas `(pathGraph 2).kSudokuNumber 4 + 4 - 4 = 2`).
  - `chromaticSudokuNumber_attachCliqueOnEdge_pathGraph_three_four_ne_three`: for `n = 3`, `m = 4`, `(attachCliqueOnEdge (pathGraph 3) 0 1 4).chromaticSudokuNumber = 3 ≠ 2 = (pathGraph 3).kSudokuNumber 3`.

- **Repaired Lean statements (`Papers/arxiv_2505_04920/PathCliqueCaseFourLe.lean`, `Papers/arxiv_2505_04920/PathCliqueCaseThree.lean`)**:
  - `chromaticSudokuNumber_attachCliqueOnEdge_pathGraph_two`: for $n = 2$, $m \ge 2$, and any edge $uv$ of `pathGraph 2`, $\mathrm{sn}(H) = m - 1$ ($= n + m - 3$).
  - `chromaticSudokuNumber_attachCliqueOnEdge_pathGraph_of_four_le` and `chromaticSudokuNumber_attachCliqueOnEdge_pathGraph_eq_kSudokuNumber_add`: for $n \ge 3$, $m \ge 4$, and any edge $uv$ of `pathGraph n`, $\mathrm{sn}(H) = n + m - 4 = \mathrm{sn}(P_n, m) + m - 4$.
  - `chromaticSudokuNumber_attachCliqueOnEdge_pathGraph_three_eq`: for $n \ge 2$, $m = 3$, and any edge $uv$ of `pathGraph n`, $\mathrm{sn}(H) = \mathrm{sn}(P_n, 3)$.

---

### 4. Theorem 3.6 and Corollary 3.7 (`k-sudoku_number.tex`, lines 371–388): Reverse Inequality $\mathrm{sn}(G, \chi(G) + 1) \le \mathrm{sn}(H)$ when $\omega(G) \ge 2$

- **Compiled source statements (`arXiv:2505.04920v1`, lines 372, 382–383)**:
  > **Theorem 3.6.** If $\chi(G) = \omega(G)$, and $H$ is the graph obtained from $G$ by adding a new vertex $w$ which is adjacent to all vertices of the clique of size $\omega(G)$, then $\mathrm{sn}(H) = \mathrm{sn}(G, \chi(G) + 1)$.
  >
  > **Corollary 3.7.** Let $H$ be the graph obtained from a bipartite graph $G$ by adding a new vertex $w$ and joining to two adjacent vertices of $G$. Then, $\mathrm{sn}(H) = \mathrm{sn}(G, 3)$.

- **Discrepancy**: In the proof of Theorem 3.6 (line 378), when $w \in S$ (an optimal clue set of $H$ of size $\mathrm{sn}(H)$), up to $\omega(G)$ vertices of the clique $K$ may be uncolored in $H - w$. Assigning the color of $w$ to one uncolored vertex of $K$ leaves up to $\omega(G) - 1$ uncolored vertices in $K$, and when $\omega(G) \ge 2$ the resulting partial coloring of $G$ need not extend uniquely without the simultaneous adjacency constraint to $w$. Concretely, let `cliqueExtCounterexample` be the $10$-vertex, $14$-edge connected bipartite graph $G$ on `Fin 10` with bipartition $\{0, 1, 2, 3, 4\} \sqcup \{5, 6, 7, 8, 9\}$ and edges $\{(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 5), (2, 6), (3, 6), (3, 8), (3, 9), (4, 6), (4, 7), (4, 9)\}$ ($\chi(G) = \omega(G) = 2$). Exhaustive case analysis shows $\mathrm{sn}(G, 3) = 4$, whereas attaching a new vertex $w$ joined to the maximum clique $\{0, 5\}$ yields $H$ with $\chi(H) = 3$ and $\mathrm{sn}(H) = 3 < 4$ (coloring $\{w, 3, 7\}$ forces both $0$ and $5$ away from the color of $w$, which together with $\{3, 7\}$ uniquely determines the entire $3$-coloring of $H$).

- **Lean counterexample (`Papers/arxiv_2505_04920/CliqueExtCounterexample.lean`)**:
  - `counterexample_cliqueExtension_chromaticSudokuNumber`: on the $10$-vertex, $14$-edge connected bipartite graph `cliqueExtCounterexample` ($\chi = \omega = 2$), `cliqueExtCounterexample.kSudokuNumber 3 = 4` while the graph $H = \mathrm{attachGraph}\;\bot\;()\;\{0, 5\}\;\mathrm{cliqueExtCounterexample}$ satisfies `H.chromaticSudokuNumber = 3 < 4`.

- **Repaired Lean statements (`Papers/arxiv_2505_04920/CliqueExtension.lean`)**:
  - `chromaticSudokuNumber_attachGraph_clique_le` and `kSudokuNumber_le_chromaticSudokuNumber_attachGraph_clique_add`: for every finite graph $G$ with $\chi(G) = \omega(G) \ge 1$ and $H = \mathrm{attachGraph}\;\bot\;()\;K\;G$ obtained by joining $w$ to an $\omega(G)$-clique $K$, $\mathrm{sn}(H) \le \mathrm{sn}(G, \omega(G) + 1) \le \mathrm{sn}(H) + (\omega(G) - 1)$.
  - `chromaticSudokuNumber_attachGraph_clique_eq_of_sub_le_one`: if a minimum-size chromatic Sudoku coloring $(S, c_0)$ of $H = \mathrm{attachGraph}\;\bot\;()\;K\;G$ satisfies $\mathrm{Sum.inl}\;() \notin S$ or $|K \setminus \{x \mid \mathrm{Sum.inr}\;x \in S\}| \le 1$ (in particular whenever $\omega(G) \le 1$), then $\mathrm{sn}(H) = \mathrm{sn}(G, \omega(G) + 1)$.
  - `chromaticSudokuNumber_attachGraph_edge_le` and `kSudokuNumber_three_le_chromaticSudokuNumber_attachGraph_edge_add_one`: for every finite bipartite graph $G$ with an edge $uv$ and $H$ obtained by joining $w$ to $\{u, v\}$, $\mathrm{sn}(H) \le \mathrm{sn}(G, 3) \le \mathrm{sn}(H) + 1$.
