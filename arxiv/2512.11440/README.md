# On restrained coalitions in graphs: bounds and exact values (`arXiv:2512.11440v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andrey A. Dobrynin, Aleksey N. Glebov, and H. Golmohammadi,
*On restrained coalitions in graphs: bounds and exact values* (`arXiv:2512.11440v1`).

## Source & Attribution

- **Title**: On restrained coalitions in graphs: bounds and exact values
- **Authors**: Andrey A. Dobrynin, Aleksey N. Glebov, H. Golmohammadi
- **Copyright**: Copyright © 2025 the authors (retained under the source license)
- **Source**: [https://arxiv.org/abs/2512.11440](https://arxiv.org/abs/2512.11440) (`arXiv:2512.11440v1`,
  December 2025, `Restrained_coalition.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is
  without warranties of any kind (see Section 5 of CC BY 4.0,
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2512_11440.lean`,
  `Papers/arxiv_2512_11440/*.lean`) and companion documentation (`README.md`) are an AI-generated
  derivative work adapted from the source preprint (with the Lean 4 modules licensed under
  Apache-2.0). Proposition `\label{Tree1}` in Section 3 is formalized together with an explicit
  counterexample and sharp repaired bound (see `## Formalization Notes` below). No endorsement by
  or affiliation with the original authors or copyright holders is implied.

## Scope

- **Covered material**: All proved theorems, propositions, structural remarks, and graph
  constructions in Sections 2–4 of `Restrained_coalition.tex`
  (`arXiv:2512.11440v1`) are formalized in `namespace Papers.arxiv_2512_11440` on finite
  `SimpleGraph` and `Finpartition` carriers, along with the prerequisite bound $C(G) \le 6$ for
  graphs with $\Delta(G) \le 2$ (`SimpleGraph.coalitionNumber_le_six_of_maxDegree_le_two` in
  `PaperLib.Combinatorics.Domination.Coalition`).
- **Discrepancies & exclusions**:
  - In Section 3, Proposition `\label{Tree1}` asserts $n \ge 13$ suffices for every $\Delta \ge 3$;
    as detailed under `## Formalization Notes`, realizing $S_{\Delta + 2}$ on a tree with
    $\Delta(T) = \Delta \ge 3$ requires $n \ge 4\Delta + 1$, which is proved sharply in
    `Papers.arxiv_2512_11440.exists_isTree_maxDegree_eq_restrainedCoalitionGraph_iso_starGraph`.
  - Background external bounds mentioned in prose (such as Haynes et al.'s
    $C(G) \le (\Delta(G)+3)^2/4$ and the subcubic example in `Fig2`) and empirical census tables
    (`Tab1`–`Tab3`) are supporting commentary rather than formalized theorems.

## Formalization Notes

### Order Lower Bound in Proposition `\label{Tree1}` (`Restrained_coalition.tex:353–364`, `arXiv:2512.11440v1`)

- **Compiled source statement**: Proposition `\label{Tree1}` states that for every $n \ge 13$ and
  every $\Delta \ge 3$, there exist trees $T$ of order $n$ with maximal degree $\Delta(T) = \Delta$
  such that the restrained coalition graph of $T$ is $S_{\Delta + 2}$.
- **Mathematical note & sharp condition**: The threshold $n \ge 13$ covers only the base case
  $\Delta = 3$ (since $4 \cdot 3 + 1 = 13$). In general, any finite tree $T$ with $\Delta(T) \ge 3$
  admitting an RD-partition $\pi$ of cardinality $\Delta(T) + 2$ satisfies $|V(T)| \ge 4\Delta(T) + 1$:
  the unique pendant-containing part $P_w \in \pi$ cannot dominate $T$, forcing some vertex
  $z \notin P_w$ with no neighbor in $P_w$ to have $\Delta(T)$ neighbors $y$ in the remaining
  $\Delta(T)$ parts outside $\{P_w, \pi(z)\}$, and each corresponding branch component of $T - z$
  must contain at least $4$ vertices (a pendant vertex in $P_w$, the neighbor $y$, a partner
  vertex $u_y \notin P_w \cup \pi(z)$ witnessing the restrained condition on $y$, and at least one
  further vertex preventing $P_w \cup Q_j$ from failing to dominate $y$).
- **Verified counterexamples & sharp repair** (`Papers/arxiv_2512_11440/TreeRealizations.lean`,
  proved under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`):
  - `Papers.arxiv_2512_11440.four_mul_maxDegree_add_one_le_card_of_isTree` and
    `Papers.arxiv_2512_11440.four_mul_maxDegree_add_one_le_card_of_isTree_rc` prove
    `4 * T.maxDegree + 1 ≤ Fintype.card V`.
  - `Papers.arxiv_2512_11440.exists_isTree_card_13_maxDegree_4` exhibits a non-vacuous tree on
    `Fin 13` with `T.maxDegree = 4`, while
    `Papers.arxiv_2512_11440.not_exists_isTree_card_13_maxDegree_4_rcg_star_6` and
    `Papers.arxiv_2512_11440.not_exists_isTree_card_13_maxDegree_4_rc_eq_6` refute realization of
    $S_6$ and $RC(T) = 6$ at $(n, \Delta) = (13, 4)$ (and `Papers.arxiv_2512_11440.not_tree1_literal`
    refutes the universally quantified $(n \ge 13, \Delta \ge 3)$ statement directly).
  - `Papers.arxiv_2512_11440.exists_isTree_maxDegree_eq_restrainedCoalitionGraph_iso_starGraph`
    proves the sharp repaired proposition for all $\Delta \ge 3$ and $n \ge 4\Delta + 1$ via
    `Papers.arxiv_2512_11440.coalitionStarTree`.

## Module Structure & Source Correspondence

| Module | Source section / labels | Key declarations (`Papers.arxiv_2512_11440.*`) |
| :--- | :--- | :--- |
| `Papers/arxiv_2512_11440/UpperBounds.lean` | Section 2: `\label{T1}`, Remark (lines 205–218) | `restrainedCoalitionNumber_le_coalitionNumber`, `restrainedCoalitionNumber_le_coalitionNumber_of_connected`, `card_dominating_not_isRD_le_two`, `restrainedCoalitionGraph_iso_top_fin_two_of_card_eq_two`, `restrainedCoalitionGraph_iso_starGraph_of_card_eq_one`, `exists_isRDPartition_card_dominating_not_isRD_eq_two` |
| `Papers/arxiv_2512_11440/DominationBounds.lean` | Section 2: `\label{PropCRC}`, Remark (`k = 1` witness), `\label{gamma}` | `exists_isRDPartition_card_dominating_not_isRD_eq_one`, `exists_connected_coalitionNumber_sub_restrainedCoalitionNumber_eq`, `restrainedCoalitionNumber_le_card_sub_restrainedDominationNumber_add_two`, `restrainedCoalitionNumber_completeBipartiteGraph_eq_bound` |
| `Papers/arxiv_2512_11440/Trees.lean` | Section 3: `\label{CNdeg1}`, tree star property (lines 349–351), `\label{CNpath}` | `restrainedCoalitionNumber_le_maxDegree_add_two_of_minDegree_eq_one`, `restrainedCoalitionNumber_le_maxDegree_add_two_of_isTree`, `exists_part_forall_degree_eq_one_mem_of_isTree`, `restrainedCoalitionGraph_iso_starGraph_of_isTree`, `restrainedCoalitionNumber_pathGraph_of_le_five`, `restrainedCoalitionNumber_pathGraph_of_six_le`, `restrainedCoalitionGraph_pathGraph_iso_starGraph_two_or_three` |
| `Papers/arxiv_2512_11440/TreeRealizations.lean` | Section 3: `\label{Tree1}` | `four_mul_maxDegree_add_one_le_card_of_isTree`, `exists_isTree_card_13_maxDegree_4`, `not_exists_isTree_card_13_maxDegree_4_rcg_star_6`, `not_tree1_literal`, `coalitionStarTree`, `exists_isTree_maxDegree_eq_restrainedCoalitionGraph_iso_starGraph` |
| `Papers/arxiv_2512_11440/TreeGaps.lean` | Section 3: `\label{PropCRC-2}` | `coalitionNumber_pathGraph_two`, `coalitionNumber_pathGraph_six`, `coalitionNumber_uniformSubdividedStar`, `restrainedCoalitionNumber_uniformSubdividedStar`, `exists_isTree_coalitionNumber_sub_restrainedCoalitionNumber_eq` |
| `Papers/arxiv_2512_11440/CyclesSmall.lean` | Section 4: `\label{HE}` ($3 \le n \le 11$), `\label{Fig6}`–`\label{Fig9}` | `restrainedCoalitionNumber_cycleGraph_three`, `_four`, `_five`, `_six`, `_seven`, `_eight`, `six_le_restrainedCoalitionNumber_cycleGraph_nine`, `_ten`, `restrainedCoalitionNumber_cycleGraph_eleven` |
| `Papers/arxiv_2512_11440/Cycles.lean` | Section 4: upper bound $RC(C_n) \le 6$ (lines 456–457), `\label{HE}` (all $n \ge 3$), `\label{Fig9}` | `restrainedCoalitionNumber_cycleGraph_le_six`, `six_le_restrainedCoalitionNumber_cycleGraph_three_mul`, `six_le_restrainedCoalitionNumber_cycleGraph_three_mul_add_one`, `six_le_restrainedCoalitionNumber_cycleGraph_three_mul_add_two`, `restrainedCoalitionNumber_cycleGraph_eq_six`, `restrainedCoalitionNumber_cycleGraph_eq` |
| `Papers/arxiv_2512_11440.lean` | Sections 2–4 umbrella | Public re-export of all modules above |
