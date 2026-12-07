# Formalization of `arXiv:2503.01343`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hui Gao, *Extremal graphs with maximum complementary second Zagreb index*
(`arXiv:2503.01343`).

## Overview & Scope

Every compiled definition, observation, graph operation, intermediate claim, corollary, and the main
characterization theorem in `main.tex` is formalized and proved
entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Small-order boundary repair (`## Formalization Notes`)**: the unguarded literal statement of
  Conjecture 1 and Theorem 1 fails for `n ≤ 2` (`max_cM2_counterexample_n2`,
  `max_cM2_counterexample_n1`), as does the clique property of `G[X]` at `n = 2`
  (`xFinset_isClique_counterexample_n2`). Under the sharp condition `3 ≤ Fintype.card V`,
  Theorem 1 holds in full (`maintheorem`), witnessed non-vacuously at `n = 3` by `K_1 ∨ K̄_2`
  (`isMaxComplementarySecondZagreb_top_one_join_bot_two`).

## Module Map

- `Papers/arxiv_2503_01343/Defs.lean`: extremal graph predicate `IsMaxComplementarySecondZagreb`,
  degree orientation `degreeOrient`, vertex partition `(xFinset, yFinset)`, and simple-/mixed-graph
  modification operations (`addEdge`, `delEdge`, `addArc`, `delArc`, `delDigon`, `orientDigon`,
  `delEdgesFrom`, `delOutArcs`).
- `Papers/arxiv_2503_01343/Counterexamples.lean`: small-order counterexamples for `n = 1, 2`
  (`max_cM2_counterexample_n2`, `max_cM2_counterexample_n1`,
  `xFinset_isClique_counterexample_n2`), positivity of maximum `cM₂` and nonemptiness of `Y` for
  `n ≥ 3`, and the three-vertex maximizer witness `K_1 ∨ K̄_2`.
- `Papers/arxiv_2503_01343/Operations.lean`: Section 2 preliminaries — Observation 1
  (`observation_1`, `observation_1_eq`), Observation 2 (`observation_2`, `observation_2_eq`),
  Operation A (`operation_A_le`, `operation_A_eq`), and Operation B (`operation_B`).
- `Papers/arxiv_2503_01343/ClaimsA.lean`: Section 3 Claims 1–4 (`claim_1`, `claim_2`, `claim_3`,
  `claim_4`, `claim_4_induce_eq_bot`) and Corollaries 1–2 (`corollary_1`, `corollary_2`).
- `Papers/arxiv_2503_01343/ClaimsB.lean`: Section 3 Claims 5–6 (`claim_5`, `claim_5_subset`,
  `claim_6`) and Corollary 3 (`corollary_3`).
- `Papers/arxiv_2503_01343/MainTheorem.lean`: emptiness of `X₂` (`xFinset_isClique_of_isMax`) and
  Theorem 1 (`maintheorem`).
- Shared reusable library leaf: `PaperLib/Combinatorics/TopologicalIndex/ComplementaryZagreb.lean`
  defines `SimpleGraph.complementarySecondZagrebIndex`, proves its regularity/isomorphism
  characterizations and comparisons with Albertson/σ-irregularity and the forgotten index, and
  evaluates it on complete joins `K_m ∨ K̄_k` and paths.

## Result Correspondence

| Paper Item | Source Location | Lean 4 Declaration (`Papers.arxiv_2503_01343`) |
|---|---|---|
| Observation 1 | `main.tex:185-189` | `observation_1`, `observation_1_eq` |
| Observation 2 | `main.tex:190-201` | `observation_2`, `observation_2_eq` |
| Operation A | `main.tex:205-225` | `operation_A_le`, `operation_A_eq` |
| Operation B | `main.tex:227-242` | `operation_B` |
| Claim 1 | `main.tex:248-286` | `claim_1`, `claim_1_balanced` |
| Corollary 1 | `main.tex:288-294` | `corollary_1`, `corollary_1_card` |
| Claim 2 | `main.tex:296-311` | `claim_2` |
| Claim 3 | `main.tex:313-346` | `claim_3` |
| Claim 4 | `main.tex:348-372` | `claim_4`, `claim_4_induce_eq_bot` |
| Corollary 2 | `main.tex:374-379` | `corollary_2` |
| Claim 5 | `main.tex:381-407` | `claim_5`, `claim_5_subset` |
| Claim 6 | `main.tex:409-432` | `claim_6` |
| Corollary 3 | `main.tex:434-439` | `corollary_3` |
| Conjecture 1 & Theorem 1 | `main.tex:162-170`, `441-456` | `maintheorem` (`3 ≤ Fintype.card V`), `max_cM2_counterexample_n2`, `max_cM2_counterexample_n1`, `xFinset_isClique_counterexample_n2` |

## Formalization Notes

Source: Hui Gao, *Extremal graphs with maximum complementary second Zagreb index*,
`arXiv:2503.01343` (`main.tex`).

### 1. Small-Order Boundary (`n ≤ 2`) in Conjecture 1 and Theorem 1

- **Location**: `main.tex:162-170`, and concluding step
  `main.tex:453-455`.
- **Issue**: Conjecture 1 and Theorem 1 state without a lower bound on
  the vertex order $n$ that every $n$-vertex simple graph maximizing the complementary second Zagreb
  index $cM_2(G)$ is isomorphic to $K_m \vee \overline{K_{n - m}}$ for some $1 \le m \le n - 1$.
  This literal statement fails for $n \le 2$:
  - For $n = 2$, every simple graph on two vertices is regular and therefore satisfies
    $cM_2(G) = 0$. In particular, the edgeless graph $\overline{K_2}$ maximizes $cM_2$ on `Fin 2`,
    yet it has no edges and is not isomorphic to $K_1 \vee \overline{K_1} \cong K_2$. Moreover,
    for $G = \overline{K_2}$ we have $X = V$ and $X_2 = V \neq \emptyset$, so $G[X]$ is not a
    clique (`xFinset_isClique_of_isMax` likewise requires $n \ge 3$).
  - For $n = 1$ (and $n = 0$), the integer range $1 \le m \le n - 1$ is empty, while the edgeless
    graph $\overline{K_1}$ maximizes $cM_2 = 0$.
  - In the proof (`main.tex:453-455`), the strict inequality
    $cM_2(K_{|Y|} \vee \overline{K_{|X|}}) = |X||Y|((n-1)^2 - |Y|^2) > |X||Y|((n-1)^2 - |X|^2) = cM_2(K_{|X|} \vee \overline{K_{|Y|}})$
    requires $|Y| \ge 1$. For $n = 2$ and $G = \overline{K_2}$, one has $X = V$, $Y = \emptyset$,
    $|X| = |Y| + 2 = 2$, and $|X||Y| = 0$, so both sides equal $0$.
- **Formalized Counterexamples** (under standard Lean axioms, in
  `Papers/arxiv_2503_01343/Counterexamples.lean`):
  - `Papers.arxiv_2503_01343.max_cM2_counterexample_n2`
  - `Papers.arxiv_2503_01343.max_cM2_counterexample_n1`
  - `Papers.arxiv_2503_01343.xFinset_isClique_counterexample_n2`
- **Adjusted formulation** (under standard Lean axioms):
  Adding the sharp order condition `3 ≤ Fintype.card V` ($n \ge 3$) guarantees that $K_1 \vee \overline{K_{n-1}}$
  has strictly positive complementary second Zagreb index
  (`Papers.arxiv_2503_01343.exists_pos_cM2_of_three_le_card`), which forces $Y \ne \emptyset$
  for every maximizer (`Papers.arxiv_2503_01343.yFinset_nonempty_of_isMax`), making the entire
  proof of Theorem 1 go through (`Papers.arxiv_2503_01343.xFinset_isClique_of_isMax` and
  `Papers.arxiv_2503_01343.maintheorem`). Non-vacuity at $n = 3$ is witnessed by `K_1 ∨ K̄_2`
  achieving the maximum value $cM_2 = 6$
  (`Papers.arxiv_2503_01343.isMaxComplementarySecondZagreb_top_one_join_bot_two`).

### 2. Distinct-Vertex Guard for Non-Edges (`uv ∉ E(G)`) in Operation A and Claim 1

- **Location**: `main.tex:205`, `main.tex:248-250`.
- **Clarification**: Since all graphs in the paper are simple (`main.tex:139`), writing
  $uv \notin E(G)$ refers to two distinct nonadjacent vertices $u \ne v$. In Lean, `¬ G.Adj u v`
  alone holds trivially when `u = v` by looplessness, in which case `G + uu = G` satisfies
  $cM_2(G + uu) = cM_2(G)$ without forcing $d_F^+(u) = d_F^-(u)$, and $w \in X \setminus \{u, v\}$
  could share $d_G(u)$. Accordingly, `operation_A_le`, `operation_A_eq`, `claim_1`, and
  `claim_1_balanced` include the explicit distinct-vertex hypothesis `hne : u ≠ v`.

## Source & Attribution

- **Title**: *Extremal graphs with maximum complementary second Zagreb index*
- **Author(s)**: Hui Gao
- **Copyright**: Copyright © 2025 Hui Gao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.01343 (`arXiv:2503.01343v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
