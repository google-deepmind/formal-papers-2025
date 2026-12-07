# On the Local Metric Dimension of $K_4$-Free Graphs (`arXiv:2506.00414v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of:

> Ali Ghalavand, Sandi Klavžar, and Xueliang Li,
> *On the local metric dimension of $K_4$-free graphs*,
> `arXiv:2506.00414v1` (2025).

## Scope

All definitions, main theorems, corollaries, and sharpness constructions in `arXiv:2506.00414v1` are formalized on canonical `PaperLib` and `Mathlib` graph invariants (`SimpleGraph.IsLocalMetricGenerator`, `SimpleGraph.IsLocalAdjMetricGenerator`, `SimpleGraph.localMetricDim`, `SimpleGraph.friendshipGraph`, and `SimpleGraph.IsTopologicallyPlanar`) with zero `sorry`s:

- **Definitions & Open Problems** (`Papers.arxiv_2506_00414.Defs`): recalls of `SimpleGraph.IsLocalMetricGenerator`, `SimpleGraph.IsLocalAdjMetricGenerator`, `SimpleGraph.localMetricDim`, and `dim_l(G) ≤ dim(G)` (`Papers.arxiv_2506_00414.localMetricDim_le_metricDim`), small-order bound `dim_l(G) ≤ n(G) - 1` (`Papers.arxiv_2506_00414.localMetricDim_le_card_sub_one`), clique-free characterization (`Papers.arxiv_2506_00414.cliqueNum_lt_iff_cliqueFree`), Problem 1 (`Papers.arxiv_2506_00414.Problem1Bound`, `Papers.arxiv_2506_00414.Problem1Statement`), and Conjecture 2 (`Papers.arxiv_2506_00414.Conjecture2Bound`, `Papers.arxiv_2506_00414.Conjecture2Statement`).
- **Theorem 3** (`Papers.arxiv_2506_00414.theorem3`): every finite connected graph $G$ with $n(G) \ge 4 > \omega(G)$ satisfies $\dim_l(G) \le \lfloor n(G) / 2 \rfloor$, proved via the stronger local adjacency metric generator bound (`Papers.arxiv_2506_00414.exists_isLocalAdjMetricGenerator_card_le_half`) from `PaperLib.Combinatorics.SimpleGraph.LocalMetricDimension.CliqueBounds`.
- **Conjecture 2 for $\omega(G) = 3$** (`Papers.arxiv_2506_00414.conjecture2_of_cliqueNum_eq_three`): confirms Conjecture 2 of Ghalavand, Henning, and Tavakoli (2023) whenever $G$ is connected, $n(G) \ge 4$, and $\omega(G) = 3$.
- **Problem 1 for $\omega(G) \le 3$** (`Papers.arxiv_2506_00414.problem1_of_cliqueNum_le_three`, `Papers.arxiv_2506_00414.problem1_of_cliqueNum_eq_three`, `Papers.arxiv_2506_00414.problem1_isTopologicallyPlanar_of_cliqueNum_le_three`, `Papers.arxiv_2506_00414.problem1_isTopologicallyPlanar_of_cliqueNum_eq_three`): confirms Problem 1 of Abrishami, Henning, and Tavakoli (2022) for every connected graph (and in particular every connected topologically planar graph) with $n(G) \ge 2$ and $\omega(G) \le 3$.
- **Sharpness & Planarity** (`Papers.arxiv_2506_00414.Sharpness`): works on the canonical friendship graph family $G_k = k K_2 + K_1$ (`SimpleGraph.friendshipGraph k`), proves $K_4$-freeness (`cliqueFree_four_friendshipGraph`) and $\omega(G_k) = 3$ for $k \ge 1$ (`cliqueNum_friendshipGraph`), proves topological planarity (`isTopologicallyPlanar_friendshipGraph`) via an explicit straight-line planar drawing in $\mathbb{C}$, establishes $\dim_l(G_k) = k = \lfloor n(G_k) / 2 \rfloor$ for all $k \ge 2$ (all odd $n \ge 5$) and $k = 0$ ($n = 1$) as well as the unified odd-$n \neq 3$ theorem (`localMetricDim_friendshipGraph_odd_ne_three`), formalizes the $n = 3$ ($G_1 \cong K_3$, $\dim_l(K_3) = 2 \neq 1$) boundary case discussed under `## Formalization Notes` below, and certifies standing-hypothesis non-vacuity (`nonvacuity_theorem3`, `nonvacuity_conjecture2_and_problem1`, `nonvacuity_conjecture2_and_problem1_hypotheses`) and the existence of infinitely many tight planar $K_4$-free graphs (`exists_infinitely_many_planar_tight`).

## Formalization Notes

- **Boundary case in the Section 1 sharpness remark (`Local-metric-dimension_GKL_.tex:101`, `arXiv:2506.00414v1`)**:
  - *Source statement*: Section 1 (`Local-metric-dimension_GKL_.tex:101`) remarks that for any positive odd integer $n$, the friendship graph $G = \frac{n-1}{2}K_2 + K_1$ (`SimpleGraph.friendshipGraph ((n - 1) / 2)`) satisfies $\dim_l(G) = \lfloor n / 2 \rfloor$.
  - *Mathematical analysis & formal counterexample*: For $n = 3$ (i.e. $k = \frac{n-1}{2} = 1$), the graph $G_1 = K_2 + K_1$ (`SimpleGraph.friendshipGraph 1`) is isomorphic to the complete graph $K_3$, which satisfies all standing graph hypotheses (`Connected`, `IsTopologicallyPlanar`, $\omega(G_1) = 3 < 4$, order $n = 3$), yet $\dim_l(G_1) = 2 \neq 1 = \lfloor 3 / 2 \rfloor$ because any single vertex lies at distance $1$ from both remaining adjacent vertices. This counterexample and the negation of the unquantified odd-$n$ claim are formalized under standard Lean axioms in `Papers.arxiv_2506_00414.localMetricDim_friendshipGraph_one`, `Papers.arxiv_2506_00414.localMetricDim_friendshipGraph_one_ne_half`, `Papers.arxiv_2506_00414.friendshipGraph_one_counterexample`, and `Papers.arxiv_2506_00414.not_forall_pos_odd_localMetricDim_friendshipGraph_eq_half`.
  - *Sharp repair & downstream results*: Adding the hypothesis $n \neq 3$ (covering $n = 1$ and all odd $n \ge 5$) yields the sharp equality $\dim_l(\frac{n-1}{2}K_2 + K_1) = \lfloor n / 2 \rfloor$, proved in `Papers.arxiv_2506_00414.localMetricDim_friendshipGraph_odd_ne_three` (combining `Papers.arxiv_2506_00414.localMetricDim_friendshipGraph_zero` at $n = 1$ and `Papers.arxiv_2506_00414.localMetricDim_friendshipGraph_eq_half` for $k \ge 2$). Because Theorem 3 (`Papers.arxiv_2506_00414.theorem3`) assumes $n(G) \ge 4$, all main theorems, corollaries, and the existence of infinitely many planar graphs attaining $\dim_l(G) = \lfloor n(G) / 2 \rfloor$ (`Papers.arxiv_2506_00414.exists_infinitely_many_planar_tight`) hold without omission.

## Module Map

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2506_00414.lean` | Top-level module re-exporting all submodules. |
| `Papers/arxiv_2506_00414/Defs.lean` | Canonical `PaperLib` recalls (`localMetricDim_le_metricDim`), `localMetricDim_le_card_sub_one`, `cliqueNum_lt_iff_cliqueFree`, `Problem1Bound` / `Problem1Statement`, `Conjecture2Bound` / `Conjecture2Statement`. |
| `Papers/arxiv_2506_00414/MainTheorem.lean` | `exists_isLocalAdjMetricGenerator_card_le_half`, `theorem3`, `conjecture2_of_cliqueNum_eq_three`, `problem1_of_cliqueNum_le_three`, `problem1_of_cliqueNum_eq_three`, `problem1_isTopologicallyPlanar_of_cliqueNum_le_three`, `problem1_isTopologicallyPlanar_of_cliqueNum_eq_three`. |
| `Papers/arxiv_2506_00414/Sharpness.lean` | Clique invariants (`cliqueFree_four_friendshipGraph`, `cliqueNum_friendshipGraph`), `isTopologicallyPlanar_friendshipGraph`, `localMetricDim_friendshipGraph`, `localMetricDim_friendshipGraph_eq_half`, `localMetricDim_friendshipGraph_zero`, `localMetricDim_friendshipGraph_odd_ne_three`, `n = 3` boundary counterexamples (`localMetricDim_friendshipGraph_one`, `localMetricDim_friendshipGraph_one_ne_half`, `friendshipGraph_one_counterexample`, `not_forall_pos_odd_localMetricDim_friendshipGraph_eq_half`), `exists_infinitely_many_planar_tight`, `nonvacuity_theorem3`, `nonvacuity_conjecture2_and_problem1`, `nonvacuity_conjecture2_and_problem1_hypotheses`. |

## Source & Attribution

- **Title**: *On the local metric dimension of $K_4$-free graphs*
- **Author(s)**: Ali Ghalavand, Sandi Klavžar, Xueliang Li
- **Copyright**: Copyright © 2025 Ali Ghalavand, Sandi Klavžar, Xueliang Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.00414 (`arXiv:2506.00414v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
