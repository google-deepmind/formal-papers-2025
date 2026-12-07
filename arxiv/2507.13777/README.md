# Formalization of arXiv:2507.13777v1

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Ali Ghalavand, Sandi Klavžar, and Xueliang Li, *"Intertwining local (adjacency) metric dimension with the clique number of a graph"* (`arXiv:2507.13777v1`).

## Formalization Notes

All notes below refer strictly to the compiled source `metric-dimension-GKL__18_7_2025_.tex` (`arXiv:2507.13777v1`), *"Intertwining local (adjacency) metric dimension with the clique number of a graph"* by Ali Ghalavand, Sandi Klavžar, and Xueliang Li. Each item documents a statement discrepancy under the paper's stated assumptions, provides a compiling counterexample, and records the corresponding repair used in the formalization.

### 1. Boundary case `ω = 2` for the windmill family `G_{t, ω}`

- **Compiled location**: Section 1, lines 124–125.
- **Note**: The text introduces `G_{t, \omega}` for `t ≥ 2` and `ω ≥ 2` and writes `\dim_{A,l}(G_{t,\omega}) = \dim_l(G_{t,\omega}) = t(\omega - 2)`. For `ω ≥ 3` (the `ω + 1 ≥ 4` regime of Theorem 1.5 and Conjecture 1.1), this holds (`localAdjMetricDim_windmillCliqueGraph`, `localMetricDim_windmillCliqueGraph`). At the boundary value `ω = 2`, however, `G_{t, 2} \cong K_{1, t}` is a star graph with `t ≥ 2` edges, so both dimensions equal `1` rather than `t(2 - 2) = 0`.
- **Counterexample (`Papers/arxiv_2507_13777/Windmill.lean`)**: `localAdjMetricDim_windmillCliqueGraph_two` and `localMetricDim_windmillCliqueGraph_two` prove `(windmillCliqueGraph t 2).localAdjMetricDim = 1` and `(windmillCliqueGraph t 2).localMetricDim = 1` for all `t ≥ 2` on the connected graph `windmillCliqueGraph t 2` with clique number `2` (`cliqueNum_windmillCliqueGraph`).
- **Formalization**: Restrict the equality `dim_{A,l}(G_{t,\omega}) = dim_l(G_{t,\omega}) = t(\omega - 2)` to `t ≥ 2` and `ω ≥ 3`, matching `n(G) ≥ ω(G) + 1 ≥ 4` (`windmillCliqueGraph_attains_clique_ratio_bound` in `Papers/arxiv_2507_13777/MainTheorem.lean`).

### 2. Missing adjacency guard in Claim `(V)`

- **Compiled location**: Section 2, line 244 (Claim `(V)`).
- **Note**: For `1 ≤ Γ ≤ ω(G) - 1`, `X^Γ_i ∈ K_Γ(G)`, `Y_j^{ω(G)} ∈ K_{ω(G)}(G)`, and indices `l_1 ∈ [ω(G) + 1]`, `l_2 ∈ [ω(G)]`, Claim `(V)` writes that `x^Γ_{i_{l_1}} ≠ x^{ω(G)}_{j_{l_2}}` implies the existence of `l_3 ∈ [ω(G)]` with `G[x^Γ_{i_{l_1}}, x^{ω(G)}_{j_{l_2}}, x^{ω(G)}_{j_{l_3}}] ≅ P_3`. Non-equality alone is always satisfied because `X^Γ_i` and `Y_j^{ω(G)}` are vertex-disjoint, yet `x^Γ_{i_{l_1}}` need not be adjacent to any vertex of `Y_j^{ω(G)}`, in which case it is isolated in `G[{x^Γ_{i_{l_1}}, x^{ω(G)}_{j_{l_2}}, x^{ω(G)}_{j_{l_3}}}]`.
- **Counterexample (`Papers/arxiv_2507_13777/Counterexamples.lean`)**: `claimVCounterexampleGraph` is a connected `9`-vertex graph (`ω = 4`, `n = 9 ≥ 5`) formed by joining `K_5^{-1}` on `{0..4}` to `K_4` on `{5..8}` via a single edge `{0, 5}` (`connected_claimVCounterexampleGraph`, `cliqueNum_claimVCounterexampleGraph`). Its unique stage-`1` block is `{0..4}` and its unique stage-`4` block is `{5..8}`, yet `claim_V_literal_counterexample` proves that vertex `1` satisfies `1 ≠ 5` while forming no induced `P_3` with `{5, z}` for any `z ∈ {5..8}`.
- **Formalization**: Replace `x^Γ_{i_{l_1}} ≠ x^{ω(G)}_{j_{l_2}}` with the intended adjacency hypothesis `x^Γ_{i_{l_1}} x^{ω(G)}_{j_{l_2}} ∈ E(G)` (`claim_V` and `exists_pair_induced_pathGraph_three_of_edge` in `Papers/arxiv_2507_13777/Decomposition.lean`).

### 3. Base-index restriction `z ∈ [ω(G)]` in Step `(Γ.6)`

- **Compiled location**: Section 2, line 313 (Step `(Γ.6)` for `2 ≤ Γ ≤ ω(G) - 1`).
- **Note**: In Step `(Γ.6)`, when `|\tau_{Γ, ω(G)}(X^Γ_i, \mathcal{Y})| ≥ 3`, the full vertex set `V(X^Γ_i)` of cardinality `ω(G) + 1` is added to `S`, and the text requires selecting a witness `z ∈ [ω(G)]` such that `G[{x^Γ_{i_z}, y^l_1, y^l_2}] ≅ P_3`. However, every edge between `X^Γ_i` and a `Y_l ∈ \tau` may be incident only to the apex vertex `x^Γ_{i_{ω(G)+1}}`, which does not lie in `[ω(G)]` (0-indexed `{0, …, ω(G) - 1}`).
- **Counterexample (`Papers/arxiv_2507_13777/Counterexamples.lean`)**: `stepGammaSixCounterexampleGraph` is a connected `17`-vertex graph (`ω = 4`, `n = 17 ≥ 5`) joining the degree-`2` apex `4` of `K_5^{-2}` on `{0..4}` to three disjoint `K_4` cliques via edges `{4, 5}`, `{4, 9}`, `{4, 13}` (`connected_stepGammaSixCounterexampleGraph`, `cliqueNum_stepGammaSixCounterexampleGraph`). It has `K_1(G) = ∅`, unique stage-`2` block `{0..4}`, and three stage-`4` blocks all adjacent to `X` (`|\tau| = 3`); `step_gamma_six_base_index_counterexample` proves that no base vertex `starVertex ... z` with `z.val < 4` forms an induced `P_3` with any pair of vertices in any stage-`4` block.
- **Formalization**: Allow `z ∈ [ω(G) + 1]` (all vertices of `X^Γ_i`, since `V(X^Γ_i) ⊆ S` in Step `(Γ.6)`), matching Step `(1.6)` (`starCliquePair` and `starGroupSet` in `Papers/arxiv_2507_13777/Processes.lean`).

### 4. Appending `K_{2ω(G) - 1}(G)` in Step `(2ω(G) - 3.2)`

- **Compiled location**: Section 2, lines 327 and 354 (Step `(Γ.2)` at `Γ = 2ω(G) - 3`).
- **Note**: At termination of the final process (`Γ = 2ω(G) - 3`), line 327 updates `S = S ∪ \mathcal{K}_{2ω(G) - 1}(G)` (i.e., appending the remaining isolated-block vertices `V_{2ω(G) - 1}`). Adding `V_{2ω(G) - 1}` is unnecessary for local adjacency resolution—`V_{2ω(G) - 1}` is an independent set by `not_adj_of_mem_remVerts_last`, while every edge between an earlier unselected vertex `x ∈ V_s \ S` (`1 ≤ s ≤ 2ω(G) - 2`) and `V_{2ω(G) - 1}` is already resolved by Claims `(I)`–`(IV)`—and adding `V_{2ω(G) - 1}` can violate the target cardinality bound `|S| ≤ ((ω(G) - 2)/(ω(G) - 1)) n(G)` on line 354.
- **Counterexample (`Papers/arxiv_2507_13777/Counterexamples.lean`)**: `stepLastIsolatedCounterexampleGraph` is a connected `10`-vertex graph (`ω = 4`, `n = 10 ≥ 5`) consisting of `K_4` on `{0..3}` together with six pendant leaves `{4..9}` attached to `0` (`connected_stepLastIsolatedCounterexampleGraph`, `cliqueNum_stepLastIsolatedCounterexampleGraph`). Stages `1, 2, 4, 5, 6` are empty, stage `3` has one `K_5^{-3}` block contributing `3` vertices `S_0` to `S`, and stage `7` has `5` isolated vertices (`|V_7| = 5`). As proved in `step_last_isolated_union_exceeds_bound`, `S_0` already locally adjacency-resolves `G` and satisfies `(ω - 1)|S_0| = 9 ≤ 20 = (ω - 2) n(G)`, whereas `(ω - 1)|S_0 ∪ V_7| = 24 > 20`.
- **Formalization**: Omit `V_{2ω(G) - 1}` at termination of Process `2ω(G) - 3` (`upperCliqueSet` and `constructedResolvingSet` in `Papers/arxiv_2507_13777/Processes.lean`).

## Source & Attribution

- **Title**: *Intertwining local (adjacency) metric dimension with the clique number of a graph*
- **Author(s)**: Ali Ghalavand, Sandi Klavžar, Xueliang Li
- **Copyright**: Copyright © 2025 Ali Ghalavand, Sandi Klavžar, Xueliang Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.13777 (`arXiv:2507.13777v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, intermediate constructions, structural claims, theorems, and the confirmation of Conjecture 1.1 from `metric-dimension-GKL__18_7_2025_.tex` (`arXiv:2507.13777v1`) are proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms and zero `sorry`.

The formalization builds directly on Mathlib's `SimpleGraph` library and the shared reusable `PaperLib` modules:
- `PaperLib.Combinatorics.SimpleGraph.MetricDimension`: `SimpleGraph.IsMetricGenerator`, `SimpleGraph.metricDim`.
- `PaperLib.Combinatorics.SimpleGraph.LocalFractionalMetric`: `SimpleGraph.IsLocalMetricGenerator`, `SimpleGraph.localMetricDim`.
- `PaperLib.Combinatorics.SimpleGraph.LocalMetricDimension.Basic`: `SimpleGraph.IsAdjMetricGenerator`, `SimpleGraph.adjMetricDim`, `SimpleGraph.IsLocalAdjMetricGenerator`, `SimpleGraph.localAdjMetricDim`, `SimpleGraph.localMetricDim_le_metricDim`, `SimpleGraph.localAdjMetricDim_le_adjMetricDim`, and `SimpleGraph.localMetricDim_le_localAdjMetricDim` (Equation `(1)` / `\label{eq:the-key-one}`).
- `PaperLib.Combinatorics.SimpleGraph.LocalMetricDimension.Lemmas`: triangle-component gluing and induction reductions for `K_4`-free graphs.
- `PaperLib.Combinatorics.SimpleGraph.LocalMetricDimension.CliqueBounds`: `SimpleGraph.localAdjMetricDim_le_half_card_of_cliqueNum_eq_three` and `SimpleGraph.localMetricDim_le_half_card_of_cliqueNum_eq_three` (unconditional proofs of Theorems 1.2 and 1.3 via spanning-tree two-coloring and diamond-free / `K_4^-1` structural induction), plus concrete sharpness and connectedness witnesses.

All paper-specific declarations live inside `namespace Papers.arxiv_2507_13777` and are exported by `Papers/arxiv_2507_13777.lean`. Minor source-text discrepancies where literal claims fail without sharpened hypotheses or index fixes are documented with compiling counterexamples in `## Formalization Notes`.

## Module Map

| Module | Contents & Source Correspondence (`arXiv:2507.13777v1`) |
|:--- |:--- |
| `Papers.arxiv_2507_13777.Defs` | Star-deleted complete graphs `K_n^{-r}` (`completeSubStar`), clique/degree/embedding properties, and explicit Figure 1 graphs (`\label{fig1}`, Section 2, lines 140–213). |
| `Papers.arxiv_2507_13777.Windmill` | Extremal windmill clique family `G_{t, ω}` (`windmillCliqueGraph`), exact evaluations `dim_{A,l}(G_{t,ω}) = dim_l(G_{t,ω}) = t(ω - 2)` for `t ≥ 2`, `ω ≥ 3`, and boundary evaluation `1 ≠ 0` at `ω = 2` (Section 1, lines 124–128). |
| `Papers.arxiv_2507_13777.Packing` | Induced `P_3` criterion (`nonempty_pathGraph_three_iso_induce_iff`), greedy `(2ω - 1)`-stage maximum vertex-disjoint induced subgraph packing `K_1(G), …, K_{2ω-1}(G)` (`stageBlocks`, `remVerts`, `stageVerts`), partition proof, edgelessness of `G_{2ω-1}`, and canonical vertex indexing `starVertex` (Section 2, lines 215–229). |
| `Papers.arxiv_2507_13777.Decomposition` | Base `ω`-cliques (`starBaseClique`) and Structural Claims `(I)`–`(V)` (`claim_I` through `claim_V`, Section 2, lines 231–247). |
| `Papers.arxiv_2507_13777.Processes` | Cross-edge filter `tauSet` (`\tau_{i,ω}`), sequential Processes `1`, `Γ ∈ {2..ω-1}`, and `Γ ∈ {ω..2ω-3}`, Step `(1.5)` connectedness (`connected_induce_step_one_five`), `K_ω(G)` exhaustion (`starSteps_final_empty`), `ξ_t` inequalities (`xiVal`), and `constructedResolvingSet` resolution and cardinality bounds for `ω(G) ≥ 4` (Section 2, lines 249–355). |
| `Papers.arxiv_2507_13777.Counterexamples` | Compiling genuine-carrier connected graphs (`ω = 4`) refuting the unguarded `≠` condition in Claim `(V)`, the `[ω(G)]` index restriction in Step `(Γ.6)`, and the inclusion of `V_{2ω-1}` in Step `(2ω - 3.2)` (Section 2, lines 244, 313, 327, 354). |
| `Papers.arxiv_2507_13777.MainTheorem` | Equivalence between `G ≇ K_{n(G)}` and `n(G) ≥ ω(G) + 1`, Theorems 1.2, 1.3, 1.4, and 1.5, unconditional confirmation of Conjecture 1.1, and infinite equality attainment by `G_{t, ω}` (Section 1, lines 88–128). |

## Source Typography Clarifications

In addition to the mathematical statement discrepancies analyzed in `## Formalization Notes`, the compiled LaTeX source (`metric-dimension-GKL__18_7_2025_.tex`) contains a few minor typographical slips that do not affect mathematical truth:
- Line 227 writes `[|\omega(G)+1|]` for `[\omega(G)+1]`.
- Line 238 (Claim `(III)`) writes `K_{\Gamma + 1}` in place of `K_{2\omega(G) - \Gamma + 1}` (`claim_III` proves the intended `2\omega(G) - \Gamma + 1` non-clique statement, and `claim_III_literal` records the literal `K_{\Gamma + 1}` non-isomorphism by cardinality comparison).
- Line 240 (Claim `(IV)`) writes `X^{\Upsilon}_j` for `X^{\Gamma}_j`.
- Line 294 (Step `(Γ.3)`) writes `h^{\Gamma}_{i_{\omega(G)-\Gamma+1}}` for `x^{\Gamma}_{i_{\omega(G)-\Gamma+1}}`.
- Lines 327–328 write `|\mathcal{K}_{\Gamma(G)+1}|` for `|\mathcal{K}_{\Gamma+1}(G)|`.
