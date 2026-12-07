# Playing Snake on a Graph (`arXiv:2506.21281`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of *Playing Snake on a Graph* by Denise Graafsma, Bodo Manthey, and Alexander Skopalik (`arXiv:2506.21281`). Every definition, observation, lemma, corollary, and theorem across Sections 2–5 and Appendices A–D—including an unconditional end-to-end proof of the NP-hardness of the Hamiltonian cycle problem on grid graphs (Itai–Papadimitriou–Szwarcfiter, 1982) from `Cslib.Complexity.ThreeSAT_npHard`—is proved in `namespace Papers.arxiv_2506_21281` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s.

## Source & Attribution

- **Title**: *Playing Snake on a Graph*
- **Author(s)**: Denise Graafsma, Bodo Manthey, Alexander Skopalik
- **Copyright**: Copyright © 2025 Denise Graafsma, Bodo Manthey, Alexander Skopalik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.21281 (`arXiv:2506.21281v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

All declarations live in `namespace Papers.arxiv_2506_21281` and are re-exported by `Papers/arxiv_2506_21281.lean`.

| Paper reference (`main.tex`) | Lean declaration | Module | Summary |
| :--- | :--- | :--- | :--- |
| Section 2 (`main.tex:53–98`) | `SnakePos`, `SnakePos.LegalMove`, `SnakePos.eatStep`, `SnakePos.moveStep`, `ValidPlay`, `SnakeWinsFromNoRepeat`, `SnakeWinnable`, `snakeWinsFromNoRepeat_iff_snakeWinsFrom` | `Game.lean` | Snake positions, legal moves (with length `≤ 2` tail-move guard), eating steps, no-repetition winning strategies, and equivalence with history-free winning strategies |
| Observation 2.1 (`obs: apple on snake`, `main.tex:82`, `368`) | `ValidPlay.apple_notMem_snake` | `Game.lean` | At every time `t`, the apple location is unoccupied (`a ∉ S^t`) |
| Observation 2.2 (`obs: no Ham path`, `main.tex:102`, `377`) | `not_snakeWinnable_of_no_hamPath` | `Game.lean` | A graph without a Hamiltonian path is not snake-winnable |
| Observation 2.3 (`obs: ham-win`, `main.tex:106`, `384`) | `snakeWinnable_of_isHamiltonian` | `Game.lean` | Every Hamiltonian graph with `|V| ≥ 3` is snake-winnable |
| Observation 2.4 (`obs: bipartite ham path`, `main.tex:110`, `391`) | `not_snakeWinnable_of_bipartite_imbalance` | `Game.lean` | A bipartite graph with `||X| - |Y|| > 1` is not snake-winnable |
| Observation 2.5 (`obs: degree_one`, `main.tex:114`, `398`) | `not_snakeWinnable_of_degree_one` | `Game.lean` | Any graph with `|V| ≥ 3` and a degree-1 vertex is not snake-winnable |
| Definition 3.1 (`main.tex:122`) | `rectGridGraph`, `IsRectangularGridGraph` | `OddBipartite.lean` | Rectangular grid graphs `[m] × [n]` |
| Definition 3.2 (`main.tex:126`) | `intGridGraph`, `IsGridGraph`, `isGridGraph_iff_exists_intEmbedding` | `OddBipartite.lean` | Grid graphs (vertex-induced subgraphs of rectangular grid graphs) |
| Definition 3.3 (`main.tex:131`) | `IsThetaBranch`, `HasSpanningTheta` | `OddBipartite.lean` | Spanning theta subgraphs `Θ(p, q, r)` |
| Lemma 3.4 (`lemma: theta win`, `main.tex:142`) | `snakeWinnable_of_hasSpanningTheta` | `OddBipartite.lean` | Any graph with a spanning `Θ(|V|-3, 2, 2)` subgraph is snake-winnable |
| Theorem 3.5 (`thm: odd bipartite`, `main.tex:156`, `408`) | `snakeWinnable_iff_hasSpanningTheta_of_bipartite_odd` | `OddBipartite.lean` | An odd-sized bipartite graph (`|V| ≥ 3`) is snake-winnable iff it has a spanning `Θ(|V|-3, 2, 2)` subgraph |
| Corollary 3.6 (`cor: odd grid graph`, `main.tex:167`) | `snakeWinnable_iff_hasSpanningTheta_of_grid_odd` | `OddBipartite.lean` | An odd-sized grid graph (`|V| ≥ 3`) is snake-winnable iff it has a spanning `Θ(|V|-3, 2, 2)` subgraph |
| Theorem 3.7 (`thm: NP-hard grid`, `main.tex:174`, `454`) | `polyTimeReducible_GridHamCycle_GridSnake`, `GridHamCycle_npHard`, `GridSnake_npHard` | `SnakeHardness.lean`, `GridHamMain.lean` | Determining snake-winnability is NP-hard even restricted to grid graphs (proved unconditionally from `Cslib.Complexity.ThreeSAT_npHard`) |
| Definition 4.1 (`main.tex:196`) | Mathlib `SimpleGraph.girth` / `SimpleGraph.egirth` | `GirthCycle.lean`, `Girth.lean` | Reuses canonical Mathlib graph girth |
| Lemma 4.2 (`lemma: leave cycle`, `main.tex:212`) | `egirth_le_of_leave_cycle`, `egirth_le_of_leave_cycle_eats` | `GirthCycle.lean` | Leaving a containing cycle `C` for `m` steps outside `C` yields `g(G) ≤ |C| - ℓ + 2m + 2` |
| Corollary 4.3 (`cor: girth visit all`, `main.tex:236`, `467`) | `visit_all_outside_cycle_of_egirth_gt` | `GirthCycle.lean` | For `g(G) > 2k` and `ℓ = |V| - k` (`k ≥ 2`), leaving `C` requires visiting all of `V \ C` before returning |
| Observation 4.4 (`obs: visit to win`, `main.tex:240`, `482`) | `not_snakeWinsFrom_of_never_visits` | `GirthCycle.lean` | To win, the snake must eventually visit every unoccupied vertex |
| Lemma 4.5 (`lemma: longer cycle lose`, `main.tex:247`, `489`) | `not_snakeWinsFrom_of_longer_cycle` | `GirthCycle.lean` | For `g(G) > 2k`, `ℓ = |V| - k` (`k ≥ 2`), and `|C| > ℓ`, an apple outside `C` forces a loss |
| Corollary 4.6 (`cor: longer cycle lose three`, `main.tex:251`, `512`) | `exists_losing_apple_of_cycle_sub_one_or_two` | `GirthCycle.lean` | For `g(G) > 6` and `ℓ = |V| - 3`, a containing cycle of length `|V|-1` or `|V|-2` loses |
| Lemma 4.7 (`lemma: three left no cycle`, `main.tex:257`, `558`) | `exists_losing_apple_of_three_left_no_cycle` | `Girth.lean` | For non-Hamiltonian `G` with `g(G) > 6` and `ℓ = |V| - 3`, no containing cycle loses |
| Lemma 4.8 (`lemma: girth head to tail`, `main.tex:261`, `575`) | `exists_losing_apple_of_girth_head_to_tail` | `Girth.lean` | For non-Hamiltonian `G` with `g(G) > 6` and `ℓ = |V| - 3`, a containing cycle of length `|V|-3` loses |
| Theorem 4.9 (`thm: girth bound`, `main.tex:264`) | `not_snakeWinnable_of_nonHamiltonian_girth_gt_six`, `not_snakeWinnable_of_nonHamiltonian_egirth_gt_six` | `Girth.lean` | Every non-Hamiltonian graph with girth `> 6` is not snake-winnable |
| Appendix Lemma 4.10 (`appendix: lemma: girth no cycle`, `main.tex:528`) | `girth_no_cycle_unique_move` | `GirthNoCycle.lean` | For `g(G) > 2k` and `ℓ = |V| - k` (`k ≥ 2`) with no containing cycle, at most one next move avoids losing |
| Appendix Lemma 4.11 (`appendix: lemma: girth two left`, `main.tex:544`) | `exists_losing_apple_of_girth_two_left` | `Girth.lean` | For non-Hamiltonian `G` with `g(G) > 4` and `ℓ = |V| - 2`, two non-adjacent unoccupied vertices lose |
| Appendix Observation 4.12 (`main.tex:601`) | `girthSixExample`, `egirth_girthSixExample`, `girth_girthSixExample`, `not_isHamiltonian_girthSixExample` | `GirthTight.lean` | The 23-vertex graph of Figure 7 has girth 6 and is non-Hamiltonian |
| Appendix Observation 4.13 (`obs: grid two left adjacent`, `main.tex:609`) | `snakeWinsFrom_of_cycle_two_left_adjacent` | `GirthTight.lean` | Covering a `(|V|-2)`-cycle with two adjacent unoccupied vertices both having neighbors on the cycle wins |
| Appendix Lemma 4.14 (`appendix: lemma: girth 6 winnable`, `main.tex:616`) | `snakeWinnable_girthSixExample`, `exists_nonHamiltonian_girth_six_snakeWinnable` | `GirthTight.lean` | The 23-vertex girth-6 non-Hamiltonian graph is snake-winnable (tightness of Theorem 4.9) |
| Definition 5.1 (`main.tex:286`) | TauCeti `SimpleGraph.vertexConnectivity`, `SimpleGraph.IsCutVertex`, `vertexConnectivity_eq_one_iff_exists_isCutVertex` | `ConnectivityWin.lean` | Reuses canonical TauCeti vertex connectivity and cut vertices |
| Observation 5.2 (`obs:too_many_comp`, `main.tex:290`, `646`) | `not_snakeWinnable_of_three_le_components` | `ConnectivityWin.lean` | If `G - v` has at least 3 components, `G` is not snake-winnable |
| Lemma 5.3 (`lemma: 1c win`, `main.tex:302`, `681`) | `snakeWinnable_of_two_complete_components` | `ConnectivityWin.lean` | Two equal-size components `G₁, G₂` (`m ≥ 2`) with `G₁ + v` and `G₂ + v` complete is snake-winnable |
| Lemma 5.4 (`lemma: too long 1c`, `main.tex:314`, `692`) | `not_snakeWinsFrom_of_head_in_comp_length_ge` | `Connectivity.lean` | Head in `G₁`, length `≥ |V(G₁)| + 2`, and an unoccupied vertex in `G₂` loses |
| Lemma 5.5 (`lemma: too long apple 1c`, `main.tex:318`, `699`) | `not_snakeWinsFrom_of_head_apple_in_comp` | `Connectivity.lean` | Head and apple in `G₁`, length `≥ |V(G₁)| + 1`, and an unoccupied vertex in `G₂` loses |
| Lemma 5.6 (`lemma: 1c diff size`, `main.tex:324`) | `not_snakeWinnable_of_comp_card_ne` | `Connectivity.lean` | Two components of `G - v` of unequal sizes cannot be snake-winnable |
| Lemma 5.7 (`lemma: 1c not comp`, `main.tex:339`, `765`) | `not_snakeWinnable_of_not_both_complete` | `Connectivity.lean` | If `G₁ + v` and `G₂ + v` are not both complete, `G` is not snake-winnable |
| Theorem 5.8 (`thm: 1c`, `main.tex:344`) | `snakeWinnable_iff_of_vertexConnectivity_one` | `Connectivity.lean` | Full characterization of snake-winnable graphs with `κ(G) = 1` |
| Appendix Definition 5.9 (`main.tex:654`) | `headGraphVerts`, `headGraph` | `ConnectivityWin.lean` | Head graph `H^t = G[V \ S^t ∪ {s₁^t}]` |
| Appendix Observation 5.10 (`appendix: obs: complete is win`, `main.tex:666`) | `snakeWinsFrom_of_headGraph_eq_top` | `ConnectivityWin.lean` | A complete head graph guarantees a win for the snake |
| Appendix Observation 5.11 (`obs: after beta`, `main.tex:727`) | `exists_unocc_adj_tail_after_beta` | `Connectivity.lean` | After a type-`β` move, an unoccupied non-apple vertex is adjacent to the tail |
| Appendix Lemma 5.12 (`lemma: not comp after beta`, `main.tex:735`) | `headGraph_ne_top_after_beta` | `Connectivity.lean` | On a non-Hamiltonian graph, the head graph is never complete after a type-`β` move |
| Appendix Corollary 5.13 (`cor: not comp after beta alpha`, `main.tex:742`) | `headGraph_ne_top_after_beta_alpha` | `Connectivity.lean` | On a non-Hamiltonian graph, the head graph is never complete after a type-`β` then type-`α` move |
| Appendix Definition 5.14 (`main.tex:750`) | `circumference`, `length_le_circumference_of_isCycle` | `Connectivity.lean` | Graph circumference `circ(G)` (longest simple cycle length) |
| Appendix Lemma 5.15 (`lemma: longer than circ`, `main.tex:754`) | `exists_losing_apple_of_length_gt_circumference` | `Connectivity.lean` | Length `> circ(G)` with an incomplete head graph loses |

## Upstream Reuse

The formalization directly reuses canonical upstream definitions and theorems rather than duplicating them:

- **Mathlib**: `SimpleGraph`, `SimpleGraph.Walk`, `SimpleGraph.IsHamiltonian`, `SimpleGraph.IsBipartite`, `SimpleGraph.girth`, `SimpleGraph.egirth`, `SimpleGraph.ConnectedComponent`.
- **TauCeti**: `TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity` (`SimpleGraph.vertexConnectivity`, `SimpleGraph.IsCutVertex`).
- **CslibFrontier**: `Cslib.Complexity.ThreeSAT`, `Cslib.Complexity.ThreeSAT_npHard`, `Cslib.Complexity.NPHard`, `Cslib.Complexity.PolyTimeReducible`, `Cslib.Complexity.ComputableInPolyTime`, `Cslib.Complexity.PlanarThreeSATThree`, `Cslib.Complexity.SAT.Planar.PairedCompile`, `Cslib.Complexity.SAT.Incidence`, and `Cslib.Orthogonal.*`.

## Module Structure

- `Game.lean` — Core game model (Section 2 & Appendix A), loop-free equivalence, basic observations, and finite non-vacuity witnesses (`snakeWinnable_completeGraph_fin3`, `not_snakeWinnable_path3`).
- `OddBipartite.lean` — Grid graphs, spanning theta subgraphs, Lemma 3.4, Theorem 3.5, Corollary 3.6, and the `3 × 3` grid witness (`snakeWinnable_rectGridGraph_3_3`).
- `GirthCycle.lean`, `GirthTight.lean`, `GirthNoCycle.lean`, `Girth.lean` — Girth excursion bounds, uniqueness of surviving moves without a containing cycle, Theorem 4.9, and the 23-vertex girth-6 tightness example (`exists_nonHamiltonian_girth_six_snakeWinnable`).
- `ConnectivityWin.lean`, `Connectivity.lean` — Vertex-connectivity 1 winning strategy, head graph, circumference, Theorem 5.8, and the 5-vertex bowtie witness (`bowtieGraph_witness`).
- `GridInstance.lean`, `SnakeHardness.lean` — Polynomial-time encoding of grid graph instances (`GridHamCycle`, `GridSnake`, `UnitGridHamCycle`) and the gadget reduction `polyTimeReducible_GridHamCycle_GridSnake` (Theorem 3.7).
- `GridHamCyclic.lean`, `GridHamIPS.lean` — Cyclic Hamiltonian cycle characterization and the Itai–Papadimitriou–Szwarcfiter (1982) parity-preserving 9× subdivision reduction `polyTimeReducible_UnitGridHamCycle_GridHamCycle` from degree-`≤ 3` planar unit grid graphs to induced grid graphs.
- `GridHamTiles.lean`, `GridHamSplice.lean`, `GridHamPlanar.lean`, `GridHamCompile.lean`, `GridHamGeom.lean`, `GridHamWellFormed.lean`, `GridHamClassify.lean` — `24 × 24` planar macrocell library, BFS spanning-tree and planar-3SAT compilation (`toUnitGrid`), polynomial-time computability (`computableInPolyTime_toUnitGrid`), well-formedness (`toUnitGrid_wellFormed`), and global edge classification (`toUnitGrid_vertex_edge_classify`, `toUnitGrid_route_edge_classify`).
- `GridHamForwardBase.lean`, `GridHamForwardPaths.lean`, `GridHamForwardLocal.lean`, `GridHamForwardDisj.lean`, `GridHamForward.lean` — Forward soundness `toUnitGrid_mem_of_mem` (`ThreeSAT → UnitGridHamCycle`) via local cycle splicing along `bfsSpanningTree`.
- `GridHamBackLocal.lean`, `GridHamBackCorridor.lean`, `GridHamMain.lean` — Backward soundness `mem_of_toUnitGrid_mem`, `polyTimeReducible_ThreeSAT_UnitGridHamCycle`, `GridHamCycle_npHard`, `GridSnake_npHard` (Theorem 3.7), and non-vacuity witnesses (`square2x2_mem_GridHamCycle`, `toGridSnake_square2x2_mem_GridSnake`).
