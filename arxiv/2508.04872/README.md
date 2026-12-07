# Formalization of *A Refutation of Elmasry's $\tilde{O}(m \sqrt{n})$-Time Algorithm for Single-Source Shortest Paths* (`arXiv:2508.04872`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package contains a complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Sunny Atalig and Marek Chrobak, *"A Refutation of Elmasry's $\tilde{O}(m \sqrt{n})$-Time Algorithm for Single-Source Shortest Paths"* (`arXiv:2508.04872`). Every definition and mathematical claim across Sections 1–4 of the paper is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Refutation of Elmasry's $\tilde{O}(m \sqrt{n})$-Time Algorithm for Single-Source Shortest Paths*
- **Author(s)**: Sunny Atalig, Marek Chrobak
- **Copyright**: Copyright © 2025 Sunny Atalig, Marek Chrobak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.04872 (`arXiv:2508.04872v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- [`Papers/arxiv_2508_04872.lean`](Papers/arxiv_2508_04872/) — root module re-exporting all five submodules.
- [`Papers/arxiv_2508_04872/Defs.lean`](Papers/arxiv_2508_04872/Defs.lean) — `WeightedDigraph`, `Walk` (via `TauCeti.ArrowWalk`), potential reweighting (`reweight`, `reweightReal`), Johnson/set-distance potentials, nbp-walks (`IsNbp`), Elmasry's potentials (`negPotential` / `elmasryPotential`), iterated reweighting (`elmasryStep` / `elmasryIter`), snakes (`IsSnake`), and induced-subgraph invariance (Section 1).
- [`Papers/arxiv_2508_04872/GrowingSnakes.lean`](Papers/arxiv_2508_04872/GrowingSnakes.lean) — 14-vertex, 16-edge DAG counterexample `lemma6Graph` refuting Elmasry's Growing Snakes Lemma (Section 2), plus the general structural decomposition of realizing nbp-walks for unneutralized edges (Section 3).
- [`Papers/arxiv_2508_04872/DagLowerBound.lean`](Papers/arxiv_2508_04872/DagLowerBound.lean) — weighted DAG family `dagGraph n` ($G_n$) with $4n + 2$ vertices and $6n$ edges requiring exactly $n$ iterations of Elmasry's algorithm (Section 3).
- [`Papers/arxiv_2508_04872/PathUpperBound.lean`](Papers/arxiv_2508_04872/PathUpperBound.lean) — directed path model `pathDigraph`, exact left-to-right state-machine transition `pathStep`, zero-weight invariance (`removeZeros`), sign contraction (`contract`), neg-segment halving, and the $\lfloor \log_2 m \rfloor + 1$ ($O(\log m)$) upper bound (Section 4.1).
- [`Papers/arxiv_2508_04872/PathLowerBound.lean`](Papers/arxiv_2508_04872/PathLowerBound.lean) — recursive alternating path family `lowerBoundPath s` of length $2^s$ requiring exactly $s$ iterations, and the $\lfloor \log_2 m \rfloor$ ($\Omega(\log m)$) lower bound for all path lengths $m \ge 2$ (Section 4.2).

## Formalized Results

All declarations live in `namespace Papers.arxiv_2508_04872`.

| Paper Section & Location | Mathematical Claim | Lean 4 Declaration |
| --- | --- | --- |
| §1 (`main.tex:444-447`) | Potential reweighting telescopes along walks and preserves path-length differences | `WeightedDigraph.walkWeight_reweight`, `WeightedDigraph.walkWeight_reweight_sub`, `WeightedDigraph.walkWeight_reweightReal`, `WeightedDigraph.walkWeight_reweightReal_sub` |
| §1 (`main.tex:462-466`) | Set-distance and Johnson potentials neutralize all edges when no negative cycles exist | `WeightedDigraph.isNeutralizingPotential_setPotential`, `WeightedDigraph.isNeutralizingPotential_johnsonPotential` |
| §1 (`main.tex:483-500`) | Elmasry's potential `η` is valid, and factors through two phases (`η⁻` on non-positive edges, then non-negative edges) | `WeightedDigraph.isValidPotential_elmasryPotential`, `WeightedDigraph.isNbp_iff_exists_comp`, `WeightedDigraph.elmasryPotential_eq_sInf_negPotential_add_nonneg` |
| §1 (`main.tex:527-529`) | No new negative edges ("no new snake heads") are created by reweighting with `η` | `WeightedDigraph.no_new_snake_heads` |
| §1 (`main.tex:535-545`) | Characterization of inclusion-maximal snakes on acyclic digraphs | `WeightedDigraph.isSnake_iff_no_incoming_zero_outside`, `WeightedDigraph.isSnake_iff_no_incoming_zero_of_isAcyclic` |
| §2 (`main.tex:582-624`) | 14-vertex, 16-edge DAG `lemma6Graph`: exact potentials `η⁻`, `η`; all 6 initial snakes have length 2; after one step, `e → f' → g'` is still a snake of length 2 | `lemma6Graph_negPotential`, `lemma6Graph_elmasryPotential`, `lemma6Graph_snake_length_eq_two`, `lemma6Graph_six_snakes_before`, `lemma6Graph_snake_e_f'_g'_after_step`, `growing_snakes_counterexample` |
| §3 (`main.tex:651-660`) | Realizing nbp-walk of an unneutralized negative edge decomposes as `x ⇝ y → z ⇝ p → q ⇝ u` (`ℓ(y,z) < 0`, `ℓ(p,q) > 0`, zero-weight `x ⇝ y` and `q ⇝ u`, nbp `z ⇝ p`), with zero reduced weight along any non-negative suffix | `unneutralized_edge_nbp_decomp`, `unneutralized_edge_zero_suffix` |
| §3 (`main.tex:683-819`) | DAG family `G_n` (`dagGraph n`): `4n + 2` vertices, `6n` edges, acyclic, closed-form `η⁻` and `η`, block-0 neutralization, vertical flip on blocks `1 ≤ i < n`, isomorphism to `G_{n-1}`, exact `n` iterations (`Ω(|V|)`) | `dagGraph_card_vertices`, `dagGraph_card_edges`, `dagGraph_isAcyclic`, `dagGraph_negPotential`, `dagGraph_elmasryPotential`, `dagGraph_elmasryStep_block0`, `dagGraph_elmasryStep_flip`, `dagGraph_step_induce_iso`, `dagGraph_elmasry_iterations`, `dag_linear_lower_bound` |
| §4.1 (`main.tex:835-922`) | Directed path state-machine equivalence, zero-weight invariance, sign contraction commutation, neg-segment halving, and `Nat.log 2 P.length + 1` (`O(log m)`) upper bound | `pathDigraph_elmasryStep_iso`, `pathDigraph_elmasryIter_iso`, `pathStep_zero_invariance`, `contract_pathStep`, `pathStepFrom_alt_pair`, `pathStepFrom_negSegment_single`, `negCount_contract_pathStep_le`, `pathDigraph_elmasry_upper_bound` |
| §4.2 (`main.tex:926-960`) | Recursive alternating path `lowerBoundPath s` of length `2^s` requires exactly `s` iterations; for every `m ≥ 2`, there exists an `m`-edge path requiring exactly `Nat.log 2 m` (`Ω(log m)`) iterations | `pathStep_expandPath`, `pathDigraph_lowerBoundPath_iterations`, `exists_path_elmasry_log_lower_bound` |

## Upstream Foundations

- `Mathlib.Combinatorics.Digraph.Basic` (`Digraph`)
- `Mathlib.Combinatorics.Quiver.Path.Weight` (`Quiver.Path.addWeight`)
- `Mathlib.Order.Int.ConditionallyCompleteOrder` (`Int.csInf_mem`, `Int.le_csInf`)
- `TauCeti.Combinatorics.Digraph.ArrowWalk` (`Digraph.AdjHom`, `Digraph.induce`)
- `TauCeti.Combinatorics.Network.Walk` (`TauCeti.ArrowWalk`, `IsPath`, `arrows`)

## Formalization Notes

Three minor statements in `main.tex` (`arXiv:2508.04872`) require mild qualification when stated with full precision; none affects any main theorem of the paper. Each is accompanied by a compiling counterexample witness and sharp repair theorem in this formalization:

1. **Zero reduced weight along realizing nbp-walks (`main.tex:659-660`, `arXiv:2508.04872`)**: The text states that under the decomposition `x ⇝ y → z ⇝ p → q ⇝ u` of a realizing nbp-walk `P` for `η(u)`, all edges along `P` attain zero reduced weight. As noted a few lines later (`main.tex:668`), earlier edges before the last negative edge need not attain zero reduced weight: `Papers.arxiv_2508_04872.not_all_edges_zero_on_realizing_nbp` shows on `lemma6Graph` that for the unneutralized edge `f' → g'` and realizing nbp-walk `a' → b' → c' → d → e → f'` of `η(f') = -14`, edges `c' → d` and `d → e` have reduced weights `3 ≠ 0` and `-3 ≠ 0`. The sharp true property is proved in `Papers.arxiv_2508_04872.unneutralized_edge_zero_suffix`: every edge on any non-negative suffix `P₂` of `P` (in particular from the last negative edge onward, including `p → q` and `q ⇝ u`) attains reduced weight `0`.

2. **Exponent in block-0 reduced weights of `G_n` (`main.tex:764`, `arXiv:2508.04872`)**: The displayed formulas for the first block `i = 0` give `ℓ_η(y_1, x_2) = 3^n` and `ℓ_η(y_1, y_2) = 2 · 3^n`. Computing from the potentials `η(y_1) = (3^n - 3^{n+1})/2`, `η(x_2) = (3^{n-1} - 3^{n+1})/2`, and `η(y_2) = (-3^{n-1} - 3^{n+1})/2` yields `ℓ_η(y_1, x_2) = 3^{n-1}` and `ℓ_η(y_1, y_2) = 2 · 3^{n-1}` (for instance, at `n = 1` the values are `1` and `2`, not `3` and `6`, witnessed by `Papers.arxiv_2508_04872.dagGraph_block0_reduced_weight_ne_pow_n`). The exact formulas are proved in `Papers.arxiv_2508_04872.dagGraph_elmasryStep_block0`; both edges remain strictly positive and the induction for `G_n` is completely unaffected.

3. **Entry-potential condition in the informal path-block intuition (`main.tex:858-861`, `arXiv:2508.04872`)**: In the informal motivation for Section 4.1, the bullet for `ℓ_{i,j} ≥ 0` states that all reduced weights between `v_i` and `v_q` become `0` and that the reduced `v_i`-to-`v_j` path length remains `ℓ_{i,j}`. This holds when the entry potential satisfies `η(v_i) = 0` (such as at the start of a neg-segment in the formal proof at `main.tex:886-921`), whereas on an interior block with `η(v_i) < 0` the first edge `v_i → v_{i+1}` receives reduced weight `η(v_i) < 0` and the reduced `v_i`-to-`v_j` sum is `ℓ_{i,j} + η(v_i)`. This is witnessed on `P = [-5, 1, -2, 3, -1]` by `Papers.arxiv_2508_04872.path_block_counterexample_nonzero_entry` (`η(v_2) = -4`, reduced weight of `v_2 → v_3` is `-4`, reduced sum is `-3 ≠ 1`), and the sharp identity for arbitrary entry state `(0, c)` is proved in `Papers.arxiv_2508_04872.pathStepFrom_block_exact`.

*Note on source figures*: The three PDF figure files referenced by `main.tex` (`counterexample_lemma6.drawio.pdf`, `edge_weights_in_Gn.drawio.pdf`, `graph_G3.drawio.pdf`) are not included in the staged TeX directory; all vertex sets, edges, and integer weights of `lemma6Graph` and `dagGraph n` are uniquely determined by the prose and displayed equations in `main.tex:599-623`, `main.tex:639-640`, and `main.tex:684-693`.
