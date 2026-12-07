# Formalization of *New Parallel and Streaming Algorithms for Directed Densest Subgraph*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of all mathematical definitions,
algorithms, lemmas, theorems, results, and remarks in *New Parallel and Streaming Algorithms for
Directed Densest Subgraph* (`arXiv:2509.21729`), proved unconditionally under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *New Parallel and Streaming Algorithms for Directed Densest Subgraph*
- **Author(s)**: Slobodan Mitrović, Theodore Pan, Mahdi Qaempanah, Mohammad Amin Raeisi
- **Copyright**: Copyright © 2025 Slobodan Mitrović, Theodore Pan, Mahdi Qaempanah, Mohammad Amin Raeisi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.21729 (`arXiv:2509.21729v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

All declarations live in `namespace Papers.arxiv_2509_21729` and are re-exported by
`Papers/arxiv_2509_21729.lean`.

| Paper reference (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Section 2 Preliminaries (`main.tex:362-389`) | `edgesBetween`, `degLeft`, `degRight`, `density`, `ratio`, `IsDensestSubgraph`, `IsApproxDensestSubgraph`, `toBipartiteSimpleGraph`, `exists_isDensestSubgraph` | `Defs.lean` |
| Lemma 3.1 (`\label{lemma:existence}`, `main.tex:418-420`) | `lemma_existence_self`, `lemma_existence` | `BaseAlgorithm.lean` |
| Lemma 3.2 (`\label{lemma:approximation}`, `main.tex:434-436`) | `lemma_approximation` | `BaseAlgorithm.lean` |
| Algorithm 1 (`\label{alg:base}`, `main.tex:472-498`) | `algBase` | `BaseAlgorithm.lean` |
| Lemma 3.3 (`main.tex:513-515`) | `lemma_base_iterations` | `BaseAlgorithm.lean` |
| Theorem 3.4 (`\label{theorem:approx}`, `main.tex:520-522`) | `theorem_approx` | `BaseAlgorithm.lean` |
| Lemma 4.1 (`\label{lemma:sample}`, `main.tex:668-671`) | `lemma_sample` | `Sampling.lean` |
| Algorithm 2 (`\label{alg:mpc}`, `main.tex:581-630`) | `algMPC`, `algMPCWithAlpha`, `algMPCLiteral`, `algMPCIterPhases`, `mpcBinarySearch` | `MPCAlgorithm.lean`, `MPCPhases.lean`, `MPCBinarySearch.lean` |
| Lemma 4.2 (`\label{lemma:mpc-converge}`, `main.tex:699-712`) | `lemma_mpc_converge`, `lemma_mpc_converge_gen`, `lemma_mpc_converge_literal` | `MPCAlgorithm.lean` |
| Theorem 4.3 (`\label{theorem:mpc}`, `main.tex:750-753`) | `theorem_mpc` | `MPCTheorem.lean` |
| Result 1 (`\label{result1}`, `main.tex:334-336`) | `result_mpc` | `MPCTheorem.lean` |
| Algorithm 3 (`\label{alg:stream}`, `main.tex:790-831`) | `algStreamStep`, `algStreamExec`, `algStreamPost`, `semiStreamingAlg` | `StreamingBase.lean`, `Streaming.lean` |
| Lemma 5.1 (`\label{lemma:stream-nonempty}`, `main.tex:854-857`) | `lemma_stream_nonempty`, `lemma_stream_nonempty_of_pair` | `StreamingBase.lean` |
| Theorem 5.2 (`\label{theorem:semi-streaming}`, `main.tex:884-887`) | `semiStreamingAlg_spaceLE`, `theorem_semi_streaming` | `Streaming.lean` |
| Result 2 (`\label{result2}`, `main.tex:342-344`) | `result_semi_streaming` | `Streaming.lean` |
| Section 5 Undirected Remark (`main.tex:912-915`) | `undirectedSemiStreamingAlg`, `undirectedSemiStreamingAlg_spaceLE`, `theorem_semi_streaming_undirected` | `Streaming.lean` |

## Formalization Notes

All headline results of `arXiv:2509.21729` (Theorem 3.4, Lemma 4.1, Theorem 4.3, Result 1,
Theorem 5.2, Result 2, and the Section 5 undirected specialization) hold as stated and are proved in
full. Four localized edge-case or typographical nuances in intermediate statements and pseudocode
were clarified during formalization; each is accompanied by a compiling counterexample theorem
under standard Lean axioms together with the sharp repaired statement used downstream:

1. **Lemma 4.2 small-`n` threshold and proof-step factor (`main.tex:699-712, 736-743`, `arXiv:2509.21729`)**:
   The proof of Lemma 4.2 uses the asymptotic inequality `4 / ε ≤ γ` where
   `γ = (1 + ε)^(√(δ log_{1+ε} n) / 8)` (`main.tex:739`), which is implicit in the statement of
   Lemma 4.2 (`main.tex:699-712`). Without this threshold, small instances can have `t = 0` peeling
   steps while `γ > 1`, so neither the `2(1+ε)^6`-approximation nor the `γ`-factor size reduction
   holds; this is witnessed by `Papers.arxiv_2509_21729.lemma_mpc_converge_small_n_counterexample`
   in `MPCPhases.lean` (`V = Fin 32`, `ε = 1/2`, `δ = 1/100`). Additionally, in the proof
   (`main.tex:736, 738, 743`), the factor `(1 + ε) f_i` written for the frozen-vertex bound is
   sharpened to `((1 + ε) / ε) f_i`, which matches the early-termination condition on Line 17/20.
   `lemma_mpc_converge` proves the complete Lemma 4.2 conclusion under `4 / ε ≤ mpcGamma n ε δ`.
2. **Algorithm 2 freezing parameter `α` and `D`-grid lower endpoint (`main.tex:586, 732, 734, 758, 769`, `arXiv:2509.21729`)**:
   Line 1 of Algorithm 2 (`main.tex:586`) prints `α = (1 + ε)^√(log_{1+ε} n)` without `δ` under
   the square root, whereas the convergence and memory analyses (`main.tex:732, 734, 769`) use
   `α = (1 + ε)^√(δ log_{1+ε} n)` so that `α^t ≤ n^(δ/2)` fits in `O(n^δ)` machine memory. With
   the literal unscaled `α`, `α^t` exceeds `n^δ` asymptotically for `δ < 1/4`, witnessed by
   `Papers.arxiv_2509_21729.algMPC_literal_alpha_neighborhood_exceeds_mem` in `MPCPhases.lean`.
   In addition, when the optimal density is `ρ(S*, T*) = 1`, covering
   `ρ(S*, T*) / (1 + ε)^3 ≤ D ≤ ρ(S*, T*) / (1 + ε)^2` (`main.tex:776`) uses the grid lower
   endpoint `(1 + ε)^(-3)` rather than `1` (`main.tex:758`). Both `lemma_mpc_converge` (repaired
   `α`) and `lemma_mpc_converge_literal` (literal `α`) are formalized, and `theorem_mpc` implements
   the sublinear MPC protocol using the repaired `α` and adaptive binary search over the `D`-grid
   (`O(√(log n) · (log log n)²)` rounds, `O(n^δ)` memory per machine, and `O(n^(1 + δ) + m)` total
   memory).
3. **Lemma 5.1 threshold floor (`main.tex:854-857`, `arXiv:2509.21729`)**:
   In Algorithm 3 (`main.tex:804-815`), each arriving edge increases a vertex's level by at most
   `1`, and a promotion requires tracked degree at least `k_S` (or `k_T`). When `0 < k_S < 1` or
   `0 < k_T < 1`, the edge-count bound in the proof uses `k_S` rather than `⌈k_S⌉ = 1`, allowing a
   single-edge graph to leave higher levels `S_i` and `T_i` empty even when `D` satisfies the
   density hypothesis; this is witnessed by
   `Papers.arxiv_2509_21729.lemma_stream_nonempty_small_k_counterexample` in `StreamingNotes.lean`
   (`V = Fin 2`, single edge `(0, 0)`, `ε = 1`, `D = 1/32`, `z = 1`, `i = 2`).
   `lemma_stream_nonempty` proves Lemma 5.1 under `1 ≤ D / (2 * z)` and `1 ≤ D * z / 2`, while
   `theorem_semi_streaming` handles smaller optimal thresholds via deterministic star-degree
   trackers (`StreamingComponents.lean`) in `O(n log^2 n)` words.
4. **Algorithm 3 post-processing index (`main.tex:818-825`, `arXiv:2509.21729`)**:
   Lines 25–30 of Algorithm 3 (`main.tex:818-825`) return `(S_i, T_i)` when the level-size ratio
   stops shrinking (rather than `(S_{i-1}, T_{i-1})`), which can return a nonempty zero-density
   pair even on a graph containing edges; this is witnessed by
   `Papers.arxiv_2509_21729.algStream_literal_zero_density_counterexample` in `StreamingNotes.lean`
   (`V = Fin 16`, `ε = 1`, `D = 8`, `z = 2`). Returning `(S_{i-1}, T_{i-1})` (`algStreamPost` in
   `StreamingBase.lean`) preserves nonemptiness and guarantees the `D / (2 (1 + ε))` density lower
   bound (`algStreamPost_density_ge`).

## Modules

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Directed subgraph density, ratio, `(IsApprox)DensestSubgraph`, bipartite view |
| `BaseAlgorithm.lean` | Section 3: Lemmas 3.1–3.3, Algorithm 1, Theorem 3.4 (`theorem_approx`) |
| `Sampling.lean` | Section 4.2: independent edge sampling PMFs, Chernoff bounds, Lemma 4.1 (`lemma_sample`) |
| `MPCAlgorithm.lean` | Algorithm 2 (`algMPC`, `algMPCLiteral`) and Lemma 4.2 (`lemma_mpc_converge`) |
| `MPCPhases.lean` | Multi-phase iteration, geometric `(D, z)` grid, Counterexamples 1 & 2 |
| `MPCModel.lean` | Concrete synchronous word-level MPC model (`MPCProtocol`, `ValidOn`, `MPCEdgePartition`) |
| `MPCTree.lean` | `B`-ary tree all-reduce and prefix-sum primitive (`mpcTreeAllReduce`) |
| `MPCSegmented.lean` | Segmented broadcast and sentinel-delimited reduction primitives |
| `MPCRadixSort.lean` | Deterministic base-`B` radix sort in `O(D_key / δ)` MPC rounds |
| `MPCAggDeliver.lean` | Key-grouped monoid aggregation and direct delivery |
| `MPCLocalPeel.lean` | Local `t`-hop peeling simulator and local-global equivalence (`localPeelSim_eq_global`) |
| `MPCGraphExp.lean` | Bounded `k`-step graph exponentiation (`mpcGraphExp`) in `O(k / δ)` rounds |
| `MPCPhaseHelpers.lean` | Word-packed bitmasks, `initBallMonoid`, sort-aggregate-deliver and vertex-to-edge lookup |
| `MPCPhaseAnnotate.lean` | `PhaseMachineState`, `EdgePartitionRep`, and `mpcAnnotateMaskPair` |
| `MPCPhaseStageAB.lean` | Stages A & B: active degrees, freezing, and initial early-return check |
| `MPCPhaseStageC.lean` | Stage C: coin-driven edge sampling and initial 1-hop ball assembly |
| `MPCPhaseProtocol.lean` | Stages D & E, `mpcSinglePhase`, and `mpcIterPhases` |
| `MPCBinarySearch.lean` | Deterministic potential-pair density evaluation and `K_bs`-step adaptive binary search |
| `MPCCoinCoupling.lean` | Data-independent coin distributions and adaptive failure-probability coupling |
| `MPCAsymptotics.lean` | Asymptotic parameter thresholds (`exists_mpc_threshold`) |
| `MPCTheorem.lean` | Small-`n` exact collector, **Theorem 4.3 (`theorem_mpc`)**, **Result 1 (`result_mpc`)** |
| `StreamingBase.lean` | Algorithm 3, repaired post-processing, **Lemma 5.1 (`lemma_stream_nonempty`)** |
| `StreamingNotes.lean` | Counterexamples 3 & 4 for Lemma 5.1 and literal Algorithm 3 post-processing |
| `StreamingComponents.lean` | Space-bounded level states and deterministic star trackers |
| `Streaming.lean` | `semiStreamingAlg`, **Theorem 5.2**, **Result 2**, and Section 5 Undirected Remark |
| `Witnesses.lean` | Non-degenerate intended-domain joint non-vacuity witnesses for headline theorems |

## Upstream Libraries Used

- **Mathlib**: `Combinatorics.Digraph.Basic` (`Digraph`), `Combinatorics.SimpleGraph.Basic`
  (`SimpleGraph`), `Probability.ProbabilityMassFunction` (`PMF`), `Analysis.SpecialFunctions.Log`,
  and `Analysis.SpecialFunctions.Pow.Asymptotics`.
- **CSLib**: `Cslib.Streaming.Algorithm`, `Cslib.Streaming.Randomized`, and
  `Cslib.Probability.PMF`.
- **cslib-frontier**: `CslibFrontier.Probability.PMF.Event` and
  `CslibFrontier.Probability.Chernoff`.
