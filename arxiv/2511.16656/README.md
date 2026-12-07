# The Multicolour Size Ramsey Number of a Path

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Csongor Beke, Anqi Li, and Julian Sahasrabudhe, *"The multicolour size Ramsey number of a path"* (`arXiv:2511.16656v2`).

## Source & Attribution

- **Title**: *The multicolour size Ramsey number of a path*
- **Author(s)**: Csongor Beke, Anqi Li, Julian Sahasrabudhe
- **Copyright**: Copyright © 2026 Csongor Beke, Anqi Li, Julian Sahasrabudhe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.16656 (`arXiv:2511.16656v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

For `r ≥ 2` colours and paths `P_k` of order `k ≥ 200 log r`, the formalization proves that the multicolour size Ramsey number satisfies

$$\widehat{R}_r(P_k) = \Theta\bigl((r^2 \log r)\, k\bigr)$$

via `Papers.arxiv_2511_16656.theorem_main`, combining:
1. Krivelevich's `O((r^2 log r) k)` upper bound (`Papers.arxiv_2511_16656.sizeRamseyNumber_pathGraph_upper` in `UpperBound.lean`).
2. The `Ω((r^2 log r) k)` lower bound (`Papers.arxiv_2511_16656.sizeRamseyNumber_pathGraph_lower` in `MainTheorem.lean`) via iterative high-degree vertex peeling (`peelHighDeg` in `ColoringReduction.lean`), the key `P_k`-free subgraph lemma (`lemma_main` in `SubgraphLemma.lean`), bipartite random-greedy block extraction (`lemma_bipartite_finding` in `SubgraphFinding.lean`), Steel's Poissonization coupling (`fact_poisson_multinomial` in `BallsBinsPoisson.lean`), and the Lambert-W approximation `W_0(q, d)` (`BallsBinsApprox.lean`, `BallsBinsBounds.lean`).

The non-vacuity witness `Papers.arxiv_2511_16656.theorem_main_nonvacuity` (`MainTheorem.lean`) explicitly instantiates the standing hypotheses at `r = 2`, `k = 139` and verifies `138 ≤ sizeRamseyNumber (fun _ : Fin 2 ↦ pathGraph 139)`.

## Formalization Notes

None.

## Module Map

- `Papers/arxiv_2511_16656.lean`: Public umbrella re-exporting all 12 submodules in `namespace Papers.arxiv_2511_16656`.
- `Papers/arxiv_2511_16656/BallsBinsBasic.lean`: Combinatorial balls-and-bins maximum bin load `maxBinLoad`, expectation `ballsBinsMax` (`M_{q,d}`), normalized expectation `ballsBinsNormalized` (`W(q, d)`), `fact_W_ez`, and monotonicity `ballsBinsNormalized_mono_right` in `d`.
- `Papers/arxiv_2511_16656/BallsBinsApprox.lean`: Lambert-W continuous approximation `ballsBinsApprox` (`W_0(q, d)` from `\eqref{eq:W_0def}`), monotonicity in both arguments (`fact_W_0_mono`), and quantitative lower bound `fact_lambda_balls_unified` (`fact:lambdaballsunified`).
- `Papers/arxiv_2511_16656/BallsBinsPoisson.lean`: Steel's Poissonization equivalence (`fact_poisson_multinomial`), tail monotonicity (`ballsBinsMax_prob_ge_mono`), Poisson coupling (`poisson_coupling_le_prob_maxBinLoad_ge`), and Chebyshev upper bound (`poisson_half_gt_le_two_div`).
- `Papers/arxiv_2511_16656/BallsBinsBounds.lean`: Lower bound on `𝔼 M_{q, d}` (`lemma_balls_unified_max`, matching `lem:ballsunifed-appendix`) and `W_0(q, d) ≤ W(q, d)` (`lemma_balls_unified`, matching `lem:ballsunified`).
- `Papers/arxiv_2511_16656/PathColoring.lean`: Spanning induced subgraphs `induceSpan`, edge differences `edgeDiff`, and `P_k`-avoidance criteria (`\eqref{eq:pk-free}` and vertex-cover path avoidance).
- `Papers/arxiv_2511_16656/UpperBound.lean`: DFS path-expansion argument (`exists_pathGraph_of_expansion`), probabilistic sparse-dense graph (`exists_sparse_dense_graph`), and Krivelevich's `O((r^2 log r) k)` upper bound (`sizeRamseyNumber_pathGraph_upper`).
- `Papers/arxiv_2511_16656/BipartiteBlocks.lean`: Bipartite cross graphs `crossGraph`, random-greedy block graphs `bipartiteBlockGraph`, `P_k`-free criterion (`not_pathGraph_isContained_bipartiteBlockGraph`), expected-edge bound (`observation_H_expected_edges`), and Chernoff concentration on `A → Fin q`.
- `Papers/arxiv_2511_16656/SubgraphFinding.lean`: Balanced bipartite cut (`exists_crossGraph_card_ge_half`), `W_0`-form expected edges (`observation_H_expected_edges_W0`), and bipartite `P_k`-free subgraph extraction (`lemma_bipartite_finding`, matching `lem:bipartite-finding`).
- `Papers/arxiv_2511_16656/SubgraphLemma.lean`: Iterative degree-peeling reduction and the key `P_k`-free subgraph lemma (`lemma_main` and `lemma_main_le`, matching `lem:main`).
- `Papers/arxiv_2511_16656/IterationBounds.lean`: Degree-parameter recursion (`claim_ci`), round-count bound (`corollary_iteration_stop`), and total deleted-vertex bound (`claim_deleted_vertices_le`).
- `Papers/arxiv_2511_16656/ColoringReduction.lean`: High-degree vertex peeling (`peelHighDeg`) and iterative `P_k`-free `r`-edge-colouring construction (`exists_edgeLabeling_no_pathGraph_of_le`).
- `Papers/arxiv_2511_16656/MainTheorem.lean`: Size Ramsey lower bound (`sizeRamseyNumber_pathGraph_lower`), main two-sided asymptotic theorem (`theorem_main`), and non-vacuity witness (`theorem_main_nonvacuity`).

### Supporting General Infrastructure

- `PaperLib/Combinatorics/Ramsey/MulticolorSizeRamsey.lean`: `SimpleGraph.IsEdgeRamsey`, `SimpleGraph.sizeRamseyNumber`, `SimpleGraph.le_sizeRamseyNumber_of_forall_card_edgeFinset`, and `SimpleGraph.sizeRamseyNumber_le_card_edgeFinset`.
- `PaperLib/Analysis/SpecialFunctions/LambertW.lean`: `Real.lambertW`, `Real.invMulLog`, and `Real.mulLog`.

## Statement Coverage

| Source Claim / Equation (`main.tex` v2) | Location | Formalized Declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| `\eqref{eq:upper}` (Krivelevich upper bound) | `main.tex:301-305` | `Papers.arxiv_2511_16656.sizeRamseyNumber_pathGraph_upper` | `UpperBound.lean` |
| `Theorem` | `main.tex:306-309` | `Papers.arxiv_2511_16656.theorem_main`, `theorem_main_nonvacuity` | `MainTheorem.lean` |
| `\eqref{eq:pk-free}` (`P_k`-free criterion) | `main.tex:337-340` | `Papers.arxiv_2511_16656.not_pathGraph_isContained_of_bipartite_card_lt_real`, `not_pathGraph_isContained_bipartiteBlockGraph` | `PathColoring.lean`, `BipartiteBlocks.lean` |
| `\eqref{eq:MW-def}` (`M_{q,d}`, `W(q,d)`) | `main.tex:361-364` | `Papers.arxiv_2511_16656.maxBinLoad`, `ballsBinsMax`, `ballsBinsNormalized` | `BallsBinsBasic.lean` |
| `\eqref{eq:W_0def}` (`W_0(q,d)`) | `main.tex:371-374` | `Papers.arxiv_2511_16656.ballsBinsApprox` | `BallsBinsApprox.lean` |
| `Lemma` | `main.tex:376-378` | `Papers.arxiv_2511_16656.lemma_balls_unified` | `BallsBinsBounds.lean` |
| `Fact` | `main.tex:383-385` | `Papers.arxiv_2511_16656.fact_W_0_mono` | `BallsBinsApprox.lean` |
| `Observation` | `main.tex:387-394` | `Papers.arxiv_2511_16656.observation_H_expected_edges`, `observation_H_expected_edges_W0` | `BipartiteBlocks.lean`, `SubgraphFinding.lean` |
| `Fact` | `main.tex:409-412` | `Papers.arxiv_2511_16656.fact_lambda_balls_unified` | `BallsBinsApprox.lean` |
| `Lemma` | `main.tex:443-448` | `Papers.arxiv_2511_16656.lemma_main`, `lemma_main_le` | `SubgraphLemma.lean` |
| `Lemma` | `main.tex:454-478` | `Papers.arxiv_2511_16656.lemma_bipartite_finding` | `SubgraphFinding.lean` |
| Lower-bound colouring construction (`\ref{sec:main-pf}`) | `main.tex:512-622` | `Papers.arxiv_2511_16656.peelHighDeg`, `exists_edgeLabeling_no_pathGraph_of_le`, `sizeRamseyNumber_pathGraph_lower` | `ColoringReduction.lean`, `MainTheorem.lean` |
| `Claim` | `main.tex:550-568` | `Papers.arxiv_2511_16656.claim_ci` | `IterationBounds.lean` |
| `Corollary` (`t ≤ r / 8`) | `main.tex:570-575` | `Papers.arxiv_2511_16656.corollary_iteration_stop` | `IterationBounds.lean` |
| `Claim` (`∑ |V_i| ≤ rk / 10`) | `main.tex:579-609` | `Papers.arxiv_2511_16656.claim_deleted_vertices_le` | `IterationBounds.lean` |
| `Fact` | `main.tex:638-643` | `Papers.arxiv_2511_16656.fact_W_ez`, `fact_W_ez_max` | `BallsBinsBasic.lean`, `BallsBinsBounds.lean` |
| `Lemma` | `main.tex:647-649` | `Papers.arxiv_2511_16656.lemma_balls_unified_max` | `BallsBinsBounds.lean` |
| Poissonization `Fact` (Steel 1953) | `main.tex:654-656` | `Papers.arxiv_2511_16656.fact_poisson_multinomial` | `BallsBinsPoisson.lean` |

## Verification Scope

Verified on a frozen `HEAD` via scoped `lake build`, `runLinter` (including axiom auditing), `module-system`, static source/hygiene checks, and independent dual-pass formalization audits against `main.tex` (`arXiv:2511.16656v2`).
