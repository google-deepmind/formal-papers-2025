# Monitoring Graph Edges via Shortest Paths: Computational Complexity and Approximation Algorithms

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Giordano Colli, *Monitoring graph edges via shortest paths: computational complexity and approximation algorithms* (`arXiv:2506.12021`), covering every compiled definition, lemma, theorem, corollary, and algorithm in `main.tex` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Monitoring graph edges via shortest paths: computational complexity and approximation algorithms*
- **Author(s)**: Giordano Colli
- **Copyright**: Copyright © 2025 Giordano Colli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.12021 (`arXiv:2506.12021v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture hypotheses (not kernel axioms):**
  - `P ≠ NP` (`Cslib.Complexity.P enc ≠ Cslib.Complexity.NP enc`) on **Corollary 5.3.1** (`Papers.arxiv_2506_12021.megSet_no_approx_of_P_ne_NP`, `Papers.arxiv_2506_12021.megSet_apxHard`) and **Corollary 5.3.2** (`Papers.arxiv_2506_12021.megSet_no_two_sub_delta_approx_of_ugc`).
  - `Cslib.Complexity.UniqueGamesConjecture` on `Papers.arxiv_2506_12021.khotRegev_gapVertexCover_npHard` and **Corollary 5.3.2** (`Papers.arxiv_2506_12021.megSet_no_two_sub_delta_approx_of_ugc`).

## Shared Library Foundations

General graph-theoretic definitions and structural lemmas for monitoring edge-geodetic (MEG) sets are placed in the reusable **PaperLib** module:

- `PaperLib/Combinatorics/SimpleGraph/MonitoringEdgeGeodetic.lean` (`namespace PaperLib`): defines `SimpleGraph.MonitorsEdge`, `SimpleGraph.IsMonitoringEdgeGeodeticSet`, and `SimpleGraph.monitoringEdgeGeodeticNum` on arbitrary `SimpleGraph V`, with isomorphism invariance, shortest-path and edge-deletion characterizations, and leaf / leaf-neighbor structural theorems (`IsMonitoringEdgeGeodeticSet.mem_of_degree_eq_one`, `IsMonitoringEdgeGeodeticSet.diff_singleton_of_adj_leaf`, `IsMonitoringEdgeGeodeticSet.diff_finset_of_forall_adj_leaf`).

All complexity-theoretic reductions, optimization problems, and PCP/hardness infrastructure build directly on canonical `Mathlib`, `Cslib`, and `CslibFrontier` carriers (`SimpleGraph`, `Cslib.Complexity.Graph`, `Cslib.Complexity.OptProblem`, `Cslib.Complexity.VertexCover`, `Cslib.Complexity.GapVertexCover`, `Cslib.Complexity.UniqueGamesConjecture`, `Cslib.Complexity.SetSystem`, `Cslib.RotationMap.arithmeticExpander`).

## Theorem Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2506_12021.*`) | Module |
| :--- | :--- | :--- |
| Definition 3.1 (`main.tex:114`) — Edge monitoring | `MonitorsEdge` (re-export of `PaperLib.SimpleGraph.MonitorsEdge`) | `Defs.lean` |
| Definition 3.2 (`main.tex:118`) — MEG-set & MEG-number | `IsMEGSet`, `megNum` | `Defs.lean` |
| Definition 3.3 (`main.tex:122`) — MEG-set decision problem | `MEGSetInstance`, `MEGSet`, `ConnectedMEGSet` | `Defs.lean` |
| Definition 3.4 (`main.tex:126`) — MEG-set optimization problem | `minMEGSet`, `GapMEGSet`, `IsAPXHard` | `Defs.lean` |
| Lemma 4.1 (`\label{leafLemma}`, `main.tex:136`) — Leaf Lemma | `leafLemma` | `Verifier.lean` |
| Lemma 4.2 (`\label{superiorLeafLemma}`, `main.tex:161`) | `superiorLeafLemma` | `Verifier.lean` |
| Section 4.1 (`\label{construction}`, `main.tex:180`) | `megGadget`, `addUniversal` | `Gadget.lean` |
| Lemma 4.3 (`\label{vertexCoverToMeg}`, `main.tex:241`) | `vertexCoverToMeg` | `Gadget.lean` |
| Lemma 4.4 (`\label{megToVertexCover}`, `main.tex:260`) | `megToVertexCover` | `Gadget.lean` |
| Algorithm `MEG-check` (`main.tex:284`) | `megCheck`, `megCheck_eq_true_iff`, `computableInPolyTime_megCheck` | `Verifier.lean` |
| Theorem 4.5 (`\label{MegNPComplete}`, `main.tex:274`) | `MEGSet_npComplete`, `ConnectedMEGSet_npComplete` | `NPCompleteness.lean` |
| Section 5 (`\label{replication construction}`, `main.tex:343`) | `replicatedMegGadget`, `encodeReplicatedMegGraph` | `Gadget.lean`, `EncodedGadget.lean` |
| Lemma 5.1 (`\label{VertexCovertToMegReplicated}`, `main.tex:409`) | `vertexCoverToMegReplicated` | `Gadget.lean` |
| Lemma 5.2 (`\label{MegToVertexCoverReplicated}`, `main.tex:419`) | `megToVertexCoverReplicated`, `extractBestCopy_isCover_and_bound` | `Gadget.lean`, `EncodedGadget.lean` |
| Algorithm `Apx-VC` (`main.tex:432`) & Theorem 5.3 (`main.tex:427`) | `apxVC`, `computableInPolyTime_apxVC`, `exists_vc_approx_of_meg_approx` | `Inapproximability.lean` |
| Corollary 5.3.1 (`main.tex:491`) — `APX`-hardness of MEG-set | `megSet_no_approx_of_P_ne_NP`, `megSet_apxHard` | `Inapproximability.lean` |
| Corollary 5.3.2 (`main.tex:495`) — UGC `(2 - δ)`-inapproximability | `khotRegev_gapVertexCover_npHard`, `megSet_no_two_sub_delta_approx_of_ugc` | `KhotRegev.lean` |
| Algorithm `MEG-apx` (`main.tex:502`) & Theorem 6.1 (`\label{minimizationGraph}`, `main.tex:532`) | `greedySetCover`, `megSetSystem`, `megApx`, `computableInPolyTime_megApx`, `megApx_feasible`, `megApx_card_bound`, `megApx_isApprox` | `Approximation.lean` |

## Module Structure

- `Papers/arxiv_2506_12021.lean` — root umbrella exporting all submodules.
- `Papers/arxiv_2506_12021/Defs.lean` — problem definitions, optimization instances, and non-vacuity witness `pathThreeGraph_nonvacuity`.
- `Papers/arxiv_2506_12021/Verifier.lean` — Lemmas 4.1–4.2, BFS-based polynomial-time verifier `megCheck`, and `NP` membership.
- `Papers/arxiv_2506_12021/Gadget.lean` — diameter-2 universal-vertex construction `addUniversal` and replicated MEG-set gadgets (Lemmas 4.3, 4.4, 5.1, 5.2).
- `Papers/arxiv_2506_12021/EncodedGadget.lean` — polynomial-time Turing-machine encodings of `addUniversalGraph`, `stripUniversal`, `encodeReplicatedMegGraph`, and `extractBestCopy`.
- `Papers/arxiv_2506_12021/NPCompleteness.lean` — polynomial-time Karp reduction from `VertexCover` and Theorem 4.5 (`NP`-completeness of `MEGSet` and `ConnectedMEGSet`).
- `Papers/arxiv_2506_12021/Inapproximability.lean` — Algorithm `Apx-VC`, Theorem 5.3, and Corollary 5.3.1 (using `Cslib.Complexity.GapVertexCover_npHard`).
- `Papers/arxiv_2506_12021/Approximation.lean` — executable polynomial-time greedy Set Cover `greedySetCover`, Algorithm `MEG-apx`, and Theorem 6.1 (`|megApx G| ≤ 2 * √(|V(G)| * ln |V(G)|) * OPT_MEG(G)`).
- `Papers/arxiv_2506_12021/BiasedInvariance.lean` — generalized Bonami lemma (without requiring zero third moment) and `C³`/Lipschitz invariance principle for low-influence multilinear polynomials.
- `Papers/arxiv_2506_12021/IntersectingDictatorship.lean` — `p`-biased Boolean Fourier basis, `p`-biased noise operator, reverse hypercontractivity, and the dimension-free intersecting-family influential-coordinate theorem.
- `Papers/arxiv_2506_12021/UniqueGamesLoops.lean` — polynomial-time self-loop partitioning, exact self-loop solver `bestLoopSat`, and factor-2 loop-dropping bounds.
- `Papers/arxiv_2506_12021/UniqueGamesRegularize.lean` — half-edge cloud expander-product bi-regularization of loopless Unique Games using `Cslib.RotationMap.arithmeticExpander`.
- `Papers/arxiv_2506_12021/KhotRegev.lean` — full Khot–Regev `(2 - δ)` Vertex Cover hardness reduction from `UniqueGamesConjecture` and Corollary 5.3.2.
