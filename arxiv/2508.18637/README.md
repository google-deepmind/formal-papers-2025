# Hypergraph Splitting-Off via Element-Connectivity Preserving Reductions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *Hypergraph Splitting-Off via Element-Connectivity Preserving Reductions* (`arXiv:2508.18637`) by Karthekeyan Chandrasekaran, Chandra Chekuri, and Shubhang Kulkarni. All results are proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Hypergraph Splitting-Off via Element-Connectivity Preserving Reductions*
- **Author(s)**: Karthekeyan Chandrasekaran, Chandra Chekuri, Shubhang Kulkarni
- **Copyright**: Copyright © 2025 Karthekeyan Chandrasekaran, Chandra Chekuri, Shubhang Kulkarni (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.18637 (`arXiv:2508.18637v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live under `namespace Papers.arxiv_2508_18637` and are exported through `Papers/arxiv_2508_18637.lean`. Upstream canonical carriers are reused directly from `Mathlib` (`SimpleGraph`, `SimpleGraph.Walk`, `Sym2`), `TauCeti` (`TauCeti.Combinatorics.Network.{MixedCapacity,Acyclic,Decomposition}`), and `PaperLib` (`Combinatorics.Multigraph`, `PaperLib.Combinatorics.GraphMinor.Contraction`, `MultiHypergraph`, `MultiHypergraph.cutEdges`, `MultiHypergraph.leviGraph`).

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2508_18637/MultigraphCuts.lean` | Multigraph cuts, exact submodularity/posimodularity, bridges (`IsMgCutEdge`), local edge-connectivity (`mgLocalEdgeConn`), and `splitOffMultigraph`. |
| `Papers/arxiv_2508_18637/Mader.lean` | Self-contained cut-uncrossing proof of Mader's splitting-off theorem (**Theorem 1.1**, `mader_splitting_off`). |
| `Papers/arxiv_2508_18637/ElementConnectivity.lean` | Element-cuts (`IsElemCut`), element-connectivity (`elemConn`), biset submodularity, element-disjoint paths, and mixed-capacity flow equivalence (**Lemma 1.1**). |
| `Papers/arxiv_2508_18637/Reduction.lean` | Single-edge deletion/contraction, Chekuri–Korula reduction (**Theorem 1.2**, `chekuri_korula_reduction`), reduction sequences, backward deletion preservation (**Lemma 1.2**), and non-terminal independent minors (**Remark 1.1**). |
| `Papers/arxiv_2508_18637/HypergraphConnectivity.lean` | Hyperedge-connectivity (`hyperedgeConn`), Levi-graph bridge, hyperedge-disjoint paths (**Lemma 1.3**), and `h`-splitting-off operations (**Definition 1.1**). |
| `Papers/arxiv_2508_18637/LayeredGraph.lean` | Tripartite auxiliary graph `layeredGraph` and construction of stages `G₁`, `G₂`, and edge-minimal stage `G₃` (Section 2, Steps 1–4). |
| `Papers/arxiv_2508_18637/SplittingOffStage.lean` | Almost-disjointness of hyperedges merged at `a ∈ S₂` (**Claim 2.1**, `near_disjoint_of_adj_in_G3`), construction of `H*`, and connectivity preservation via `G₄` (**Lemma 2.1**, `preserve_connectivity`). |
| `Papers/arxiv_2508_18637/MainTheorem.lean` | Realization of `H*` as a complete `h`-splitting-off (**Lemma 2.2**, `isCompleteHSplittingOff_Hstar`) and hypergraph splitting-off (**Theorem 1.3**, `exists_complete_h_splitting_off`). |
| `Papers/arxiv_2508_18637/Witnesses.lean` | Concrete non-degenerate finite witnesses instantiating Theorem 1.1, Lemma 1.1, Theorem 1.2, Remark 1.1, Lemma 1.2, Lemma 1.3, and Theorem 1.3. |

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`, `arXiv:2508.18637`) | Lean Declaration (`Papers.arxiv_2508_18637`) |
| :--- | :--- |
| Theorem 1.1 (`thm:mader`, L262–270) | `mader_splitting_off` |
| Lemma 1.1 (`lem:elem-basic`, L294–299) | `hasElemDisjointPaths_iff_le_elemConn`, `elemConn_eq_max_mixedFlow` |
| Theorem 1.2 (`thm:elem-conn-preserving-reduction`, L302–309) | `chekuri_korula_reduction` |
| Remark 1.1 (L313–315) | `exists_reductionSeq_nonTerminal_independent` |
| Lemma 1.2 (`lem:deletions-later-allow-deletions-now`, L320–326) | `deletions_later_allow_deletions_now` |
| Lemma 1.3 (`lem:hyperedge-connectivity`, L334–339) | `hasHyperedgeDisjointPaths_iff_le_hyperedgeConn` |
| Definition 1.1 (`defn:splitting-off`, L345–364) | `IsMergeAlmostDisjointAt`, `IsTrimHyperedgeAt`, `HSplittingOffStep`, `IsCompleteHSplittingOff` |
| Theorem 1.3 (`thm:complete-splitting-off`, L379–382, L406–432) | `exists_complete_h_splitting_off` |
| Lemma 2.1 (`lem:preserve-connectivity`, L434–464) | `SplittingOffStageG3.preserve_connectivity` |
| Lemma 2.2 (`lem:h-splitting-off`, L466–499) | `SplittingOffStageG3.isCompleteHSplittingOff_Hstar` |
| Claim 2.1 (`claim:near-disjoint`, L501–517) | `SplittingOffStageG3.near_disjoint_of_adj_in_G3` |
