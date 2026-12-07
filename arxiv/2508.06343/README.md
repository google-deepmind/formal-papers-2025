# On Approximate MMS Allocations on Restricted Graph Classes (`arXiv:2508.06343`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Václav Blažej, Michał Dębski, Zbigniew Lonc, Marta Piecyk, and Paweł Rzążewski, *On Approximate MMS Allocations on Restricted Graph Classes* (`arXiv:2508.06343v1`). All original definitions, auxiliary lemmas, claims, main theorems, corollaries, and benchmark examples of the paper are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Source & Attribution

- **Title**: *On Approximate MMS Allocations on Restricted Graph Classes*
- **Author(s)**: Václav Blažej, Michał Dębski, Zbigniew Lonc, Marta Piecyk, Paweł Rzążewski
- **Copyright**: Copyright © 2025 Václav Blažej, Michał Dębski, Zbigniew Lonc, Marta Piecyk, Paweł Rzążewski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.06343 (`arXiv:2508.06343v1`, August 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Proof Architecture

Every original definition, lemma, claim, theorem, corollary, and benchmark example in `arXiv:2508.06343v1` (Theorems 2–4, Corollary 1, Lemmas 5–6, Claims 1–2, and the Section 2 disconnected counterexample) is formalized inside `namespace Papers.arxiv_2508_06343` and exported via `Papers/arxiv_2508_06343.lean`. Cited background Theorem 1 (Akrami and Garg's `(3 / 4 + 3 / 3836)`-MMS bound on complete graphs) is proved at the `(3 / 4)`-MMS strength invoked in Section 5 (footnote 1) rather than the full `3 / 4 + 3 / 3836` constant, and open Questions 1–2 are unformalized.

- **Canonical upstream reuse**: Complete multipartite graphs use `SimpleGraph.IsCompleteMultipartite` (`Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite`), cycles use `SimpleGraph.cycleGraph` (`Mathlib.Combinatorics.SimpleGraph.CycleGraph`), cut-vertices, blocks, and block-cut trees use `SimpleGraph.IsCutVertex`, `SimpleGraph.IsBlock`, and `SimpleGraph.blockCutGraph` (`TauCeti.Combinatorics.SimpleGraph.Connectivity.{Block, BlockCut.Basic, BlockCut.Forest}`), and split graphs use `SimpleGraph.IsSplit` and `SimpleGraph.IsSplitPartition` (`PaperLib.Combinatorics.StructuralDecomposition.Split`).
- **Complete-graph `(3 / 4)`-MMS guarantee**: Section 5 (footnote 1) invokes the existence of a `(3 / 4)`-mms-allocation on complete graphs (citing Akrami and Garg's `(3 / 4 + 3 / 3836)`-MMS bound in Theorem 1 and explicitly observing that `3 / 4` suffices). Rather than introducing an external axiom, `CompleteGraphReductions.lean` and `CompleteGraphMMS.lean` prove `exists_threeQuarters_mmsAllocation_top` unconditionally under standard Lean axioms via ordered-instance reduction, valid reductions `R₁`–`R₄`, and a piecewise-linear potential analysis of bag-filling.
- **Section 3 biconnected base case**: Both complete graphs and cycles (`m ≥ 3`) admit Hamiltonian paths (`exists_hamiltonianPath_ending_at`), so the `(1 / 2)`-mms base case for `(1 / 2)`-mms-bounded agents is proved unconditionally via greedy prefix slicing (`exists_half_mmsAllocation_of_hamiltonianPath`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2508_06343/Defs.lean` | Core definitions (`IsBundle`, `GraphPacking`, `GraphPartition`, `bundleUtility`, `pmms`, `mms`, `IsApproxPMMSAllocation`, `IsApproxMMSAllocation`, `IsMMSBounded`, `HasAtMostTypes`, `IsBlockCactus`), Equation (1), Lonc's monotonicity (Equation (2)), and hereditary/connectivity API. |
| `Papers/arxiv_2508_06343/Preliminaries.lean` | Section 2: Lemma 5, inner Claim of Lemma 6, and Lemma 6 / Algorithm 1. |
| `Papers/arxiv_2508_06343/CompleteGraphReductions.lean` | Ordered-instance reduction and valid reductions `R₁`–`R₄` on complete graphs. |
| `Papers/arxiv_2508_06343/CompleteGraphMMS.lean` | Unconditional proof of `(3 / 4)`-mms-allocation existence on complete graphs (`exists_threeQuarters_mmsAllocation_top`). |
| `Papers/arxiv_2508_06343/BlockCactusHelpers.lean` | Hamiltonian paths on cliques/cycles, greedy `(1 / 2)`-mms along Hamiltonian paths, terminal-block existence via the block-cut tree, and cut-vertex bundle separation. |
| `Papers/arxiv_2508_06343/BlockCactus.lean` | Section 3: Theorem 2 for connected block-cactus graphs. |
| `Papers/arxiv_2508_06343/CompleteMultipartite.lean` | Section 4: Theorem 3 for complete multipartite graphs with at least two parts. |
| `Papers/arxiv_2508_06343/SplitGraphs.lean` | Section 5: `splitBeta`, Claim 2, Claim 1, Theorem 4, and Corollary 1. |
| `Papers/arxiv_2508_06343/Witnesses.lean` | Section 2 disconnected `mms = 1 ≠ 2 = pmms` benchmark example and concrete non-degenerate intended-domain joint-hypothesis witnesses for Theorems 2, 3, 4, and Corollary 1. |
| `Papers/arxiv_2508_06343.lean` | Package entrypoint re-exporting all modules. |

## Paper-to-Lean Correspondence

| Paper Reference | Lean Declaration (`Papers.arxiv_2508_06343.*`) |
| :--- | :--- |
| Equation (1) (Section 2) | `mul_pmms_le_totalUtility`, `mul_mms_le_totalUtility` |
| Disconnected `mms = 1 ≠ 2 = pmms` example (Section 2) | `disconnected_mms_ne_pmms_example` |
| Lonc Prop. 1(iii) / Equation (2) (Section 2) | `pmms_le_pmms_of_le` |
| Lemma 5 (Section 2) | `exists_partition_extending_packing`, `pmms_eq_mms_of_connected`, `exists_approxMMSAllocation_iff_approxPMMSAllocation` |
| Inner Claim of Lemma 6 (Section 2) | `heavy_reduction_claim` |
| Lemma 6 & Algorithm 1 (Section 2) | `exists_approxPMMSAllocation_of_bounded`, `exists_approxPMMSAllocation_of_bounded_atMostTypes`, `exists_approxMMSAllocation_of_bounded`, `exists_approxMMSAllocation_of_bounded_atMostTypes` |
| Theorem 2 (Sections 1 & 3) | `exists_half_mmsAllocation_of_isBlockCactus` |
| Theorem 3 (Sections 1 & 4) | `exists_quarter_mmsAllocation_of_isCompleteMultipartite`, `exists_quarter_mmsAllocation_of_isCompleteMultipartite_connected` |
| Claim 2 (Section 5) | `splitBeta`, `exists_split_packings_inductive` |
| Closed form `β_{k, k} = 4 / (7·2^k - 3)` (Section 5) | `splitBeta_self` |
| Claim 1 (Section 5) | `exists_split_packings` |
| Complete-graph `(3 / 4)`-MMS (Section 5, footnote 1; strengthening used in place of Theorem 1) | `exists_threeQuarters_mmsAllocation_top` |
| Theorem 4 (Sections 1 & 5) | `exists_mmsAllocation_of_isSplit` |
| Corollary 1 (Section 5) | `exists_mmsAllocation_of_isSplit_types` |
