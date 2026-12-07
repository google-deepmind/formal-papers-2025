# The Minimum Eternal Vertex Cover Problem on a Subclass of Series-Parallel Graphs (`arXiv:2504.04897`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Tiziana Calamoneri, Federico Corò, and Giacomo Paesani,
*"The Minimum Eternal Vertex Cover Problem on a Subclass of Series-Parallel Graphs"*
(`arXiv:2504.04897`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *The Minimum Eternal Vertex Cover Problem on a Subclass of Series-Parallel Graphs*
- **Author(s)**: Tiziana Calamoneri, Federico Corò, Giacomo Paesani
- **Copyright**: \Copyright{Tiziana Calamoneri and Federico Corò and Giacomo Paesani}
- **Source**: https://arxiv.org/abs/2504.04897 (`arXiv:2504.04897v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Theorem Correspondence

Every lemma and theorem in `arXiv-submission.tex` is formalized
in `namespace Papers.arxiv_2504_04897` and re-exported by `Papers/arxiv_2504_04897.lean`:

| Source label (`.tex` line) | Statement summary | Lean declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| Background bound (Section 1) | `evc(G) ≤ 2 · vc(G)` for finite graphs (Klostermeyer–Mynhardt 2009) | `eternalVertexCoverNum_le_two_mul_vertexCoverNum` | `EternalVertexCover.lean` |
| Lemma `lem:mini` (l. 295) | For an elementary bipartite graph `G`, `evc(G) = vc(G) = \|V(G)\| / 2` (Misra–Nandi 2023; proved unconditionally) | `elementary_evc_eq_vc_eq_half_card` | `EternalVertexCover.lean` |
| Base cases `k = 1, 2` (l. 276) | Exact `evc` on `1`-melons (paths) and `2`-melons (cycles) | `pathGraph_evc_eq`, `oneMelon_evc_eq`, `cycleGraph_evc_eq_vc`, `twoMelon_evc_eq_vc` | `MelonSmall.lean` |
| Lemma `lem:elem` (l. 301) | Every odd `k`-melon graph (`k ≥ 2`) is an elementary bipartite graph | `oddMelon_isElementaryBipartite` | `MelonOddEven.lean` |
| Theorem `lem:odd` (l. 315) | For every odd `k`-melon graph (`k ≥ 2`), `evc(G) = vc(G) = \|V\| / 2` | `oddMelon_evc_eq_vc` | `MelonOddEven.lean` |
| Lemma `le:ciclo_pari` (l. 333) | Guard-swap defense on an even `2`-melon graph (one internal path, one external path) | `evenTwoMelon_defend_swap` | `MelonOddEven.lean` |
| Theorem `lem:evenmelon` (l. 351) | For every even `k`-melon graph (`k ≥ 3`), `evc(G) = vc(G) + 1` | `evenMelon_evc_eq_vc_add_one` | `MelonOddEven.lean` |
| Lemma `le:ciclo_dispari` (l. 414) | Guard-swap defense on an odd `2`-melon graph (one `s`-path, one `t`-path) | `oddTwoMelon_defend_swap` | `MelonMixedBoth.lean` |
| Theorem `lem:mixedmelonboth` (l. 444) | Mixed `k`-melon (`k ≥ 4`, `≥ 2` even paths, `≥ 2` odd paths): `evc(G) = vc(G) + 1` | `mixedMelon_both_evc_eq_vc_add_one` | `MelonMixedBoth.lean` |
| Theorem `lem:mixedmelonsingleo` (l. 498) | Mixed `k`-melon (`k ≥ 3`, `≥ 2` even paths, `1` odd path): `evc(G) = vc(G) + 1` | `mixedMelon_singleOdd_evc_eq_vc_add_one` | `MelonSingleOdd.lean` |
| Theorem `lem:mixedmelonsinglee` (l. 558) | Mixed `k`-melon (`k ≥ 3`, `≥ 2` odd paths, `1` even path): `evc(G) = vc(G)` | `mixedMelon_singleEven_evc_eq_vc` | `MelonSingleEven.lean` |
| Theorem `thm:melons` (l. 190) | Closed-form formula for `evc` on all melon graphs, and an explicit linear-time `O(\|V\| + \|E\|)` Word-RAM decision algorithm on zero-hint CSR inputs | `melonEvcFormula`, `melonGraph_evc_eq_formula`, `IsKMelonGraph.evc_eq_formula`, `melonEvcDecider_answers`, `melonEvc_decidesInTime`, `melonEvc_uniformLinearTime`, `melonEvc_linearTime` | `LinearTimeMelon.lean` |
| Lemma `lem:unbounded` (l. 663) | Biconnected series-parallel graphs `G_k` with `evc(G_k) - vc(G_k) ≥ k` and ratio `≥ 2 - 2/(k+2)` (and `≥ 2 - 2/(k-2)` for `k ≥ 3`) | `gapGraph`, `exists_biconnected_sp_evc_gap`, `exists_biconnected_sp_evc_gap_ge_three`, `not_exists_graph_literal_unbounded_ratio_zero_or_one` | `SeriesParallelGap.lean` |
| Lemma `lem:alt` (l. 708) | Every melon graph has a series–parallel decomposition tree with alternation `≤ 1` (indeed every SP tree of a simple melon graph has `alt ≤ 1`), and conversely every SP tree with `alt ≤ 1` yields a melon graph or a fat path | `melon_exists_spTree_alt_le_one`, `melon_spTree_alt_le_one`, `spTree_alt_le_one_melon_or_fatPath` | `SPDecomposition.lean`, `SPDecompositionUniv.lean` |
| Conjecture `con:sp` (l. 200, 655) | Open conjecture that Minimum Eternal Vertex Cover is NP-hard on general series-parallel graphs | *(Open conjecture; not claimed proved)* | — |

## Module Overview

- [`Papers/arxiv_2504_04897.lean`](Papers/arxiv_2504_04897/): Root umbrella module re-exporting all 13 submodules.
- [`SeriesParallel.lean`](Papers/arxiv_2504_04897/SeriesParallel.lean): Inductive two-terminal series-parallel graphs (`IsTwoTerminalSeriesParallel`, `IsSeriesParallel`) and biconnectivity (`IsBiconnected`).
- [`EternalVertexCover.lean`](Papers/arxiv_2504_04897/EternalVertexCover.lean): Guard-movement defense (`Defends`), eternal vertex cover classes (`IsEternalVertexCoverClass`, `eternalVertexCoverNum`), `evc(G) ≤ 2 · vc(G)`, and an unconditional proof of Lemma `lem:mini` (`elementary_evc_eq_vc_eq_half_card`).
- [`MelonGraph.lean`](Papers/arxiv_2504_04897/MelonGraph.lean): Concrete simple `k`-melon graphs (`MelonVert`, `melonGraph`, `IsSimpleMelonLengths`, `IsKMelonGraph`, `IsMelonGraph`), parity sets (`evenPathSet`, `oddPathSet`), biconnectivity, and proof that every melon graph is series-parallel.
- [`MelonCover.lean`](Papers/arxiv_2504_04897/MelonCover.lean): Minimum vertex cover characterization on melon graphs (`melonInnerBase`, `melonGraph_vc_of_two_le_even`, internal/external/`s`/`t`-path predicates).
- [`MelonSmall.lean`](Papers/arxiv_2504_04897/MelonSmall.lean): Source–sink reversal automorphism `melonRevIso`, path graphs (`oneMelon_evc_eq`), and cycle graphs (`twoMelon_evc_eq_vc`).
- [`MelonOddEven.lean`](Papers/arxiv_2504_04897/MelonOddEven.lean): Odd melons (`oddMelon_isElementaryBipartite`, `oddMelon_evc_eq_vc`) and even melons (`evenTwoMelon_defend_swap`, `evenMelon_evc_eq_vc_add_one`).
- [`MelonMixedBoth.lean`](Papers/arxiv_2504_04897/MelonMixedBoth.lean): Odd 2-melon swap (`oddTwoMelon_defend_swap`) and mixed melons with at least two even and two odd paths (`mixedMelon_both_evc_eq_vc_add_one`).
- [`MelonSingleOdd.lean`](Papers/arxiv_2504_04897/MelonSingleOdd.lean): Mixed melons with at least two even paths and one odd path (`mixedMelon_singleOdd_evc_eq_vc_add_one`).
- [`MelonSingleEven.lean`](Papers/arxiv_2504_04897/MelonSingleEven.lean): Mixed melons with at least two odd paths and one even path (`mixedMelon_singleEven_evc_eq_vc`).
- [`LinearTimeMelon.lean`](Papers/arxiv_2504_04897/LinearTimeMelon.lean): Unified closed-form formula (`melonEvcFormula`, `melonGraph_evc_eq_formula`, `IsKMelonGraph.evc_eq_formula`) and a concrete read-only 26-register standard Word-RAM decider (`melonEvcDecider`, `melonEvc_decidesInTime`, `melonEvc_uniformLinearTime`, `melonEvc_linearTime`) reusing `CslibFrontier.Computability.WordRAM` and `CslibFrontier.Algorithms.WordRAM.DFS.CSR`.
- [`SeriesParallelGap.lean`](Papers/arxiv_2504_04897/SeriesParallelGap.lean): Unbounded `evc - vc` gap construction (`gapGraph`, `exists_biconnected_sp_evc_gap`, `exists_biconnected_sp_evc_gap_ge_three`).
- [`SPDecomposition.lean`](Papers/arxiv_2504_04897/SPDecomposition.lean) & [`SPDecompositionUniv.lean`](Papers/arxiv_2504_04897/SPDecompositionUniv.lean): Two-terminal multigraph SP decomposition trees (`TwoTermMultiGraph`, `SPTree`, `SPTree.alt`), existential and universal alternation bounds (`melon_exists_spTree_alt_le_one`, `melon_spTree_alt_le_one`), and the converse characterization (`spTree_alt_le_one_melon_or_fatPath`).

## Formalization Notes

1. **Sign typo in Lemma `lem:unbounded` (`arXiv-submission.tex`, lines 667 and 686)**:
   In the proof of Lemma `lem:unbounded`, the authors construct a biconnected series-parallel
   graph `G_k` with `vc(G_k) = k + 2` and `evc(G_k) ≥ 2k + 2`, so the exact ratio is
   `(2k + 2) / (k + 2) = 2 - 2 / (k + 2)` rather than the printed `2 - 2 / (k - 2)` (which
   arises from a sign slip in the final fraction manipulation). For `k ∈ {0, 1}`, the printed
   ratio `2 - 2 / (k - 2)` evaluates to `3` (at `k = 0`) and `4` (at `k = 1`), both strictly
   exceeding the universal upper bound `evc(G) ≤ 2 · vc(G)`, so no finite graph can satisfy
   the literal inequality at `k ∈ {0, 1}` — a fact witnessed by the compiling theorem
   `Papers.arxiv_2504_04897.not_exists_graph_literal_unbounded_ratio_zero_or_one`.
   We formalize both:
   - the repaired bound for all `k : ℕ`: `exists_biconnected_sp_evc_gap`
     (`evc(G_k) - vc(G_k) ≥ k` and `evc(G_k) / vc(G_k) ≥ 2 - 2 / (k + 2)`), and
   - the literal bound for `k ≥ 3`: `exists_biconnected_sp_evc_gap_ge_three`
     (directly on `gapGraph k`, since `0 < k - 2 < k + 2` implies
     `2 - 2 / (k + 2) > 2 - 2 / (k - 2)` for every `k ≥ 3`).
2. **Algorithmic model for Theorem `thm:melons`**:
   The paper states that the Minimum Eternal Vertex Cover problem on melon graphs is solvable
   in linear time `O(|V| + |E|)`. In `LinearTimeMelon.lean`, we formalize this directly on the
   standard logarithmic-word-size Word-RAM model (`Cslib.WordRAM.UniformLinearTime .standard`
   and `Cslib.WordRAM.LinearTime .standard`) with zero-hint CSR adjacency-list encoding
   `MelonCSRInput.encode` (using `Cslib.Algorithms.WordRAM.DFS.csrOffset` and `CSRAt`). The
   explicit 26-register decider `melonEvcDecider` scans vertex degrees to classify `k = 1`,
   `k = 2`, or `k ≥ 3`, walks each path incident to a terminal of degree `> 2` to measure its
   length and parity without modifying input memory, evaluates `melonEvcFormula`, and compares
   against the query budget in at most `61 · (|V| + 2|E| + 1)` instructions.
3. **Unconditional proof of Lemma `lem:mini`**:
   Although Lemma `lem:mini` is cited from Misra and Nandi (2023) in the source preprint, we
   provide a complete, self-contained proof (`elementary_evc_eq_vc_eq_half_card` in
   `EternalVertexCover.lean`) via Hall's marriage theorem and alternating-path guard sliding.
4. **Open conjecture `con:sp`**:
   Conjecture `con:sp` (that Minimum Eternal Vertex Cover is NP-hard on general series-parallel
   graphs) is stated as an open problem in the paper and is not claimed proved here.
