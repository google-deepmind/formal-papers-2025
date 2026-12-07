# Logica-TGD: Transforming Graph Databases Logically (`arXiv:2503.00568`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical graph-transformation semantics and correctness
results from Section 3 of Evgeny Skvortsov, Yilin Xia, Bertram Ludäscher, and Shawn Bowers,
*Logica-TGD: Transforming Graph Databases Logically* (`arXiv:2503.00568`), verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorem axioms.

## Source & Attribution

- **Title**: *Logica-TGD: Transforming Graph Databases Logically*
- **Author(s)**: Evgeny Skvortsov, Yilin Xia, Bertram Ludäscher, Shawn Bowers
- **Copyright**: Copyright © 2025 the author(s). Use permitted under Creative Commons License Attribution 4.0 International (CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.00568 (`arXiv:2503.00568v1`; published in *Proceedings of the Workshops of the EDBT/ICDT 2025 Joint Conference*, March 25–28, 2025, Barcelona, Spain)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The paper presents declarative graph transformations expressed as logic rules with recursion and
aggregation. Section 2 (Logica system architecture) and Subsection 3.6 (graph visualization styling
attributes and Python `graph.SimpleGraph` wrapper) are system/visualization exposition without
mathematical theorems. Every mathematical graph-transformation program in Section 3 is formalized
inside `namespace Papers.arxiv_2503_00568`:

| Paper section (`main.tex`) | Lean module | Main results |
| :--- | :--- | :--- |
| §3 Intro (`380–390`): Two-hop extension `E2` | `Basic.lean` | `le_twoHop`, `twoHop_adj_iff_relatesInSteps`, `transGen_twoHop_eq`, `twoHop_eq_self_iff` |
| §3.1 (`391–412`): Message passing with sink retention | `Basic.lean` | `mem_msgState_iff`, `msgState_nonempty`, `msgState_eq_reachable_sinks_of_acyclic`, `isFixedPt_msgStep_of_acyclic` |
| §3.2 (`413–430`): Minimum distances via `Min=` | `Basic.lean` | `isFixedPt_distStep_iff`, `gfp_distStep_eq_digraphDist`, `iterate_distStep_top_eq`, `iterate_card_distStep_top_eq_digraphDist` |
| §3.3 (`431–485`): Win-Move games & stable models | `WinMove.lean` | `mem_wfWon_iff_forcedWin`, `exists_digraph_zero_stableModels`, `exists_digraph_unique_stableModel_disagreeing_wf`, `exists_digraph_multiple_stableModels_disagreeing_wf`, `mem_winMoves_iff`, `logicaWon_eq_wfWon`, `logicaLost_eq_cod_inter_wfLost`, `iterate_card_add_one_winMoveStep_eq_winMoves`, `counterexample_logicaLost_misses_source_lost`, `repairedLost_eq_wfLost_inter_position` |
| §3.4 (`486–531`): Earliest arrival in evolving graphs | `TemporalPaths.lean` | `exists_nodup_temporalTrace_le`, `iterate_arrivalStep_le_of_trace`, `exists_trace_of_iterate_arrivalStep_eq`, `earliestArrival_le_of_trace`, `exists_trace_of_earliestArrival_eq`, `earliestArrival_ne_top_iff`, `isFixedPt_arrivalStep_earliestArrival`, `le_earliestArrival_of_le_arrivalStep` |
| §3.5 (`532–556`): Transitive reduction of DAGs | `TransitiveReduction.lean` | `lfp_tcStep_eq_transGen`, `iterate_card_tcStep_eq_transGen`, `transGen_transitiveReduction_eq`, `reflTransGen_transitiveReduction_eq`, `transitiveReduction_le_of_reflTransGen_eq`, `edgeCount_transitiveReduction_le`, `eq_transitiveReduction_of_edgeCount_le` |
| §3.7 (`606–673`): SCC graph condensation | `Condensation.lean` | `sameSCC_iff_eq_or_transGen`, `compId_eq_iff_sameSCC`, `condensationDigraph_acyclic`, `reflTransGen_condensationDigraph_iff`, `transGen_condensationDigraph_iff`, `sccQuotientEquivCompReps_adj_iff` |
| §3.8 (`675–707`): Taxonomic tree inference | `Condensation.lean` | `mem_taxonEdges_succ_iff`, `lfp_taxonStep_eq`, `iterate_card_taxonStep_eq`, `taxonRoots_eq_singleton_of_common_maximal_ancestor`, `counterexample_rootIncidentEdges_card_two` |

## Upstream Reuse

This formalization builds directly on canonical upstream types and theorems:

- **Mathlib**: `Digraph`, `Relation.TransGen`, `Relation.ReflTransGen`, `OrderHom.lfp`,
  `OrderHom.gfp`, `WithTop`, `ℕ∞`, `Setoid`, `Quotient`, and `Finset.min'`.
- **Cslib**: `Relation.dom`, `Relation.cod`, `Relation.Normal`, `Relation.Acyclic`,
  `Relation.RelatesInSteps`, `Relation.RelatesWithinSteps`, and
  `Relation.ReflTransGen.relatesInSteps_lt_encard`.
- **CslibFrontier**: `OrderHom.iterate_card_bot_eq_lfp`, `OrderHom.iterate_bot_le_lfp`, and
  `Relation.Acyclic.exists_rank`.

## Formalization Notes

1. **Win-Move `Lost` and `Drawn` rules (§3.3, `main.tex:461–462`, `arXiv:2503.00568`)**:
   The winning-move rule `W(x, y) :- Move(x, y), (Move(y, z1) => W(z1, z2))` characterizes winning
   moves exactly (`Papers.arxiv_2503_00568.mem_winMoves_iff`: `(x, y) ∈ winMoves G ↔ G.Adj x y ∧
   y ∈ wfLost G`), and `Won(x) :- W(x, y)` matches `wfWon G` unconditionally
   (`Papers.arxiv_2503_00568.logicaWon_eq_wfWon`). However, `Lost(y) :- W(x, y)` captures
   precisely `Relation.cod G.Adj ∩ wfLost G` (`Papers.arxiv_2503_00568.logicaLost_eq_cod_inter_wfLost`),
   i.e., lost positions that have at least one incoming move. Whenever every position has an
   incoming move (`Relation.dom G.Adj ⊆ Relation.cod G.Adj`), `logicaLost` and `logicaDrawn`
   coincide with `wfLost` and `wfDrawn` on `logicaPosition`
   (`Papers.arxiv_2503_00568.logicaLost_eq_wfLost_inter_position_of_dom_subset_cod`,
   `Papers.arxiv_2503_00568.logicaDrawn_eq_wfDrawn_inter_position_of_dom_subset_cod`).
   On a finite graph containing a lost source vertex (in-degree `0`), `Lost(y) :- W(x, y)` omits
   that vertex and `Drawn(x) :- Position(x), ~Won(x), ~Lost(x)` classifies it as drawn. This is
   witnessed on the 3-vertex path `0 → 1 → 2` by
   `Papers.arxiv_2503_00568.counterexample_logicaLost_misses_source_lost`. Defining
   `repairedLost` via `Lost(y) :- Position(y), (Move(y, z) => Won(z))` restores exact 3-valued
   well-founded equivalence on all directed graphs
   (`Papers.arxiv_2503_00568.repairedLost_eq_wfLost_inter_position`,
   `Papers.arxiv_2503_00568.repairedDrawn_eq_wfDrawn_inter_position`).

2. **Evolving-graph interval well-formedness & greatest-fixpoint semantics (§3.4, `main.tex:491–505`, `arXiv:2503.00568`)**:
   Each edge `E(x, y, t₀, t₁)` is assumed to carry a nonempty availability interval `t₀ ≤ t₁`
   (`TemporalGraph.WellFormed`), matching the prose condition that the edge exists between time
   moments `t₀` and `t₁`. Because instantaneous edge traversal permits unreachable zero-delay cycles
   to sustain spurious smaller fixed points of `arrivalStep`
   (`Papers.arxiv_2503_00568.witness_unreachableCycle_spurious_fixedPt`), bottom-up `Min=`
   iteration from `⊤` converges to the greatest fixed point in `V → WithTop T`
   (`Papers.arxiv_2503_00568.le_earliestArrival_of_le_arrivalStep`).

3. **Taxonomic-tree root-counting stopping condition (§3.8, `main.tex:687–689`, `arXiv:2503.00568`)**:
   The recursive edge program `E(x, item) distinct :- SuperTaxon(item, x), ItemOfInterest(item) |
   E(item)` computes the exact ancestor-edge subgraph above `ItemOfInterest`
   (`Papers.arxiv_2503_00568.mem_taxonEdges_succ_iff`,
   `Papers.arxiv_2503_00568.lfp_taxonStep_eq`), and on any functional taxonomy whose items share a
   maximal ancestor `r`, the set of distinct roots `taxonRoots` is `{r}`
   (`Papers.arxiv_2503_00568.taxonRoots_eq_singleton_of_common_maximal_ancestor`). In the literal
   rule `NumRoots() += 1 :- E(x, y), ~E(z, x);`, because `y` occurs in the body, `+= 1` sums over
   root-incident edges `(x, y)` (`rootIncidentEdges`) rather than distinct roots `x` (`taxonRoots`).
   On the 2-species binary taxonomy `0 → 2 ← 1` with `items = {0, 1}`, round `1` reaches the unique
   common ancestor `2` (`taxonRoots.ncard = 1`), while `rootIncidentEdges.ncard = 2`
   (`Papers.arxiv_2503_00568.counterexample_rootIncidentEdges_card_two`). Projecting distinct
   roots before summing resolves the count.
