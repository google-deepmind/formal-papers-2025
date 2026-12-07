# Online Metric TSP (`arXiv:2504.17716`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Christian Bertram, *Online Metric TSP* (`arXiv:2504.17716`, 2025). Every definition, lemma, theorem, corollary, and claim in `main.tex` is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with a sharp empty-array guard noted and verified for Appendix A.2 Claim 2 (see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Online Metric TSP*
- **Author(s)**: Christian Bertram
- **Copyright**: Copyright © 2025 Christian Bertram (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.17716 (`arXiv:2504.17716v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview of Modules

All declarations live in `namespace Papers.arxiv_2504_17716` and are re-exported by `Papers/arxiv_2504_17716.lean`:

- `Papers/arxiv_2504_17716/Defs.lean`: uniform (discrete) metric (`IsUniformMetric`, `UniformMetric`), full and partial array cost and gap count (`arrayCost`, `partialCost`, `gapCount`, `occupiedCount`), optimal offline TSP cost (`optSeq`, `optSet`), deterministic and randomized online algorithm models (`OnlineMetricTSPAlg`, `FixedOnlineTSPAlg`, `RandOnlineMetricTSPAlg`, `RandFixedOnlineTSPAlg`), metric $r$-nets (`IsNet`), and `increaseNet` (Lemma `increase-net`).
- `Papers/arxiv_2504_17716/MSTProxy.lean`: minimum spanning tree proxy `mstWeight` built on `CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree`, proving Lemma `2-approx` (`mst_two_approx`) and Lemma `net-size` (`net_size_le_two_mul_mstWeight`).
- `Papers/arxiv_2504_17716/BlockPartition.lean`: block partition indices (`halfCeil`, `fmbN1`, `fmbN2`, `blockLen`, `blockStart`, `blockEnd`), arithmetic ceiling inequalities, unassigned non-full block existence (`exists_unassigned_nonfull_block`), and metric realization of pseudometric matrices (`exists_metricSpace_of_isPseudoMetricMatrix`).
- `Papers/arxiv_2504_17716/FillMostBlocksCore.lean`: state machine (`FMBState`, `fmbStep`, `fmbRun`), placement map (`fmbPlaceCell`, `fillMostBlocksArray`), and inductive invariants (`FMBInv`, `fmbRun_inv`).
- `Papers/arxiv_2504_17716/FillMostBlocks.lean`: all four claims in the proof of Lemma `half-alg` and Lemma `half-alg` itself (`fillMostBlocks_spec`).
- `Papers/arxiv_2504_17716/Algorithm.lean`: `Recursively-Fill-Most-Blocks` (`recursivelyFillMostBlocksAlg`), Theorem `full-alg` (`recursivelyFillMostBlocks_cost_tight`, `recursivelyFillMostBlocks_cost`), Theorem `sqrt-n-alg` (`recursivelyFillMostBlocks_competitiveRatio`, `exists_det_sqrt_competitive_alg`), and Corollary `sqrt-n-alg-euclidean` (`exists_det_sqrt_competitive_alg_euclidean`).
- `Papers/arxiv_2504_17716/LowerBoundEngine.lean`: shared partial-array extension and gap-regime combinatorics (`ObtainedFrom`, `costDiff`, `fillRemaining`, `EpochTransition`, `LowGaps`, `HighGaps`), generalized Claims 1–3, empty-array counterexample for Claim 2, and online prefix snapshots (`partialArr`).
- `Papers/arxiv_2504_17716/Optimality.lean`: `HasGeneralizedSegmentProperty`, Corollary `generalized-lb` (`generalized_lb_expected`, `generalized_lb_competitiveRatio`, `generalized_lb_det_competitiveRatio`), Theorem `known-lb` (`unitInterval_hasGeneralizedSegmentProperty`, `known_lb_unitInterval`, `known_lb_unitInterval_det`), and Euclidean space lower bound (`euclideanSpace_hasGeneralizedSegmentProperty`, `known_lb_euclideanSpace`).
- `Papers/arxiv_2504_17716/Impossibility.lean`: `AdversarySpace`, `Oblivious-Random-Adversary` (`fifthRootNat`, `ImpAdvIdx`, `impAdvWeight`, `impAdvSeq`, `expectedAdversaryCost`), Appendix A.2 Claims 1–3 (`appendix_claim1`, `appendix_claim2_repaired`, `appendix_claim2_counterexample`, `appendix_claim3`, `appendix_claims_nonvacuous`), Lemma `impossibility-lb` (`impossibility_lb_fifth_power`, `impossibility_lb`, `impossibility_lb_general`), and Theorem `no-log-n-and-sqrt-n` (`no_log_n_and_sqrt_n`).

## Result Mapping

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2504_17716` | Module |
| :--- | :--- | :--- |
| Definition 1 ($\mathrm{MST}(X)$, L181–184) | `mstWeight`, `mstWeight_eq_of_isMST` | `MSTProxy.lean` |
| Lemma `2-approx` (L191–194, L517–523) | `mstWeight_le_optSet`, `optSet_le_two_mul_mstWeight`, `mst_two_approx` | `MSTProxy.lean` |
| Definition 2 ($r$-net, L199–208) | `IsNet` | `Defs.lean` |
| Lemma `net-size` (L212–220) | `net_size_le_two_mul_mstWeight` | `MSTProxy.lean` |
| Lemma `increase-net` (L234–237) | `increaseNet`, `increaseNet_isNet` | `Defs.lean` |
| Lemma `half-alg` (L253–257) | `fillMostBlocks_spec` | `FillMostBlocks.lean` |
| `Fill-Most-Blocks` Claim 1 (L292–298) | `fillMostBlocks_claim_net` | `FillMostBlocks.lean` |
| `Fill-Most-Blocks` Claim 2 (L300–311) | `exists_unassigned_nonfull_block`, `fillMostBlocks_claim_unassigned_block` | `BlockPartition.lean`, `FillMostBlocks.lean` |
| `Fill-Most-Blocks` Claim 3 (L315–320) | `fillMostBlocks_claim_gaps` | `FillMostBlocks.lean` |
| `Fill-Most-Blocks` Claim 4 (L322–348) | `fillMostBlocks_claim_cost` | `FillMostBlocks.lean` |
| Theorem `full-alg` (L371–385) | `recursivelyFillMostBlocksAlg`, `recursivelyFillMostBlocks_cost_tight`, `recursivelyFillMostBlocks_cost` | `Algorithm.lean` |
| Theorem `sqrt-n-alg` (L108–110) | `recursivelyFillMostBlocks_competitiveRatio`, `exists_det_sqrt_competitive_alg` | `Algorithm.lean` |
| Corollary `sqrt-n-alg-euclidean` (L115–117) | `exists_det_sqrt_competitive_alg_euclidean` | `Algorithm.lean` |
| Theorem `known-lb` (L397–399) | `unitInterval_hasGeneralizedSegmentProperty`, `known_lb_unitInterval`, `known_lb_unitInterval_det` | `Optimality.lean` |
| Corollary `generalized-lb` (L410–423) | `HasGeneralizedSegmentProperty`, `generalized_lb_expected`, `generalized_lb_competitiveRatio`, `generalized_lb_det_competitiveRatio` | `Optimality.lean` |
| Theorem `no-log-n-and-sqrt-n` (L123–125, L438–490) | `no_log_n_and_sqrt_n` | `Impossibility.lean` |
| Lemma `impossibility-lb` (L530–534) | `impossibility_lb_fifth_power`, `impossibility_lb`, `impossibility_lb_general` | `Impossibility.lean` |
| Appendix A.2 Claim 1 (L556–569) | `claim1_low_to_low`, `appendix_claim1` | `LowerBoundEngine.lean`, `Impossibility.lean` |
| Appendix A.2 Claim 2 (L573–580) | `claim2_fillRemaining_ge`, `appendix_claim2_repaired`, `claim2_empty_counterexample`, `appendix_claim2_counterexample` | `LowerBoundEngine.lean`, `Impossibility.lean` |
| Appendix A.2 Claim 3 (L602–627) | `claim3_recurrence_min`, `claim3_trajectory_bound`, `appendix_claim3` | `LowerBoundEngine.lean`, `Impossibility.lean` |

## Upstream Reuse

- `CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree`: `SimpleGraph.IsSpanningTree`, `SimpleGraph.edgeWeightSum`, `SimpleGraph.IsMST`, `SimpleGraph.exists_isMST`, and `SimpleGraph.exists_isOutgoingEdge` are used directly to define `mstWeight` and prove the cut/cycle properties underlying Lemma `2-approx` and Lemma `net-size`.
- `Mathlib`: `MetricSpace`, `EuclideanSpace`, `SimpleGraph.Walk`, `MeasureTheory` (Bochner integration over arbitrary probability spaces for randomized online algorithms), `Finset`, and real analysis (`Real.sqrt`, `Real.exp`, `Real.log`).

## Formalization Notes

- **Appendix A.2 Claim 2 boundary condition (`main.tex:573-580`, `arXiv:2504.17716`):**
  The stated claim asserts that for any partially filled array $T$ not containing $x$, filling all empty cells with $x$ incurs incremental cost $c(T, (T + x)) \ge G(T)\,n^{4/5}$, arguing that each gap in $T$ is bordered by at least one non-empty cell. When $T$ is completely empty ($|T| = 0$, $n \ge 1$), $T$ does not contain $x$ and has $G(T) = 1$, yet $(T + x)$ is the constant array of $x$'s with $c(T, (T + x)) = 0 < n^{4/5}$. This boundary counterexample is proved under standard Lean axioms in `Papers.arxiv_2504_17716.claim2_empty_counterexample` and `Papers.arxiv_2504_17716.appendix_claim2_counterexample`. Adding the sharp nonemptiness hypothesis `0 < occupiedCount T` yields `Papers.arxiv_2504_17716.claim2_fillRemaining_ge` and `Papers.arxiv_2504_17716.appendix_claim2_repaired` (with joint non-vacuity witness `Papers.arxiv_2504_17716.appendix_claims_nonvacuous`). Because the paper's subsequent backward induction only invokes Claim 2 on arrays in the high-gap regime $\mathcal{H}$ (`main.tex:592, 597`), where $G(T) > n^{4/5}/8 \ge 2$ automatically implies $0 < |T|$, Lemma `impossibility-lb` (`Papers.arxiv_2504_17716.impossibility_lb`) and Theorem `no-log-n-and-sqrt-n` (`Papers.arxiv_2504_17716.no_log_n_and_sqrt_n`) hold unconditionally without modification.
- **Lemma `increase-net` (`main.tex:234-237`):**
  The source statement prints $x \in X$ instead of $x \in M$ before concluding that the updated set is an $r$-net of $X \cup \{x\}$. Our declaration `Papers.arxiv_2504_17716.increaseNet_isNet` proves the intended general statement for any $x \in M$, which also implies the literal $x \in X$ case.
