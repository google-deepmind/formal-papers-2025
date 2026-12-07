# Critical edge sets in vertex-critical graphs (`arXiv:2508.08703`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ema Skottova and Raphael Steiner, *Critical edge sets in vertex-critical graphs* (`arXiv:2508.08703`, staged 2025-08-12 source snapshot in `main.tex`).

## Source & Attribution

- **Title**: *Critical edge sets in vertex-critical graphs*
- **Author(s)**: Ema Skottova, Raphael Steiner
- **Copyright**: Copyright © 2025 Ema Skottova, Raphael Steiner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.08703 (`arXiv:2508.08703v1`, 2025-08-12 snapshot); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

- **Completeness**: All compiled definitions, lemmas, propositions, claims, subclaims, remarks, and theorems in Sections 1–6 and Appendices A–B of `main.tex` are formalized inside `namespace Papers.arxiv_2508_08703` with zero `sorry`s and zero custom axioms.
- **Open problems in source**: Two open problems raised by the authors for $k = 4$—Erdős's question whether $f_4(n) \to \infty$ (Problem `prob2` for $k = 4$, Section 1) and whether a $6$-regular $(4, 1)$-graph exists (Section 6)—remain open in the source paper; Problem `prob2` is proved for all $k \ge 5$ (`tendsto_extremalEdgeCritCount_atTop`), and Proposition `4-r-properties` (`fourRProperties`) establishes necessary structural bounds on any $(4, r)$-graph ($r \ge 1$).
- **Natural generalizations**: Several statements naturally hold without redundant hypotheses (noted on the corresponding docstrings): `existsKRGraphOrder_gluing`, `partialPeriodicityLemma`, `critCirculant_isKRGraph`, `existsKRGraphOrder_of_mod_eq`, and `existsKRGraphOrder_of_ge` apply for all $r \in \mathbb{N}$ (generalizing $r \ge 1$); `colorabilityLemma` applies for all $m \ge 1$ and even $q \ge 2$; `expectedColor_ne_of_dist` extends Appendix B's distance-edge subclaim to all $k \ge 5$; and `extremalEdgeCritCount_lt_div` makes explicit the standing bound $n \ge 2$ ($f_k(n) = 0$ for $n \le 1$).

## Canonical Carriers & Reusable Infrastructure

All statements are expressed on canonical Mathlib/library graph-theoretic, metric, and asymptotic types rather than bespoke wrappers:

- Graph criticality and constructions: `SimpleGraph.IsVertexCritical`, `SimpleGraph.IsEdgeChromaticCritical`, and `SimpleGraph.IsChromaticCritical` (`PaperLib.Combinatorics.SimpleGraph.ChromaticCritical`), `SimpleGraph.circulantGraph`, `SimpleGraph.wheelGraph`, `SimpleGraph.join`, `SimpleGraph.cycleGraph`, strong graph product (`⊠` in `PaperLib.Combinatorics.GrundyDomination.Basic`), `SimpleGraph.IsEdgeConnected`, `SimpleGraph.edgeConnectivity`, `SimpleGraph.minDegree`, and `SimpleGraph.maxDegree`.
- Cyclic metric on $\mathbb{Z}/N\mathbb{Z}$: `ZMod.cyclicDist` (`PaperLib.Data.ZMod.CyclicMetric`).
- Regularity infrastructure: `SimpleGraph.IsEpsRegular`, `SimpleGraph.conlonFoxConst` ($= 60$), and `SimpleGraph.conlonFox_oneSided_regularity` in `PaperLib/Combinatorics/ExtremalGraphTheory/OneSidedRegularity.lean` (formalizing Conlon & Fox, *Bounds for graph regularity and removal lemmas*, *Geom. Funct. Anal.* 22 (2012), Lemma 8.1 under standard Lean axioms).
- Asymptotic notation: `Asymptotics.IsBigO` and `Filter.Tendsto`.

## Module Inventory & Source Correspondence

| Module | Source section / labels | Main declarations (`Papers.arxiv_2508_08703.*`) |
|:--- |:--- |:--- |
| `Defs.lean` | Sec. 1 (defs, trivial upper bound) & Sec. 4 ($n_{k,m}$, $D_{k,m,q}$, $G_{k,m,q}$) | `isChromaticCritical_cycleGraph_odd`, `IsKRGraph`, `ExistsKRGraphOrder`, `extremalEdgeCritCount`, `extremalEdgeCritCount_lt_div`, `cyclicDist_eq_iff_sub`, `cyclicDist_int_eq`, `periodLen`, `orderN`, `distSet1`, `distSet2`, `distSet3`, `distSet`, `critCirculant`, `critCirculantShiftIso`, `critCirculantNegIso`, `isKRGraph_top_four_zero`, `existsKRGraphOrder_four_zero_four`, `critCirculant_nontrivial_witness` |
| `Gluing.lean` | Sec. 2 (`lem:glue`) | `GlueVertex`, `glueGraph`, `isKRGraph_glueGraph`, `existsKRGraphOrder_gluing`, `existsKRGraphOrder_gluing_witness`, `glueGraph_nontrivial_witness` |
| `CriticalOrder.lean` | Sec. 2 (`lem:critorder`, wheels, Hajós join, universal vertex) | `isChromaticCritical_join_top_fin_one`, `isChromaticCritical_wheelGraph`, `hajosJoin`, `isChromaticCritical_hajosJoin`, `exists_isChromaticCritical_order_le_edges`, `hajosJoin_top_four_witness` |
| `UpperBound.lean` | Sec. 1 (`thm:upperbound`) & Sec. 3 (`sec:upper`, `lem:conlonfox`) | `exists_critical_edgeFinset_le_of_isVertexCritical`, `extremalEdgeCritCount_le_div_log_eventually`, `extremalEdgeCritCount_isBigO` |
| `VertexCriticality.lean` | Sec. 4 & App. A (`colorability-lemma`, `table-odd-coloring`, `table-even-coloring`) | `jensenColor`, `jensenColor_valid`, `jensenColor_colorable_compl_zero`, `colorabilityLemma` |
| `LocalPeriodicity.lean` | Sec. 4 (`fig:H`, `local-periodicity-claim`, `local-periodicity-rem`) & App. B (`distance-edge-subclaim`) | `IsUnaffected`, `IsConsecutiveVerts`, `IsPeriodicColoring`, `graphH`, `graphH_indep_card_le_two`, `localPeriodicity_count`, `localPeriodicity_eq_add_periodLen`, `localPeriodicity_periodic`, `expectedColor`, `expectedColor_count_Ico`, `expectedColor_ne_of_dist`, `localPeriodicity_joint_witness` |
| `StructureSixEight.lean` | App. B (`sec:68`: `distance-edge-subclaim`, `four-two-subclaim`, `two-colors-subclaim`, `same-choice-subclaim`, `each-color-ring-subclaim`, `structure-claim` for $k \in \{6, 8\}$) | `classColor`, `ringSet`, `doubleRingSet`, `distanceEdgeSubclaim`, `fourTwoSubclaim`, `twoColorsSubclaim`, `sameChoiceSubclaim`, `eachColorRingSubclaim`, `structureClaim_six_eight` |
| `ColorStructure.lean` | Sec. 4 (`equiv-structure`, `structure-claim`, `two-colors-claim`, `2m-claim`) | `InColorBlocks`, `equivStructure_of_ge_seven_ne_eight`, `structureClaim`, `equivStructure_even_of_ge_six`, `twoColorsClaim`, `twoMClaim` |
| `PartialPeriodicity.lean` | Sec. 4 (`partial-periodicity-lemma`) | `partialPeriodicity_canonical`, `partialPeriodicityLemma` |
| `MainResults.lean` | Sec. 1 (`prob2` for $k \ge 5$, `thm:lowerbound`, `main-thm-short`), Sec. 2 (`thm:precise`), Sec. 4 (`main-thm`) | `critCirculant_isKRGraph`, `existsKRGraphOrder_of_mod_eq`, `existsKRGraphOrder_of_ge`, `rpow_one_third_isBigO_extremalEdgeCritCount`, `tendsto_extremalEdgeCritCount_atTop` |
| `FourRProperties.lean` | Sec. 6 (`sec:conc`: $k = 4$ obstruction, `4-r-properties`) | `distSet_four_eq`, `critCirculant_four_colorable`, `critCirculant_four_chromaticNumber`, `isKRGraph_four_isEdgeConnected`, `isKRGraph_four_edgeConnectivity`, `isKRGraph_four_minDegree`, `isKRGraph_four_maxDegree_le`, `isKRGraph_four_card_ge`, `fourRProperties` |
