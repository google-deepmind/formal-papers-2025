# A characterization of graphs of diameter two with fewer lines than vertices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author:** Martín Matamala
- **Source:** [arXiv:2510.19601v1](https://arxiv.org/abs/2510.19601) (`main.tex`)
- **Axioms & Status:** Every compiled theorem, claim, and graph-family analysis in `arXiv:2510.19601v1` is formalized in Lean 4 with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 1 background citations (Chen–Chvátal conjecture, Chvátal 2014, Chiniforooshan–Chvátal, Shepperd, etc.) and Section 2 ("Conclusion and future work", remarks on diameter-three graphs) are informal context outside the theorem list of the paper.

## Module Map

- [Papers/arxiv_2510_19601.lean](Papers/arxiv_2510_19601/): top-level barrel module exporting all seven paper modules.
- [Defs.lean](Papers/arxiv_2510_19601/Defs.lean): graph lines (`graphLine`, `lineSet`, `IsUniversalLine`), metric and diameter-2 formulas (`mem_graphLine_iff_edist`, `graphLine_eq_of_not_adj`, `graphLine_eq_of_adj`), isomorphism transport, second neighborhood (`secondNeighbors`, `secondDegree`, `card_eq_degree_add_secondDegree_add_one`), local line families (`adjLines`, `nonAdjLines`, `ncard_nonAdjLines_eq`), Claim 1 (`indepSet_inter_graphLine_eq`), and the ten graphs of the exceptional family (`InExceptionFamily`, `k122PrimeGraphIsoDeleteEdge`, `k122DoublePrimeGraphIsoDeleteEdges`).
- [FamilyGraphs.lean](Papers/arxiv_2510_19601/FamilyGraphs.lean): diameter-2 and line-count proofs for all ten members of `\mathcal{F}` (`k12Graph`, `k22Graph`, `k23Graph`, `k122Graph`, `k122PrimeGraph`, `k122DoublePrimeGraph`, `matchedCompleteGraph 3`, `completeTwoPartGraph 3`, `matchedCompleteGraph 4`, `completeTwoPartGraph 4`), general line-count formulas for `K_p`, `M_{2p}`, `K'_{2p}` (`p ≥ 3`), and the backward implication of Theorem 1 (`diam_eq_two_and_ncard_lineSet_lt_of_inExceptionFamily`).
- [SmallSecondDegree.lean](Papers/arxiv_2510_19601/SmallSecondDegree.lean): Claim 2 (`claim_two_smallSecondDegree`, `inExceptionFamily_of_secondDegree_eq_one`) classifying the case `d_2(x) = 1`.
- [IntersectingLines.lean](Papers/arxiv_2510_19601/IntersectingLines.lean): Claims 3–6 (`claim_three_ab_not_mem_nonAdjLines`, `claim_four_secondNeighbors_inter_empty`, `claim_five_intersecting_eq_two`, `claim_six_intersecting_ge_three`, `intersectingLines_case`) for `d_2(x) ≥ 2` and `\mathcal{L}_1^x ∩ \mathcal{L}_2^x ≠ ∅`.
- [DisjointLinesModules.lean](Papers/arxiv_2510_19601/DisjointLinesModules.lean): Claims 7–11 (`claim_seven_adjLines_ncard_lt`, `claim_eight_isIndepSet_and_isModule` using `SimpleGraph.IsModule`, sharp Claim 9 `desline_sharp`, `desline_adj_pair`, `desline_not_adj_pair`, the `A_1, A_2, A_3, A_2', A_2''` partition, `claim_ten_familyA3`, `claim_eleven_familyA2Prime`) for `d_2(x) ≥ 2` and `\mathcal{L}_1^x ∩ \mathcal{L}_2^x = ∅`.
- [DisjointLinesClassification.lean](Papers/arxiv_2510_19601/DisjointLinesClassification.lean): Claims 12–13 (`claim_twelve_neighborSet_eq_partA2DoublePrime`, `claim_thirteen_disjoint_classification`), literal Claim 9 (`claim_nine_desline` deduced non-circularly from Claims 12–13), and `disjointLines_case`.
- [MainTheorem.lean](Papers/arxiv_2510_19601/MainTheorem.lean): Theorem 1 (`main_theorem`, `main_theorem_finite`, `main_theorem_iff`) and non-vacuity checks (`nonvacuity_k12Graph`, `nonvacuity_matchedCompleteGraph_four`, `nonvacuity_outside_family_matchedCompleteGraph_five`, `nonvacuity_exceptionFamily_witnesses`).

## Correspondence with Compiled Paper Statements

| Paper Statement (`main.tex`) | Lean Declaration (`Papers.arxiv_2510_19601`) |
|---|---|
| Section 1: `\overline{xy}` formulas (lines 29–37) | `graphLine`, `lineSet`, `IsUniversalLine`, `graphLine_eq_of_not_adj`, `graphLine_eq_of_adj` |
| Section 1: `\mathcal{F}` graphs & `K_p`, `M_{2p}`, `K'_{2p}` (lines 47–76) | `InExceptionFamily`, `FamilyGraphs.lean` (`diam_*`, `ncard_lineSet_*`), `diam_eq_two_and_ncard_lineSet_lt_of_inExceptionFamily` |
| Theorem 1 (`\label{t:main}`, lines 79–81) | `main_theorem`, `main_theorem_finite`, `main_theorem_iff` |
| Claim 1 (`\label{cl:ind}`, lines 90–93) | `indepSet_inter_graphLine_eq` |
| Claim 2 (`d_2(x) = 1`, lines 111–113) | `claim_two_smallSecondDegree`, `inExceptionFamily_of_secondDegree_eq_one` |
| Claim 3 (`\overline{ab} ∉ \mathcal{L}_2^x`, line 139) | `claim_three_ab_not_mem_nonAdjLines` |
| Claim 4 (`N^2(x) ∩ N^2(b) = ∅`, lines 156–158) | `claim_four_secondNeighbors_inter_empty` |
| Claim 5 (`d_2(x) = 2`, lines 164–166) | `claim_five_intersecting_eq_two` |
| Claim 6 (`d_2(x) ≥ 3`, lines 178–180) | `claim_six_intersecting_ge_three` |
| Claim 7 (`\label{cl:atwounionathreenonempty}`, lines 194–196) | `claim_seven_adjLines_ncard_lt` |
| Claim 8 (`[u]` independent module, lines 209–211) | `claim_eight_isIndepSet_and_isModule` |
| Claim 9 (`\label{cl:desline}`, lines 218–221) | `desline_sharp`, `desline_adj_pair`, `desline_not_adj_pair`, `claim_nine_desline` |
| Claim 10 (`\label{cl:athree}`, lines 248–255) | `claim_ten_familyA3` |
| Claim 11 (`\label{cl:linetwoprime}`, lines 266–272) | `claim_eleven_familyA2Prime` |
| Claim 12 (`N(x) = A_2''`, lines 288–289) | `claim_twelve_neighborSet_eq_partA2DoublePrime` |
| Claim 13 (`K_{2,3}` or `K_{1,2,2}'`, lines 329–331) | `claim_thirteen_disjoint_classification`, `disjointLines_case` |

## Source & Attribution

- **Title:** A characterization of graphs of diameter two with fewer lines than vertices
- **Author / Creator:** Martín Matamala
- **Copyright:** Copyright © 2025 Martín Matamala
- **Source:** [https://arxiv.org/abs/2510.19601](https://arxiv.org/abs/2510.19601) (`arXiv:2510.19601v1`)
- **License:** Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties:** Pursuant to CC BY 4.0 Section 5, the original work and this adapted formalization are provided as-is, without warranties of any kind.
- **Adaptation Notice:** This directory contains an AI-generated Lean 4 formalization and accompanying documentation adapted from the original LaTeX preprint (`main.tex`).
- **Non-Endorsement:** No endorsement of this formalization by the original author or affiliated institutions is implied.

## Formalization Notes

Source: Martín Matamala, "A characterization of graphs of diameter two with fewer lines than vertices", `arXiv:2510.19601v1` (`main.tex`).
