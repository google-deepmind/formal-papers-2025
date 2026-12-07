# A Unified Column Generation and Elimination Method for Solving Large-Scale Set Partitioning Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of:

> Yasuyuki Ihara,
> *A Unified Column Generation and Elimination Method for Solving Large-Scale Set Partitioning Problems*,
> `arXiv:2503.16652v1` (`math.OC`, 2025-03-20; staged LaTeX source in `CGD_SPP_main.tex`).

## Formalization Notes

The notes below record minor formalization notes and statement discrepancies identified in the compiled LaTeX source (`CGD_SPP_main.tex`, `arXiv:2503.16652v1`) during formalization in Lean 4.

1. **Implicit binary domain constraint (`Subsection 2.1`, lines 72–77; `Subsection 2.2`, lines 148–154)**:
   The displayed optimization problems write `\min_{\bm{x}} \bm{c}^\top \bm{x}` subject to `A \bm{x} = \bm{1}_M` and `\operatorname{argmin}_{\bm{x}_K} \bm{c}_K^\top \bm{x}_K` subject to `A[:, K] \bm{x}_K = \bm{1}_M`, leaving the binary domain condition `x_j \in \{0, 1\}` introduced in lines 62–69 implicit. In `Papers/arxiv_2503_16652/SetPartitioning.lean`, `IsSPPFeasible` and `IsRestrictedSPPFeasible` include `IsBinaryVec` explicitly, while the continuous LP relaxation `A[:, K] \bm{x}_K = \bm{1}_M, \bm{x}_K \ge \bm{0}` dualized by `\label{DRMP1}` is formalized via `IsRMPPrimalFeasible`.

2. **Empty-set edge cases in extremal reduced costs (`Subsection 2.2`, line 134; `Section 3`, line 210)**:
   Step 2b of Algorithm 1 defines `\alpha := \min\{\widehat{c}_j \mid j \in J \setminus K\}` before Step 2c checks whether `K = J`, and Step 2b of Algorithm 2 defines `\alpha := \min\{\widehat{c}_j \mid j \in J \setminus L\}` and `\beta := \max\{\widehat{c}_j \mid j \in K\}` before Step 2c checks whether `L = J` or `K = \emptyset`. When `J \setminus K = \emptyset`, `J \setminus L = \emptyset`, or `K = \emptyset`, the corresponding real minimum or maximum does not exist. In `Papers/arxiv_2503_16652/ColumnGeneration.lean` and `Papers/arxiv_2503_16652/ColumnGenerationElimination.lean`, `colGenAlpha`, `colGenEliAlpha`, and `colGenEliBeta` take explicit nonemptiness witnesses (`Nonempty`), while the candidate sets `colGenCand`, `colGenEliGenCand`, and `colGenEliEliCand` are defined unconditionally on all subsets and proved equivalent to the `\alpha`/`\beta` formulas whenever the respective index sets are nonempty.

3. **Primal degeneracy in single-step RMP LP lowering (`Subsection 2.2`, lines 100–101)**:
   Subsection 2.2 states that introducing negative-reduced-cost columns reinforces the dual constraints and lowers the RMP optimal value. While the added constraints strictly cut off the current dual iterate `\widehat{\bm{y}}` (`not_isDRMP1Feasible_colGenUpdate_of_colGenCand_nonempty` in `Papers/arxiv_2503_16652/ColumnGeneration.lean`), under primal degeneracy (non-unique `DRMP1`-optimal dual solutions on `K`) a single step can leave `rmpLPOptVal` unchanged (`rmpLPOptVal_colGenUpdate_le`); strict decrease holds whenever no `DRMP1`-optimal dual vector on `K` remains `DRMP1`-feasible after the update (`rmpLPOptVal_colGenUpdate_lt_of_forall_isDRMP1Optimal`, `rmpLPOptVal_colGenUpdate_lt_of_unique_isDRMP1Optimal`).

4. **RMP relaxation vs. equality-constrained 0-1 feasibility under column elimination (`Section 3`, Item 3, lines 175–176)**:
   Section 3 Item 3 notes that removing columns with `\widehat{c}_j \ge 1` preserves the optimality of the RMP solution. In `Papers/arxiv_2503_16652/BoundedDualRMP.lean`, we prove via LP strong duality and complementary slackness that removing columns with `\widehat{c}_j \ge 1` preserves both dual optimality and the optimal value `drmp2OptVal` of the box-constrained dual `\label{DRMP2}` (whose primal LP relaxes `A[:, K] \bm{x}_K = \bm{1}_M` to `A[:, K] \bm{x}_K + \bm{s} \ge \bm{1}_M, \bm{x}_K \ge \bm{0}, \bm{s} \ge \bm{0}`). For the equality-constrained 0-1 Set Partitioning Problem (`A[:, K] \bm{x}_K = \bm{1}_M`), intermediate elimination can drop columns from `K_{\mathrm{ini}}`, which is why Step 3 of `\label{alg:ColGenEli}` restores `K \gets K \cup K_{\mathrm{ini}}` (`colGenEliStep3Cols` in `Papers/arxiv_2503_16652/ColumnGenerationElimination.lean`).

5. **Empty candidate subsets in the greedy initialization loop (`Appendix A`, lines 473–494)**:
   Step 2a defines `L := \{j \in J \mid U_j \cap U_k = \emptyset \ \forall k \in K\}` without excluding empty candidate subsets `U_j = \emptyset`. If `U_j = \emptyset` for some `j \in J`, then `j \in L` holds for every `K \subseteq J` (`mem_greedyCompatCols_of_eq_empty` in `Papers/arxiv_2503_16652/Greedy.lean`), preventing the `while True` loop from reaching `L = \emptyset` (`not_isGreedyTrace_of_eq_empty`). A terminating greedy execution trace exists if and only if every candidate subset `U_j` is nonempty (`exists_isGreedyTrace_iff_forall_nonempty`), while the canonical functional construction `greedyColSet` guards against stationary steps so it is well-defined unconditionally.

6. **Feasibility of the greedy output vector (`Appendix A`, line 503; `Subsection 2.2`, line 103)**:
   Step 3 of Algorithm 3 refers to the returned binary vector `\bm{x}_{\mathrm{ini}}` as "the initial feasible solution", whereas Subsection 2.2 notes that the greedy algorithm does not always yield a feasible solution. In `Papers/arxiv_2503_16652/Greedy.lean`, every greedy execution is proved to yield a maximal set packing (`IsGreedyTrace.isSetPacking`, `IsGreedyTrace.not_isSetPacking_superset`) that is SPP-feasible if and only if it covers the ground set (`IsGreedyTrace.isSPPFeasible_iff_isSetCover`), accompanied by a concrete `Fin 3` instance (`exists_greedy_infeasible_despite_partition_witness`) admitting an exact set partition on which the greedy algorithm halts with an uncovered element.

## Source & Attribution

- **Title**: *A Unified Column Generation and Elimination Method for Solving Large-Scale Set Partitioning Problems*
- **Author(s)**: Yasuyuki Ihara
- **Copyright**: Copyright © 2025 Yasuyuki Ihara (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.16652 (`arXiv:2503.16652v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, algorithms, and structural properties in the compiled manuscript (`CGD_SPP_main.tex`, Sections 2–4 and Appendix A) are formalized in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, isolated inside `namespace Papers.arxiv_2503_16652`. Empirical GTFS bus-timetable datasets, boxplots, and numerical evaluation tables (`\label{tbl:result1}`–`\label{tbl:result4}`) in Section 4 are computational experiments on external transit data and lie outside the formalization scope.

Shared linear-programming and integer-programming foundations used by this formalization come from:

- `PaperLib.Optimization.LinearProgramming.StrongDuality` (equality- and inequality-form LP strong duality, weak duality, and complementary slackness)
- `PaperLib.Optimization.IntegerProgramming.ReducedCostFixing` (binary vector predicates and integer programming primitives)

## Module Overview

Entry point: `Papers.arxiv_2503_16652` (`Papers/arxiv_2503_16652.lean`).

| Module | Paper Section | Key Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2503_16652/SetPartitioning.lean` | Subsection 2.1, `\label{DRMP1}` | Set cover/packing/partition predicates (`IsSetCover`, `IsSetPacking`, `IsSetPartition`), `{0, 1}` incidence matrix (`incidenceMatrix`), equivalence with the 0-1 Set Partitioning integer program (`IsSPPFeasible`, `IsSPPOptimal`, `sppOptVal`), reduced costs (`reducedCost`), unconstrained dual `DRMP1` (`IsDRMP1Feasible`, `IsDRMP1Optimal`, `rmpLPOptVal`), and restricted 0-1 IP (`IsRestrictedSPPFeasible`, `IsRestrictedSPPOptimal`, `restrictedSPPOptVal`). |
| `Papers/arxiv_2503_16652/Greedy.lean` | Appendix A, Subsection 2.2 | Disjoint-candidate column set (`greedyCompatCols`), coverage-per-cost ratio (`greedyScore`), greedy `argmax` selection (`IsGreedyChoice`), execution traces (`IsGreedyTrace`), finite step bounds (`steps_le_min_card`), maximal set-packing property, feasibility characterizations (`isSPPFeasible_iff_isSetCover`), canonical output (`greedyColSet`, `greedyInitVec`), and separating `Fin 3` witnesses. |
| `Papers/arxiv_2503_16652/ColumnGeneration.lean` | Subsection 2.2 | Minimum reduced cost `α` (`colGenAlpha`), generation candidate set `K_gen` (`colGenCand`), dual constraint reinforcement (`not_isDRMP1Feasible_colGenUpdate_of_colGenCand_nonempty`), weak and strict lowering of `rmpLPOptVal`, execution traces (`IsColGenTrace`), `|J| - |K_ini|` iteration bound (`iter_bound`), global LP relaxation exactness (`rmpLPOptVal_eq_univ`), Step 3 0-1 IP guarantees, and canonical solver (`colGenSolve`). |
| `Papers/arxiv_2503_16652/BoundedDualRMP.lean` | Section 3 (`\label{sec:ProposedMethod}` Items 1 & 3) | Normalized cost hypothesis `0 < c_j ≤ 1` (`IsNormalizedCost`), box-constrained dual `DRMP2` (`IsDRMP2Feasible`, `IsDRMP2Optimal`, `drmp2OptVal`), unconditional compactness attainment (`exists_isDRMP2Optimal`), unit reduced-cost characterization (`one_le_reducedCost_incidenceMatrix_iff`), slack-relaxed primal LP duality, and optimality preservation under column elimination (`isDRMP2Optimal_sdiff_of_one_le_reducedCost`, `drmp2OptVal_sdiff_eq_of_one_le_reducedCost`). |
| `Papers/arxiv_2503_16652/ColumnGenerationElimination.lean` | Section 3 | Unseen columns `J \ L` (`colGenEliUnseen`), extremal reduced costs `α` and `β` (`colGenEliAlpha`, `colGenEliBeta`), candidate sets `K_gen` and `K_eli` (`colGenEliGenCand`, `colGenEliEliCand`), state update `(K, L)` (`colGenEliUpdate`), active-in-history invariant `K ⊆ L` (`subset_history`), non-regeneration of eliminated columns (`disjoint_colGenEliUpdate_eliminated`), `2|J| - |K_ini|` iteration bound (`iter_bound`), Step 3 restoration `K ∪ K_ini` (`colGenEliStep3Cols`), Step 4 0-1 IP guarantees, and canonical solver (`colGenEliSolve`). |
| `Papers/arxiv_2503_16652/EvaluationMetrics.lean` | Section 4 (`\label{sec:Evaluation}`, Subsections 4.2–4.4) | Problem A unit costs (`IsProblemACost`), Problem B decile costs (`IsProblemBCost`), Exact Solution criterion (`IsExactSolution`, `isExactSolution_iff_isSPPOptimal`), Approximation Ratio (`approxRatio`, `sppApproxRatio`, `sppApproxRatio_colGenSolve_le`, `sppApproxRatio_colGenEliSolve_le`), and Compression Ratio (`compressionRatio`). |

## Source Correspondence

| Compiled Source Item | Lean Declaration(s) |
|:--- |:--- |
| Subsection 2.1 (`\label{subsec:setpartition}`, lines 54–91) | `IsSetCover`, `IsSetPacking`, `IsSetPartition`, `indicatorVec`, `binarySupport`, `incidenceMatrix`, `IsSPPFeasible`, `IsSPPOptimal`, `sppOptVal`, `isSPPFeasible_incidenceMatrix_iff_isSetPartition`, `isSPPOptimal_indicatorVec_iff` |
| Subsection 2.2 (`\label{alg:ColGen}`, lines 93–159) | `reducedCost`, `IsRMPPrimalFeasible`, `IsDRMP1Feasible`, `IsDRMP1Optimal`, `rmpLPOptVal`, `colGenAlpha`, `colGenCand`, `colGenUpdate`, `IsColGenStep`, `IsColGenTerminal`, `IsColGenTrace`, `IsColGenTrace.iter_bound`, `IsColGenTrace.rmpLPOptVal_eq_univ`, `colGenSolve`, `isSPPFeasible_colGenSolve`, `dotProduct_colGenSolve_le_init` |
| Section 3, Item 1 & `\label{DRMP2}` (lines 164–203) | `IsNormalizedCost`, `IsDRMP2Feasible`, `IsDRMP2Optimal`, `drmp2OptVal`, `exists_isDRMP2Optimal`, `drmp2OptVal_le_rmpLPOptVal` |
| Section 3, Item 2 & `\label{eq:gencondi}` (lines 174, 204–217) | `colGenEliUnseen`, `colGenEliAlpha`, `colGenEliGenCand`, `mem_colGenEliGenCand_iff_eq_colGenEliAlpha`, `colGenEliGenCand_eq_empty_iff_colGenEliAlpha` |
| Section 3, Item 3 & `\label{eq:elicondi}` (lines 175–176, 218–220) | `colGenEliBeta`, `colGenEliEliCand`, `one_le_reducedCost_incidenceMatrix_iff`, `isDRMP2Optimal_sdiff_of_one_le_reducedCost`, `drmp2OptVal_sdiff_eq_of_one_le_reducedCost` |
| Section 3, Item 4 & `\label{alg:ColGenEli}` Steps 1–4 (lines 177, 183–233) | `colGenEliUpdate`, `IsColGenEliStep`, `IsColGenEliTerminal`, `IsColGenEliTrace`, `IsColGenEliTrace.subset_history`, `IsColGenEliTrace.iter_bound`, `colGenEliStep3Cols`, `colGenEliSolve`, `isSPPFeasible_colGenEliSolve`, `dotProduct_colGenEliSolve_le_init` |
| Subsection 4.2 (`Optimization Problem Formulation`, lines 271–279) | `IsProblemACost`, `IsProblemACost.isNormalizedCost`, `IsProblemACost.dotProduct_indicatorVec`, `IsProblemBCost`, `IsProblemBCost.isNormalizedCost` |
| Subsection 4.3 (`Evaluation Criteria`, lines 281–295) | `IsExactSolution`, `isExactSolution_iff_isSPPOptimal`, `approxRatio`, `sppApproxRatio`, `sppApproxRatio_nonneg`, `sppApproxRatio_eq_zero_iff_isExactSolution`, `sppApproxRatio_colGenSolve_le`, `sppApproxRatio_colGenEliSolve_le` |
| Subsection 4.4 (`Experimental Results` metrics, lines 358–367) | `compressionRatio`, `compressionRatio_nonneg`, `compressionRatio_le_one`, `compressionRatio_mono`, `compressionRatio_eq_zero_iff`, `compressionRatio_eq_one_iff` |
| Appendix A (`\label{sec:greedy}`, lines 466–506) | `greedyCompatCols`, `greedyScore`, `IsGreedyChoice`, `greedyStepCols`, `IsGreedyTrace`, `IsGreedyTrace.isSetPacking`, `IsGreedyTrace.steps_le_min_card`, `IsGreedyTrace.isSPPFeasible_iff_isSetCover`, `greedyColSet`, `greedyInitVec`, `exists_greedy_infeasible_despite_partition_witness` |
