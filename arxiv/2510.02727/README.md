# Path Enumeration by Position-Visit Counts in Recombining Trinomial Trees

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Path Enumeration by Position-Visit Counts in Recombining Trinomial Trees*
- **Author(s)**: Ethan Torres, Ramavarapu Sreenivas, Richard Sowers
- **Copyright**: Copyright © 2026 Ethan Torres, Ramavarapu Sreenivas, Richard Sowers (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.02727 (`arXiv:2510.02727v2`); arXiv cs.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of every mathematical
definition, algorithm, proposition, theorem, corollary, appendix proof, and numerical check in
`arXiv:2510.02727v2`. All declarations live inside `namespace Papers.arxiv_2510_02727`, build
cleanly under the Lean `module` system, and rely solely on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero external axioms or conditional hypotheses.

## Canonical Upstream Carriers

- `PaperLib.Combinatorics.Digraph.Basic` & `TauCeti.Combinatorics.Digraph.ArrowWalk`:
  directed recombining trinomial tree `trinomialDigraph D` and finite walks `TrinomialWalk D`.
- `Mathlib.Order.PiLex`: strict lexicographic path order `pathPrec` and cardinality order
  `cardPrec`.
- `PaperLib.Combinatorics.Enumerative.WeakComposition`: weak-composition fibers for positive
  mass layers and descending list enumeration.
- `TauCeti.Combinatorics.Enumerative.TransitionCount`, `TauCeti.Combinatorics.Enumerative.LastExit`,
  `PaperLib.Combinatorics.MatrixTree.Directed`, & `DirectedLaplacian`: fixed-transition
  Euler-trail counting, outgoing directed Laplacians, and arborescence matrix-tree collapse.
- `Mathlib.Algebra.Polynomial.Laurent` & `TauCeti.Algebra.Polynomial.Laurent.Coeff`: trinomial
  generating Laurent polynomial `(T (-1) + 1 + T 1) ^ D`.
- `PaperLib.Combinatorics.Enumerative.Motzkin`, `Lukasiewicz`, `Sqrt`, &
  `PaperLib.RingTheory.PowerSeries.ContinuedFraction`: Motzkin/Łukasiewicz path bijections,
  formal square roots, and infinite formal Jacobi continued fractions.
- `PaperLib.Combinatorics.Words.InfiniteWord`: subexponential root-limit machinery for
  `lim_{D → ∞} R_D^{1/D} = 2`.

## Section-to-Module Mapping

| Module | Paper Sections | Key Declarations |
|:--- |:--- |:--- |
| `Tree.lean` | Sec. 2, Sec. 4 intro | `TreeVertex`, `trinomialDigraph`, `TrinomialWalk`, `WalksAt`, `PosWalksAt`, `card_eq_three_pow`, `pathPrec`, `lowestPosPath`, `highestPosPath` |
| `RawDFS.lean` | Sec. 3, App. A–B, App. F | `genCombDFS`, `mem_genCombDFS_iff`, `genCombDFS_sorted`, `dfsVisitCount_eq`, `dfsOutputCost_le`, `genCombHashing`, `genCombHashing_fst_eq`, `upSteps`, `downSteps`, `staySteps`, `parity_staySteps`, `exists_walk_with_staySteps` |
| `RawEnum.lean` | Sec. 4, App. C, App. F | `initPosSeq`, `computeTickDown`, `tickStepSeq`, `recursionFreeGen`, `mem_recursionFreeGen_iff`, `recursionFreeGen_sorted`, `recursionFreeGen_length`, `recursionFreeGen_eq_reverse_filter_dfs`, `staySteps_highestPosPath_eq_zero_or_one` |
| `Excursions.lean` | Sec. 4, App. E–F | `IsExcursionInterval`, `excursionIntervals`, `lockFlag`, `flippableExcursions`, `flipWalk`, `flipWalkFamily`, `card_flipWalkFamily`, `WalksAt_eq_biUnion_flipWalkFamily`, `WalksAt_eq_biUnion_reflect_flipWalkFamily`, `exampleFlippedWalks_spec` |
| `Cardinality.lean` | Sec. 3, Sec. 5.1, App. G | `kMinus`, `kPlus`, `cardRange`, `VisitCounts`, `cardMap`, `cardSet`, `PosCardSet`, `MixedCardSet`, `pathQuotEquivCardSet`, `IsLegalReordering`, `cardMap_eq_iff_exists_isLegalReordering`, `cardPrec` |
| `PositiveSeed.lean` | Sec. 5.1, App. H–I | `maxPosSeed`, `cardMap_highestPosPath_eq_maxPosSeed`, `PosAdmissible`, `mem_PosCardSet_iff_posAdmissible`, `cardPrec_maxPosSeed_of_ne`, `posTrunc`, `posTruncEquiv`, `cardPrec_iff_posTrunc_reverse` |
| `MassLayers.lean` | Sec. 5.1, App. J–K | `posLayerIndex`, `availSlots`, `posLayer`, `posLayerEquivWeakComp`, `card_posLayer`, `cardPrec_posLayer_iff_lex`, `betaTerm`, `deltaEven`, `binomZ`, `card_PosCardSet_eq_closed_form`, `card_cardSet_eq_one_of_eq`, `card_cardSet_eq_of_eq_sub_one` |
| `Symmetry.lean` | Sec. 5.1, App. L | `walksAtEquivReflect`, `cardReflect`, `card_WalksAt_neg`, `card_cardSet_neg`, `card_PosCardSet_eq_sub_two`, `card_MixedCardSet_eq_sub_two`, `card_cardSet_eq_sub_two`, `SupportAdmissible`, `mem_cardSet_iff_supportAdmissible_and_support`, `c_zero_ge_of_mem_MixedCardSet` |
| `StageReduction.lean` | Sec. 5.1, App. D | `maxStage`, `stageBlock`, `stageBlock_disjoint`, `cardSet_eq_biUnion_stageBlock`, `stageSeed`, `shiftAndReseed`, `stagePositiveMap`, `stageBlockEquivPosCardSet`, `cardPrec_stagePositiveMap_iff`, `card_cardSet_eq_dynamic`, `card_cardSet_seven_two` |
| `TupleEnumerator.lean` | Sec. 5.1, App. D | `weakCompListDesc`, `buildStageLayerTuple`, `genStageTuples`, `genUniqueComb`, `mem_genUniqueComb_iff`, `genUniqueComb_sorted`, `genUniqueComb_nodup`, `length_genUniqueComb` |
| `EulerTrail.lean` | Sec. 5.2, App. M | `transitionMultigraph`, `eulerTrailSeqs`, `pathOfReindexedSuccessors_mem_eulerTrailSeqs`, `card_eulerTrailSeqs_eq` |
| `TransitionMatrix.lean` | Sec. 5.2, App. M | `cutImbalance`, `uCount`, `dCount`, `hCount`, `feasibleCrossings`, `trinomialTransMatrix`, `outLaplacianMatrix_trinomial_apply`, `card_isInArborescence_trinomial`, `det_submatrix_outLaplacianMatrix_trinomial` |
| `DegeneracyFormula.lean` | Sec. 5.2, App. M | `pathDegeneracy`, `crossingOfWalk`, `pathDegeneracy_eq_explicit_sum_rat`, `pathDegeneracy_eq_det_sum_rat`, `sum_pathDegeneracy_eq_card_WalksAt`, `card_WalksAt_eq_laurent_coeff`, `sum_walk_posProj_eq_sum_pathDegeneracy`, `mean_walk_posProj_eq_degeneracy_mean`, `pathDegeneracy_witnessCounts40` |
| `Complexity.lean` | Sec. 6, Sec. 7 | `tupleFullLen`, `card_PosCardSet_eq_paired_sum`, `choose_le_card_cardSet`, `binom_sum_le_real`, `card_cardSet_le_real`, `layerHeaderCount_le`, `residualPartialStates_le`, `enumWordRamOps_bounds`, `enumWordRamOps_le_binom_sum`, `enumWordRamOps_le_twelve_mul`, `enumWorkingMemory_le`, `worstCaseWordRamOps`, `worstCaseWordRamOps_le_twelve_mul`, `tendsto_worstCaseWordRamOps_root`, `cardSet_four_eval`, `walksAt_four_eval_and_sum`, `cardSet_seven_eval`, `walksAt_seven_eval_and_peak_shift` |
| `MotzkinSpecialization.lean` | Sec. 8.1, App. N | `posWalksEquivMotzkinPath`, `posWalksAtDecompEquiv`, `card_PosWalksAt_zero_eq_motzkin`, `card_PosWalksAt_zero_eq_sum_choose_catalan`, `motzkinWalkSeries`, `two_mul_X_sq_mul_motzkinWalkSeries_eq_sub_posSqrt`, `motzkinHorizSeries`, `two_mul_X_sq_mul_motzkinHorizSeries_eq_sub_posSqrt`, `coeff_motzkinHorizSeries_eq_sum_choose_catalan`, `map_eval_zero_motzkinHorizSeries` |
| `OccupationJFraction.lean` | Sec. 8.2, App. N | `occTailWeight`, `occFullWeight`, `occTailSeries`, `occProfileSeries`, `occTailSeries_eq`, `occTailSeries_eq_inverse`, `occProfileSeries_eq_cfLimit`, `coeff_occProfileSeries_eq_coeff_cfConv`, `coeff_occProfileSeries_eq_sum_degeneracy`, `mvcoeff_coeff_occProfileSeries_eq_pathDegeneracy`, `map_evalOne_occProfileSeries`, `motzkin_eq_sum_pathDegeneracy`, `coeff_four_occProfileSeries_int` |

## Building and Checking

From the repository root:

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2510_02727'
```
