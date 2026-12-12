# Games as recursive coalgebras

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

Ryuya Hora, *Games as recursive coalgebras: A categorical view on the Nim-sum*, arXiv:2510.22886v3. The manuscript carries the arXiv non-exclusive distribution license. The Lean implementation uses Apache-2.0. [Source](https://arxiv.org/abs/2510.22886v3)

## Section map

All names below belong to `Papers.arxiv_2510_22886`.

| Source | Checked declarations | Module |
|---|---|---|
| Theorems 2.9 and 2.17, Proposition 2.15, Definitions 2.10, 2.13, 2.14 and 2.16 | `bouton_nim`, `grundy_conwaySum`, `previousWins_eq`, `conwaySum`, `mex`, `grundy` | [Nim](Papers/arxiv_2510_22886/Nim.lean), [Play](Papers/arxiv_2510_22886/Play.lean) |
| Definitions 3.4–3.5, Lemma 3.6, Proposition 3.7 | `IsHylo`, `IsRecursive`, `hylo_pre`, `hylo_post`, `reverseInitialTerminal` | [Recursion](Papers/arxiv_2510_22886/Recursion.lean) |
| Proposition 3.10, Definition 3.12, Theorem 3.14 | `recursive_iff_wellFounded`, `GameHom`, `gamesEquivalence` | [Main](Papers/arxiv_2510_22886/Main.lean) |
| Definition 3.17, Propositions 3.18, 3.26 and 3.31, Lemma 3.36 | `GameValue`, `algebraValue`, `fold_fusion`, `hfInitial`, `hfTerminal`, `natural_iff_algebra` | [Values](Papers/arxiv_2510_22886/Values.lean), [Recursion](Papers/arxiv_2510_22886/Recursion.lean) |
| Proposition 4.2, symmetric monoidal closed structure | `conwayMonoidal`, `conwaySymmetric`, `conwayLax`, `conwayClosed` | [Conway](Papers/arxiv_2510_22886/Conway.lean), [Closed](Papers/arxiv_2510_22886/Closed.lean) |
| Definition 4.6, Theorem 4.8, Lemmas 4.9 and 4.12 | `Decomposition`, `Dominates`, `unitalBoutonExists`, `terminalMonObjUnique`, `collapse_combine` | [Bouton](Papers/arxiv_2510_22886/Bouton.lean) |
| Proposition 4.14 | `boutonNimEquiv` identifies the canonical quotient for outcome with the xor monoid | [Nim](Papers/arxiv_2510_22886/Nim.lean) |
| Section 5, equation (6), Proposition C.2 | `mex_xor`, `range_mex` | [Play](Papers/arxiv_2510_22886/Play.lean) |
| Proposition A.1, construction and canonical uniqueness | `contextCon`, `quotientValue`, `minimumFactorization`, `minimum_unique` | [Factorization](Papers/arxiv_2510_22886/Factorization.lean) |
| Lemmas B.4, B.6, B.15, B.21 and B.22 | `range_isSubgame`, `generated_finite`, `preimage_isSubgame`, `generated_le`, `le_interior`, `gameEqualizer` | [Subgames](Papers/arxiv_2510_22886/Subgames.lean) |
| Proposition B.14 | `cofreeAdjunction` with labelled hereditarily finite sets | [Cofree](Papers/arxiv_2510_22886/Cofree.lean) |
| Proposition B.18 and the existence part of Corollary B.19 | `mono_iff_injective`, `epi_iff_surjective`, `imageFactorization`, `monoImageIso_fac` | [Images](Papers/arxiv_2510_22886/Images.lean) |
| Proposition C.1 | `hylo_id_iff`, with uniqueness from `IsRecursive` | [Recursion](Papers/arxiv_2510_22886/Recursion.lean) |
| Examples 2.5, 2.7, 3.21–3.24, Corollary 3.25, Appendix C | `subtraction_outcome`, `outcome_petals`, `ended_iff`, `birthday`, `miserePrevious`, `remoteness`, `remoteness_petals`, `xem_range` | [Examples](Papers/arxiv_2510_22886/Examples.lean) |
| Theorem 3.15, Lemmas B.2, B.7, B.8, Theorem B.9, Corollaries B.10–B.12 | `gameCategoryProperties`, `strictColimitOptions`, `finiteColimit`, `game_presentable_iff`, `locallyFinitelyPresentableGames`, `closedOfProductLift` | [Finite](Papers/arxiv_2510_22886/Finite.lean), [Presentable](Papers/arxiv_2510_22886/Presentable.lean), [Closed](Papers/arxiv_2510_22886/Closed.lean) |
| Examples 4.3, 4.11 and 4.15 | `selectiveMonoidal`, `selectiveClosed`, `selective_outcome`, `selectiveBoutonEquiv`, `conwaySum_miniature_options`, `selectiveSum_miniature_options` | [Nim](Papers/arxiv_2510_22886/Nim.lean), [Selective](Papers/arxiv_2510_22886/Selective.lean) |
| Propositions 5.2 and 5.4 | `bouton_algebra_rule`, `partisanTerminal`, `partisan_terminal_options` | [AlgebraRule](Papers/arxiv_2510_22886/AlgebraRule.lean), [Partisan](Papers/arxiv_2510_22886/Partisan.lean) |
| Examples A.2 and A.3 | `imaginaryQuotientEquiv`, `syntactic_eq` | [Contexts](Papers/arxiv_2510_22886/Contexts.lean) |
| Corollary B.19, Propositions B.23 and B.26 | `epi_mono_orthogonal`, `positionsComonadic`, `gameClassifier` | [Comonadic](Papers/arxiv_2510_22886/Comonadic.lean), [Classifier](Papers/arxiv_2510_22886/Classifier.lean) |
| Examples 2.6, 3.35 and Remark 3.38 | `binary_winning_moves`, `collapse_heap_options`, `terminalValueEquiv`, `boolean_algebra_count` | [Examples](Papers/arxiv_2510_22886/Examples.lean), [Values](Papers/arxiv_2510_22886/Values.lean) |
| Section 5.4.2 | `circularSubgame` embeds the four-heap nested sum into CN(6,2) | [Circular](Papers/arxiv_2510_22886/Circular.lean) |
| Remark B.17 and B.20 | `reach_antisymmetric`; the classifier gives Mathlib's regular-mono instance | [Examples](Papers/arxiv_2510_22886/Examples.lean), [Classifier](Papers/arxiv_2510_22886/Classifier.lean) |
| Appendix B.3.4 and Figure 16 | `starHomEquiv`, `starsIsProduct`, `star_hom_count`, `star_stirling_identity`, `figure_sixteen_counts` | [Stars](Papers/arxiv_2510_22886/Stars.lean), [StarCounts](Papers/arxiv_2510_22886/StarCounts.lean) |
| Remark B.27 | `star_flip_orbits` counts six orbits; `star_product_not_left_adjoint` uses the coequalizer of the two-leaf transposition to disprove cartesian closedness | [StarQuotient](Papers/arxiv_2510_22886/StarQuotient.lean) |

## Formalization Notes

We treat the unital case. In Definition 4.6, read submonoids as containing the ambient identity and monoid homomorphisms as preserving it. Condition (3) requires the comparison map $q$ to be surjective. Conditions (1) and (2) do not require the competing game value to be surjective. The two paths from the intermediate submonoid to the output set agree on the whole submonoid, including elements that no game position realizes. This is the last clause of `Dominates`.

For Theorem 4.8 we impose the nullary counterpart of decomposability on every candidate: the value at the state selected by the lax unit is the target identity. Then evaluation at the terminal game is a monoid homomorphism. The context quotient gives a surjection from the image submonoid of each competitor, with both the state map and the readout commuting as in the minimum diagram.

The nullary condition matters even for normal-play outcome under Conway addition. One may adjoin a fresh identity to any candidate and assign either outcome to this new element. Actual moves and values are unchanged, and binary decomposability still holds. A unital comparison from a submonoid must carry that new identity to the same identity in the proposed minimum. The two readouts are incompatible. The checked statements are `noMinimumWithoutUnitLaw` and its concrete instance `conway_noMinimum_v3`. [Definition 4.6 and Theorem 4.8](https://arxiv.org/html/2510.22886v3#S4.SS2.SSS1)

The category of games, its option maps, and labelled-tree models are particular to the paper. The code uses Mathlib's finite-set functor, endofunctor (co)algebras, monoidal categories and functors, monoid objects, congruence quotients, finite sets, and bitwise xor. The implementation uses only the standard Lean axioms. The xor calculation is for ordinary natural numbers. Proposition 4.14 is instantiated in the universe of small games. Each positive number of heaps in Theorem 2.9 and also the empty tuple are covered.

The non-unital operations of Examples 4.4 and 4.16 are outside the unital scope. Section 5's questions are research questions. The positive assertions checked in that section include its two propositions, the mex identity and the circular Nim subgame. Literature comparisons, historical remarks and suggested generalizations are discussed in the paper.
