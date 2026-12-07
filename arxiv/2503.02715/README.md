# Bounds for $k$-Centers of Point Sets Under $L_\infty$-Bottleneck Distance

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Mats Bierwirth, Julia Hütte, Patrick Schnider, and Bettina Speckmann, *"Bounds for $k$-centers of point sets under $L_{\infty}$-bottleneck distance"* (`arXiv:2503.02715`).

## Source & Attribution

- **Title**: *Bounds for k-centers of point sets under $L_{\infty}$-bottleneck distance*
- **Author(s)**: Mats Bierwirth, Julia Hütte, Patrick Schnider, Bettina Speckmann
- **Copyright**: Copyright © 2025 Mats Bierwirth, Julia Hütte, Patrick Schnider, Bettina Speckmann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.02715 (`arXiv:2503.02715v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Correspondence with Source Paper (`main.tex`)

| Paper Item | Source Location | Lean Declaration (`namespace Papers.arxiv_2503_02715`) | Module |
| :--- | :--- | :--- | :--- |
| Definition 1.1 (Satisfiability of chains) | `main.tex:71-73` | `SatisfiesChain`, `SatisfiesByOne`, `SatisfiableByOne`, `SatisfiableByK`, `PairwiseSatisfiable` | `Defs.lean` |
| Helly's theorem for $L_\infty$-balls in $\mathbb{R}^2$ | `main.tex:78, 153` | `helly_boxes_plane` | `Defs.lean` |
| Theorem 2.1 ($m!$ upper bound) | `main.tex:86-88` | `satisfiableByK_factorial_of_pairwiseSatisfiable` | `UpperBound.lean` |
| Lemma 2.2 (Matching orderings $\implies d_\infty \le 2\delta$) | `main.tex:92-94` | `dist_le_two_mul_of_same_chainPerm` | `UpperBound.lean` |
| Theorem 3.1 (Exponential lower bound $\Omega(e^{m/(27+\varepsilon)})$) | `main.tex:117-119` | `exists_lower_bound_placement` | `LowerBound.lean` |
| Lemma 4.1 (Restaurant graph colorful clique partition) | `main.tex:148-150` | `restaurantGraph`, `HasColorfulCliquePartition`, `satisfiableByOne_iff_hasColorfulCliquePartition` | `Defs.lean` |
| Theorem 4.2 ($O(n^3)$ algorithm & $\mathrm{P}$ membership for $m = 2$) | `main.tex:158-160` | `twoStoreContraction_correct`, `twoStoreContraction_steps_le`, `twoStoreLanguage_inP` | `TwoStoreAlgorithm.lean` |
| Open Question 4.3 (Constant $m$ complexity) | `main.tex:176-178` | `ConstStorePolyTimeQuestion` | `TwoStoreAlgorithm.lean` |
| Theorem 4.4 ($\mathrm{NP}$-completeness for $n = 3$) | `main.tex:182-184` | `threeChainLanguage_inNP`, `threeChainLanguage_isNPHard`, `threeChainLanguage_isNPComplete`, `exactThreeSATToThreeChain_pairwiseSatisfiable` | `HardnessEncoding.lean`, `HardnessFlatLayout.lean`, `HardnessComplexity.lean` |

## Module Structure

- `Papers/arxiv_2503_02715.lean`: Top-level re-export module for `Papers.arxiv_2503_02715`.
- `Papers/arxiv_2503_02715/Defs.lean`: Core definitions (Definition 1.1), $L_\infty$-plane metric identities, Helly's theorem for axis-aligned boxes (`helly_boxes_plane`), restaurant graph, **Lemma 4.1**, and non-degenerate witness (`exists_nondegenerate_restaurantGraph_witness`).
- `Papers/arxiv_2503_02715/UpperBound.lean`: Coordinate-sorting permutations (`xOrderPerm`, `yOrderPerm`, `chainPerm`), **Lemma 2.2**, **Theorem 2.1**, and non-degenerate witness (`exists_upperBound_nondegenerate_witness`).
- `Papers/arxiv_2503_02715/LowerBound.lean`: Shifted 6-point $C_6$ city construction (`cityPoint`), probabilistic triple-separation bound (`choose_three_mul_seven_ninths_lt_one`, `exists_triple_separating_coloring`), and **Theorem 3.1**.
- `Papers/arxiv_2503_02715/TwoStoreAlgorithm.lean`: Exact forced-pair contraction algorithm (`runContraction`), correctness and $O(n^3)$ step count (**Theorem 4.2**), Turing-machine `Cslib.Complexity.P` proof via auxiliary forced-pair graph reachability (`twoStoreLanguage_inP`), **Open Question 4.3** (`ConstStorePolyTimeQuestion`), and positive/negative witnesses (`exists_twoStoreLanguage_witness`).
- `Papers/arxiv_2503_02715/HardnessSat.lean`: Variable indexing from `Cslib.Logic.PL.CNF ℕ` (`ExactThreeSAT`) into bounded `ThreeCNF` (`cnfToThreeCNF`) and uniform planar grid 3-SAT with irreducible 18-clause 4-corner crossover (`PlanarGrid`, `crossCellSatisfied_iff`, `threeCNFToPlanarGrid_sat_iff`).
- `Papers/arxiv_2503_02715/CycleClauseSystem.lean`: Abstract geometric `CycleClauseSystem` engine (`zLinf`, `ArmPort`, `GadgetClause`, `CycleClauseSystem.pairwiseSatisfiable`, `CycleClauseSystem.satisfiableByOne_iff`).
- `Papers/arxiv_2503_02715/PieceEngine.lean`: Kernel-friendly `ℕ × ℕ` rectilinear piece and bounding-box engine (`LoopPiece`, `checkLoopCycle_sound`, `checkTwoLoopsDisjoint_sound`, `checkOrangeDisjointLoop_sound`, `checkOrangeHitsUnique_forces_lit`).
- `Papers/arxiv_2503_02715/PieceBlocks.lean`: Disjoint-block overrides and permutation lifting (`SlotBlock`, `overrideBlocks`, `PermBlock`, `composePermBlocks`, constructive `permOfList`), `ArmWindow`, and local clause checkers (`checkClause2_sound`, `checkClause3_sound`).
- `Papers/arxiv_2503_02715/HardnessTemplatePieces.lean`: Concrete coordinates and kernel-verified (`by decide`) cycle validity, exact half-lengths, and exact bounding boxes for all 18 rectilinear variable-cycle templates (`TemplateId`).
- `Papers/arxiv_2503_02715/HardnessTemplates.lean`: Local cell and top-clause environments (`CellSlot`, `TopSlot`, `cellEnv_disjoint`, `topEnv_disjoint`) and kernel-verified (`by decide`) validity, clause matching, `o₁` isolation, and marked-slot uniqueness for all 45 local clause gadgets (`18` `cross`, `6` `tapPos`, `6` `tapNeg`, `4` `pass`, `11` `top`).
- `Papers/arxiv_2503_02715/HardnessTiling.lean`: Grid tiling of `GridVar G` at pitch `(3200, 4000)`, global cross-cycle disjointness (`gridVar_disjoint`), exact green-blue cycle adjacency (`gridVar_gb_adj_iff`), and `o₁` exterior separation (`cellO1_far_outside`, `topO1_far_outside`).
- `Papers/arxiv_2503_02715/HardnessClauses.lean`: Global clause record assembly (`allGlobalClauses`), pairwise marked-slot disjointness (`allGlobalClauses_pairwise_disjoint`), and `planarGridOrangeMap`.
- `Papers/arxiv_2503_02715/HardnessGeometry.lean`: Full `CycleClauseSystem` instantiation (`planarGridCycleSystem`) proving pairwise `20`-satisfiability and exact satisfiability equivalence with `PlanarGrid.Satisfiable`.
- `Papers/arxiv_2503_02715/HardnessDirectOrange.lean`: `O(1)`-neighbor local lookup characterization (`gridVarDirectOrangeNat`, `planarGridOrangeMap_eq_direct`) of the orange chain.
- `Papers/arxiv_2503_02715/HardnessEncoding.lean`: `ThreeChainInstance`, canonical binary encoding (`encThreeChain`), `threeChainLanguage`, and **$\mathrm{NP}$ membership** (`threeChainLanguage_inNP`).
- `Papers/arxiv_2503_02715/HardnessFlatLayout.lean`: Closed-form constant-block bijection (`gridSlotEquiv`), `planarGridToThreeChain`, `exactThreeSATToThreeChain`, pairwise satisfiability (`exactThreeSATToThreeChain_pairwiseSatisfiable`), and reduction equivalence (`exactThreeSATToThreeChain_mem_iff`).
- `Papers/arxiv_2503_02715/HardnessComplexity.lean`: Turing-machine polynomial-time computability (`computableInPolyTime_exactThreeSATToThreeChain`), polynomial-time reduction (`polyTimeReducible_exactThreeSAT_threeChain`), unconditional $\mathrm{NP}$-hardness and $\mathrm{NP}$-completeness (**Theorem 4.4**, `threeChainLanguage_isNPHard`, `threeChainLanguage_isNPComplete`), and separating witnesses (`exists_threeChainLanguage_witness`).

## Upstream Reuse

The complexity-theoretic proofs in `TwoStoreAlgorithm.lean`, `HardnessSat.lean`, `HardnessEncoding.lean`, `HardnessFlatLayout.lean`, and `HardnessComplexity.lean` reuse the upstream `CslibFrontier` multi-tape Turing-machine complexity library:

- `CslibFrontier.Computability.Complexity.Classes.{P,NP,NP.Witness}` and `CslibFrontier.Computability.Complexity.Reduction`: `Cslib.Complexity.P`, `Cslib.Complexity.NP`, `Cslib.Complexity.NPHard`, `Cslib.Complexity.NPComplete`, `Cslib.Complexity.PolyTimeReducible`, `Cslib.Complexity.mem_NP_of_check`, and `Cslib.Complexity.NPHard.trans`.
- `CslibFrontier.Computability.Complexity.Problems.{ExactThreeSAT,SAT.PolyTime}`: `Cslib.Logic.PL.CNF`, `Cslib.Complexity.ExactThreeSAT`, `Cslib.Complexity.ExactThreeSAT_npHard`, `Cslib.Complexity.encCNF`, and polynomial-time CNF helpers.
- `CslibFrontier.Computability.Machines.Turing.MultiTape.{Encodings,Complexity.PolyTime}.*`: `Turing.MultiTapeTM.ComputableInPolyTime`, binary/unary/list/pair encodings (`encNat`, `encUnary`, `encBool`, `encBits`, `encPair`, `encList`), total decoders (`Decoder`), and polynomial-time arithmetic, list, bit-string, and bounded-growth iteration combinators.
