# Bingo: Radix-based Bias Factorization for Random Walk on Dynamic Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, correctness theorems,
complexity bounds, and algorithmic extensions in *Bingo: Radix-based Bias Factorization for
Random Walk on Dynamic Graphs* (`arXiv:2504.10233`), proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Bingo: Radix-based Bias Factorization for Random Walk on Dynamic Graphs*
- **Author(s)**: Pinhuan Wang, Chengying Huan, Zhibin Wang, Chen Tian, Yuede Ji, Hang Liu
- **Copyright**: Copyright © 2025 Pinhuan Wang, Chengying Huan, Zhibin Wang, Chen Tian, Yuede Ji, Hang Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.10233 (`arXiv:2504.10233v1`); DOI: https://doi.org/10.1145/3689031.3717456
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, equations, correctness theorems, data-structure invariants,
complexity bounds, and algorithmic extensions from Sections 2, 4, 5, and 8.2 of
`main.tex` are formalized with zero `sorry`s under standard Lean
axioms. Section 6 (GPU CUDA/C++ implementation benchmarks and dataset evaluations) and Section 7
(related-work prose) are empirical/descriptive and contain no mathematical theorems.

## Module Structure and Source Correspondence

| Module | Source section (`main.tex`) | Key Lean declarations (`Papers.arxiv_2504_10233.*`) |
| :--- | :--- | :--- |
| `Defs.lean` | §2.1 Definition 1 (`L220-222`), §2.2 Eq. (1) (`L235-242`), §2.3 Eq. (2) (`L250-253`), §4.1 Eqs. (3)–(6) (`L307-336`) | `DynamicGraph`, `DynamicWeightedGraph`, `DynamicWeightedGraph.randomWalk`, `node2vecFactor`, `node2vec_edist_cases`, `node2vecMarkovChain`, `targetPMF`, `targetNNRealPMF`, `radixDecomp`, `popcount`, `bitWidth`, `radixGroup`, `groupWeight`, `interGroupPMF`, `intraGroupPMF`, `bingoPMF`, `intraGroupPMF_apply_eq_bitand_div` |
| `Correctness.lean` | §4.1 Theorem (Correctness) (`L340-354`), Running Example (`L364-368`), §2.3 Monte Carlo Baselines (`L265-270`) | `bingoPMF_eq_targetPMF`, `bingo_correctness_real`, `DynamicWeightedGraph.bingoMarkovChain_eq_randomWalk`, `DynamicWeightedGraph.bingoMarkovChain_pow_eq`, `AliasTable`, `AliasTable.exists_of_weights`, `AliasTable.samplePMF_eq_targetNNRealPMF`, `bingoAliasPMF_eq_targetPMF`, `exists_bingo_aliasTable`, `its_sampling_eq_targetPMF`, `weightedRejectionOutputPMF_eq_targetNNRealPMF`, `weightedRejection_expectedTrials`, `runningExample_bingo_witness` |
| `Streaming.lean` | §4.2 Streaming Updates (`L375-410`), §4.4 Complexity Analysis (`L439-480`), §5.2 Parallel Batched Updates (`L575-577`) | `BingoState`, `BingoState.Valid`, `BingoState.samplingPMF_eq_targetPMF`, `BingoState.Valid.insertEdge`, `BingoState.insertEdge_modifiedGroups_card`, `BingoState.insertEdge_samplingPMF_eq`, `BingoState.Valid.deleteEdge`, `BingoState.deleteEdge_modifiedGroups_card`, `BingoState.deleteEdge_samplingPMF_eq`, `BingoState.Valid.invIndexSpace_eq`, `BingoState.Valid.intraGroupSpace_eq_sum_popcount`, `BingoState.Valid.totalSpace_le_of_popcount_le`, `BingoState.Valid.totalSpace_le`, `card_tailSurvivors_eq`, `card_frontDeleted_eq_card_tailSurvivors`, `frontDeleted_lt_tailSurvivors`, `twoPhaseDeleteSwap`, `twoPhaseDeleteSwap_injective`, `twoPhaseDeleteSwap_range`, `twoPhaseDeleteSwap_uniformPMF`, `streaming_runningExample_witness` |
| `Extensions.lean` | §4.3 Floating-Point Biases (`L413-432`), §4.4 FP Complexity (`L445`), §5.1 Adaptive Groups Eq. (9) (`L488-554`), §8.2 Arbitrary Radix Bases (`L956-975`) | `fpIntPart`, `fpDecPart`, `fpBingoPMF`, `fpBingoPMF_eq_targetNNRealPMF`, `fpExpectedIntraTrials_lt_two`, `fpExpectedIntraTrials_origBias_lt_two`, `fp_ratio_lt_inv_card_of_scale_ge`, `fpExpectedIntraTrials_lt_two_of_scale_ge`, `fpExample_witness`, `GroupKind`, `classifyGroup`, `classifyGroup_conditions_disjoint`, `denseGroupRejectionPMF_eq_intraGroupPMF`, `denseGroup_rejectionRate_lt`, `denseGroup_expectedTrials_lt`, `oneElementGroup_pure_eq_intraGroupPMF`, `largeBiasNeighbors`, `radixGroup_subset_largeBiasNeighbors`, `largeBiasNeighbors_anti`, `sparseGroup_index_space_le`, `radixDigit`, `radixSubgroup`, `arbitraryRadixBingoPMF`, `arbitraryRadixBingoPMF_eq_targetPMF`, `arbitraryRadixBingoPMF_base2_eq_bingoPMF`, `radixWidth_antitone`, `base4Example_witness` |

## Upstream Libraries Used

- `Mathlib.Probability.ProbabilityMassFunction.{Basic,Constructions,Monad}` (`PMF`, `PMF.ofFintype`, `PMF.bind`, `PMF.bindOnSupport`, `PMF.map`, `PMF.pure`)
- `Mathlib.Combinatorics.{Digraph,SimpleGraph}.{Basic,Metric}` (`Digraph`, `SimpleGraph`, `SimpleGraph.edist`)
- `Mathlib.Data.Nat.{Bitwise,Log}` (`Nat.land`, `Nat.testBit`, `Nat.log`)
- `Mathlib.Analysis.SpecificLimits.{Basic,Normed}` (`ENNReal.tsum_geometric`, `hasSum_coe_mul_geometric_of_norm_lt_one`)
- `Cslib.Probability.PMF` (`Cslib.Probability.PMF.uniformOfFinset`, `Cslib.Probability.PMF.uniformOfFintype`, `Cslib.Probability.PMF.uniformOfFintype_map_equiv`)
- `CslibFrontier.Probability.MarkovChain.Basic` (`Cslib.Probability.MarkovChain`)
