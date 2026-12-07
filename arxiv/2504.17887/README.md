# Searching in Trees with $k$-Up-Modular Cost Functions (`arXiv:2504.17887`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Michał Szyfelbein, *"Searching in trees with $k$-up-modular cost functions"* (`arXiv:2504.17887`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Searching in trees with $k$-up-modular cost functions*
- **Author(s)**: Michał Szyfelbein
- **Copyright**: \Copyright{Michał Szyfelbein}
- **Source**: https://arxiv.org/abs/2504.17887 (`arXiv:2504.17887v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Every compiled definition, observation, lemma, corollary, and theorem in `main.tex`—including the linear-time optimal uniform-cost vertex-ranking algorithm (`Corollary vertexRankingCorollary`) and the quasipolynomial-time approximation scheme (`Theorem QPTAS`)—is proved from first principles in Lean 4 under standard Lean axioms, inside `namespace Papers.arxiv_2504_17887`.

Time complexity of all algorithms (`rankingBasedDT`, `qptasDT`, `createDecisionTree`, and `parametrizedSearchDT`) is tracked explicitly using `Cslib.Algorithms.Lean.TimeM ℕ` from `Cslib`, built on `Mathlib` finite graphs and trees (`SimpleGraph.IsTree`).

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Observation `basicBoundsOnCost` (`main.tex:223-225`) | `Papers.arxiv_2504_17887.basicBoundsOnCost` | `BasicProperties.lean` |
| Section 2.3 equivalence (`main.tex:241`) | `Papers.arxiv_2504_17887.isKUpModular_one_iff_isUpMonotonic` | `BasicProperties.lean` |
| Corollary `vertexRankingCorollary` (`main.tex:274-276`) | `Papers.arxiv_2504_17887.vertexRankingCorollary`, `Papers.arxiv_2504_17887.rankingBasedDT_spec` | `VertexRanking.lean` |
| Lemma `subtreeOptLemma` (`main.tex:293-295`) | `Papers.arxiv_2504_17887.subtreeOptLemma` | `BasicProperties.lean` |
| Theorem `QPTAS` (`main.tex:300-302`) | `Papers.arxiv_2504_17887.qptas`, `Papers.arxiv_2504_17887.qptasDT_spec` | `QPTAS.lean` |
| Observation `heavymodulesetsize` (`main.tex:306-311`) | `Papers.arxiv_2504_17887.heavyModuleSetSize` | `BasicProperties.lean` |
| Observation `subtreeKUpModularity` (`main.tex:313-318`) | `Papers.arxiv_2504_17887.subtreeKUpModularity` | `BasicProperties.lean` |
| Observation `subtreePartialDt` (`main.tex:320-322`) | `Papers.arxiv_2504_17887.subtreePartialDt` | `PartialDT.lean` |
| Observation `neighborsPathObservation` (`main.tex:324-335`) | `Papers.arxiv_2504_17887.neighborsPathObservation` | `PartialDT.lean` |
| Lemma `baseOfRecursion` (`main.tex:340-363`) | `Papers.arxiv_2504_17887.baseOfRecursion` | `VertexRanking.lean` |
| Observation `CostDZinTObservation` (`main.tex:378-380`) | `Papers.arxiv_2504_17887.costDZinTObservation` | `AuxTreeSize.lean` |
| Lemma `auxTreeSizeLemma` (`main.tex:388-399`) | `Papers.arxiv_2504_17887.auxTreeSizeLemma`, `Papers.arxiv_2504_17887.auxTreeSizeLemma_of_isKUpModular` | `AuxTreeSize.lean` |
| Lemma `auxTreeCostLemma` (`main.tex:402-420`) | `Papers.arxiv_2504_17887.auxTreeCostLemma` | `AuxTree.lean` |
| Lemma `heavygroupcostlemma` (`main.tex:422-438`) | `Papers.arxiv_2504_17887.heavyGroupCostLemma` | `AuxTree.lean` |
| Lemma `costofthesolution` (`main.tex:443-476`) | `Papers.arxiv_2504_17887.costOfTheSolution` | `MainAlgorithm.lean` |
| Theorem `parametrizedAlgorithm` (`main.tex:479-503`) | `Papers.arxiv_2504_17887.parametrizedAlgorithm`, `Papers.arxiv_2504_17887.parametrizedSearchDT_spec`, `Papers.arxiv_2504_17887.parametrizedAlgorithm_of_four_le` | `MainAlgorithm.lean` |

## Module Structure

- `Papers/arxiv_2504_17887/Defs.lean`: Tree subtrees (`IsSubtreeSet`), connected components (`compOf`, `compSets`), neighborhoods (`neighborsIn`), decision trees (`SearchTree`, `IsDecisionTree`, `IsPartialDecisionTree`), costs (`SearchTree.cost`, `optCost`), heavy modules (`heavyModules`), up-modularity (`upModularity`, `IsKUpModular`), and up-monotonicity (`IsUpMonotonic`).
- `Papers/arxiv_2504_17887/BasicProperties.lean`: Tree separation, centroid theorem, `basicBoundsOnCost`, `isKUpModular_one_iff_isUpMonotonic`, `heavyModuleSetSize`, `subtreeKUpModularity`, and `subtreeOptLemma`.
- `Papers/arxiv_2504_17887/PartialDT.lean`: `subtreePartialDt`, `neighborsPathObservation`, `attachSubtree`, and batch attachment (`attachSubtreeList_spec`).
- `Papers/arxiv_2504_17887/VertexRankingOpt.lean`, `GreedyRanking.lean`, `VertexRankingSpine.lean`, `VertexRanking.lean`: Optimal vertex ranking, linear-time greedy ranking and spine construction in `TimeM ℕ`, `vertexRankingCorollary`, `rankingBasedDT`, and `baseOfRecursion`.
- `Papers/arxiv_2504_17887/ClusterDecomp.lean`: Balanced 2-boundary cluster tree decomposition (`Cluster1`, `Cluster2`, `RootCluster`, `exists_balanced_rootCluster`).
- `Papers/arxiv_2504_17887/AuxTreeGraph.lean`, `AuxTreeSize.lean`, `AuxTree.lean`: Median-closed auxiliary trees (`auxTreeGraph`), vertex sets `𝒳`, `𝒴`, `𝒵` (`auxSetX`, `auxSetY`, `auxSetZ`), `auxTreeSizeLemma`, `costDZinTObservation`, `auxTreeCostLemma`, `auxTree_comp_atMostOneHeavy`, and `heavyGroupCostLemma`.
- `Papers/arxiv_2504_17887/QPTASCore.lean`, `QPTASPlans.lean`, `QPTASComb.lean`, `QPTASComb2.lean`, `QPTASComb3.lean`, `QPTASDPDefs.lean`, `QPTASDP.lean`, `QPTASAncestry.lean`, `QPTASComplete1.lean`, `QPTASComplete2.lean`, `QPTASComplete3.lean`, `QPTASComplete.lean`, `QPTAS.lean`: Full self-contained QPTAS (`qptasDT`, `qptasDT_spec`, `qptas`) via 2-boundary cluster DP and geometric budget search in `TimeM ℕ`.
- `Papers/arxiv_2504_17887/MainAlgorithm.lean`: Algorithm 1 (`createDecisionTree`), top-level normalized wrapper (`parametrizedSearchDT`), `costOfTheSolution`, `parametrizedAlgorithm`, `parametrizedAlgorithm_of_four_le`, and concrete 5-vertex `k = 2` non-monotonic witness (`nondegenerate_witness_k2_nonmonotonic`).
- `Papers/arxiv_2504_17887.lean`: Package export umbrella.

## Conventions and Modeling Choices

- **Explicit running-time model**: All algorithmic runtime bounds are formalized in `Cslib.Algorithms.Lean.TimeM ℕ`, counting explicit operational steps via `TimeM.tick` and composing via monadic bind.
- **Unnormalized input in `parametrizedAlgorithm`**: Following the paper's normalization reduction (`main.tex:222`), `parametrizedSearchDT` normalizes any positive cost function `c : V → ℝ` internally by `cMax = max_{v ∈ S_T} c(v)`, so `parametrizedAlgorithm` requires only `∀ v ∈ S_T, 0 < c v` and `IsKUpModular T S_T c k`.
- **Small-tree edge cases (`n ∈ {1, 2, 3}`)**: For `n ≥ 4`, `Real.logb 2 (Real.logb 2 n) ≥ 1 > 0` and `parametrizedAlgorithm_of_four_le` yields the exact bound `(4 * Real.logb 2 (Real.logb 2 n) + 6) * optCost T S_T c`. In the universal statement `parametrizedAlgorithm` covering all finite trees (`n ≥ 1`), the factor is written `4 * max (Real.logb 2 (Real.logb 2 n)) 0 + 6` so it remains well-defined and valid even when `log₂(log₂ n) ≤ 0` (`n ≤ 3`).
- **Concrete non-degenerate witness**: `nondegenerate_witness_k2_nonmonotonic` exhibits a 5-vertex path graph with normalized positive costs `(1, 1/2, 1/4, 1/2, 3/4)` that is strictly `2`-up-modular, not up-monotonic (`¬ IsUpMonotonic`), and has nonempty heavy modules at `a = 1/2`.
