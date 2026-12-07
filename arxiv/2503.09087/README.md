# Shortest Circuits in Homology Classes of Graphs (`arXiv:2503.09087v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Shortest Circuits in Homology Classes of Graphs*
- **Author(s)**: Ye Luo
- **Copyright**: Copyright © 2025 Ye Luo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.09087 (`arXiv:2503.09087v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This folder contains a complete Lean 4 formalization of Ye Luo's paper *Shortest Circuits in Homology Classes of Graphs* (`arXiv:2503.09087v1`), built on Mathlib multigraphs (`Graph α β`), Serre graphs and cycle bases (`TauCeti.Combinatorics.Graph.Serre`), spanning trees and edge contraction (`PaperLib.Combinatorics.Graph`), and the directed Matrix-Tree and BEST theorems (`PaperLib.Combinatorics.MatrixTree`). All proofs are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

## Module Map

| Module | Paper Section | Key Contents |
|---|---|---|
| `Basic.lean` | Section 1 (`L139--143`) | `NoIsolatedVertices`, Serre orientations, `Circuit`, cyclic translations `Circuit.translate`, cycles `Circuit.Cycle` |
| `Homology.lean` | Section 1 (`L145--151`), Section 3 (`L254--256`) | `Chain1`, `dartDeg`, `vertexDeg`, `H1` (`D:homology`), `pathAb`, balancing lemma (`L:balancing`) |
| `Metrics.lean` | Section 1 (`L156--177`), Section 2 (`L196--204`) | `IsMetric`, `pathLength`, `l1Norm` (`D:L1`), `IsDirectionConsistent`, `Pr:HCDP`, length--norm bound (`L:ineq`) |
| `Lift.lean` | Section 2 (`L182--194`), Section 3 (`L245--247`) | `PartialOrient`, `suppGraph`, `alphaOrient`, `IsConnected`, `IsUniversal`, `IsFlow`, `liftGraph`, `liftDigraph` (`D:lift`), `L:dcc` |
| `Hierholzer.lean` | Section 3.1 (`L244--386`) | Algorithm 1 (`A:DCC`: `hierholzerDetect`), Theorem `T:DCC` (`nonempty_circuitSetOfClassLen_iff_isConnected`), `K_4` example (`E:K4-detect`, `F:K4`) |
| `BestTheorem.lean` | Section 3.2 (`L388--431`) | `weightedLaplacian`, `reducedWeightedLaplacian` (`D:laplacian`), `L:laplacian`, Generalized BEST Theorem (`T:BEST`: `generalized_best_theorem`), support-restriction Remark (`L425--427`), `K_4` count = 20 (`L429--431`) |
| `ShortestCircuit.lean` | Section 4 (`L433--592`) | Subgraph contraction `G|_H`, `IsSteinerTree`, `IsMinSteinerTree`, Algorithm 2 (`A:HSCDP`: `hsCdpDetect`), Theorem `T:HSCDP` (`hscdp_solves`, `isMinMetricCircuit_iff_lengthMetric_eq`) |
| `ShortestCircuitExamples.lean` | Section 4 (`L442--540`, `L593--596`) | Worked 9-vertex multigraph example (`F:Contraction`), contraction `G|_H`, star tree length 18 (`exC1`), and optimal Steiner tree length 16 (`exC2`) |
| `RoutingDoubling.lean` | Section 5 (`L599--638`, `L671--673`) | Partial orderings (`D:parital`: `partialOrientLe`, `chainLeRel`, `chainLe`, `chainUpperCone`), 1c-TRP (`Pr:1c-TRP`, `Pr:1c-TRP-new`), edge doubling (`D:doubling`: `doubledGraph`, `doubledOrient`, `taskMatrixLift`, `liftClosedWalkToCircuit`) |
| `Routing.lean` | Section 5 (`L639--678`) | Fundamental cycle basis of `H_1(\hat{G}, ℤ)` (`h1CycleBasis`), Algorithm 3 (`A:1cTRP`: `trpAlgorithm`), Theorem `T:1c-TRP` (`trp_solves_of_min_chain`, `trp_algorithm_solves`) |
| `RoutingExamples.lean` | Section 5 (`L680--682`) | Weighted `4`-cycle counterexample (`exTrpGraph`, `exTrpMinBeta`, `exTrp_algorithm3_not_optimal`) showing non-optimality when `β` is disconnected (`24 > 22`) |

## Main Results Correspondence

| Paper Item | Lean Declaration (`Papers.arxiv_2503_09087.*`) |
|---|---|
| Definition 1.1 (`D:homology`) | `H1`, `pathAb`, `Circuit.ab` |
| Problem 1.2 (`Pr:HCDP`) | `circuitSetOfClass`, `circuitSetOfClassLen`, `IsMinLengthCircuit`, `IsMinMetricCircuit` |
| Definition 2.1--2.3 (`D:lift`, `D:L1`) | `PartialOrient`, `alphaOrient`, `suppGraph`, `liftGraph`, `liftDigraph`, `IsFlow`, `l1Norm` |
| Lemma 2.4 (`L:ineq`) | `l1Norm_circuitAb_le_lengthMetric`, `l1Norm_pathAb_le_pathLength` |
| Lemma 3.1 (`L:dcc`) | `circuitSetOfClassLen_empty_of_lt`, `isDirectionConsistent_of_mem_circuitSetOfClassLen`, `isConnected_of_nonempty_circuitSetOfClassLen` |
| Lemma 3.2 (`L:balancing`) | `Circuit.ab_mem_H1`, `vertexDeg_pathAb_start`, `vertexDeg_pathAb_end`, `vertexDeg_pathAb_of_ne` |
| Algorithm 1 & Theorem 3.3 (`A:DCC`, `T:DCC`) | `hierholzerDetect`, `hierholzerDetect_mem`, `nonempty_circuitSetOfClassLen_iff_isConnected` |
| Example 3.4 (`E:K4-detect`, `F:K4`) | `k4Graph`, `k4Alpha`, `k4P1`, `k4P2`, `k4C`, `hierholzerRotate_k4P1`, `k4C_mem_circuitSetOfClassLen` |
| Definition 3.5 & Lemma 3.6 (`D:laplacian`, `L:laplacian`) | `weightedLaplacian`, `reducedWeightedLaplacian`, `IsUniversal.weightedLaplacian_eq_liftDigraph`, `IsUniversal.isFlow_iff_isBalanced` |
| Theorem 3.7 (`T:BEST`, Generalized BEST) | `card_circuitSetOfClassLen_eq_mul_eulerianCycleCount`, `generalized_best_theorem` |
| Remark 3.8 & Example 3.9 (`L425--431`) | `card_circuitSetOfClassLen_eq_best_on_suppGraph`, `liftEulerianCycleCount_k4Alpha_eq_48`, `card_circuitSetOfClassLen_k4Alpha_eq_20` |
| Definition 4.1 & Problem 4.3 (Contraction, Steiner Tree) | `contractEdges`, `contractProj_eq_iff_of_subgraph`, `IsSteinerTree`, `IsMinSteinerTree`, `exists_isMinSteinerTree` |
| Algorithm 2 & Theorem 4.4 (`A:HSCDP`, `T:HSCDP`) | `hsCdpDetect`, `hsCdpDetect_lengthMetric`, `hscdp_solves`, `isMinMetricCircuit_iff_lengthMetric_eq` |
| Examples 4.2 & 4.5 (`F:Contraction`, `L593--596`) | `exGraph`, `exAlpha`, `exContract`, `exT1`, `exC1`, `exT2`, `exC2`, `exC2_isMinLengthCircuit` |
| Definition 5.2 (`D:parital`) | `partialOrientLe`, `chainLeRel`, `chainLe`, `chainUpperCone`, `isPartialOrder_chainLe` |
| Problems 5.1 & 5.3 (`Pr:1c-TRP`, `Pr:1c-TRP-new`) | `IsTaskMatrix`, `walkTransitionCount`, `IsValidTrpWalk`, `IsOptimalTrpWalk` |
| Definition 5.4 (`D:doubling`) & Cycle Basis (`L639`) | `doubledGraph`, `doubledMetric`, `doubledOrient`, `taskMatrixLift`, `h1CycleBasis`, `h1CycleBasis_eq_fundamentalCircuit_ab` |
| Algorithm 3 & Theorem 5.5 (`A:1cTRP`, `T:1c-TRP`) | `trpAlgorithm`, `trp_solves_of_min_chain`, `trp_algorithm_solves` |
| Remark 5.6 (`L680--682`) | `exTrpGraph`, `exTrpMinBeta`, `exTrpMinBeta_not_isConnected`, `exTrp_algorithm3_not_optimal` |

## Scope

All definitions, lemmas, theorems, algorithms, remarks, and worked examples in the compiled TeX of `arXiv:2503.09087v1` are formalized inside `namespace Papers.arxiv_2503_09087` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Ye Luo, *Shortest Circuits in Homology Classes of Graphs*, `arXiv:2503.09087v1` (`DCC-arxiv.tex`).

1. **Section 4, Example (`L595`) — contracted endpoint label (`v_2` vs. `w_2`)**: When describing the Steiner tree $T$ in $G|_H$, the source prose refers to the edge corresponding to $e_{34} \in E(G)$ as connecting $w_1$ and $v_2$. Because $e_{34}$ links $v_3 \in V(H_1)$ and $v_4 \in V(H_2)$ (which contract to $w_1$ and $w_2$ respectively), `ShortestCircuitExamples.lean` models the actual graph incidence in $G|_H$ between `exW1` ($w_1$) and `exW2` ($w_2$).
2. **Section 5, Theorem 5.5 (`T:1c-TRP`) — non-trivial task matrix (`∃ u v, 0 < Q u v`)**: In `Routing.lean`, `trpWalkOfChain`, `trpAlgorithm`, `trp_solves_of_min_chain`, and `trp_algorithm_solves` include the non-emptiness hypothesis `hQ_ne : ∃ u v, 0 < Q u v`. When $Q = 0$, the starting vertex satisfies $\hat{v} \notin \supp(0)$, so the $\hat{v} \notin \supp(\alpha)$ branch of Algorithm 3 forces a positive-length walk (for example, length $2$ on $K_2$), whereas the empty walk of length $0$ is already valid. Adding `hQ_ne` excludes this degenerate $Q = 0$ edge case while preserving the full content of Theorem 5.5 for all nontrivial routing tasks.
