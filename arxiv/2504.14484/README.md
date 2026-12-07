# Digraphs of potential barriers: properties of their tree structure and algorithm for constructing minimum spanning forests

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Digraphs of potential barriers: properties of their tree structure and algorithm for constructing minimum spanning forests*
- **Author(s)**: Vasily Buslov
- **Copyright**: Copyright © 2025 Vasily Buslov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.14484 (`arXiv:2504.14484`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes V. A. Buslov's paper *Digraphs of potential barriers: properties of their tree structure and algorithm for constructing minimum spanning forests* (`arXiv:2504.14484v1`, snapshot dated `2025-04-22`, compiled from `main.tex`) inside `namespace Papers.arxiv_2504_14484`.

- **Axioms & completeness**: Every compiled definition, property, claim, proposition, theorem, corollary, concrete 3-vertex and 4-vertex example/counterexample, complexity bound, road-network effective-cost decomposition, and conductance/out-forest duality statement in the paper is formalized with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external axiomatized theorems.
- **Shared mathematical foundations**:
  - `PaperLib.Combinatorics.Digraph.EnteringForest` (`Digraph.IsEnteringForest`, `enteringRootFinset`, `enteringTreeFinset`, `replaceOutArcs`, `IsEnteringTreeOn`, `SimpleGraph.IsUndirTreeOn`, `SimpleGraph.orientToRootOn`, `SimpleGraph.enteringTreeOnEquivUndirTreeOn`)
  - `PaperLib.Optimization.Combinatorial.SpanningTree` (`SimpleGraph.kruskalFinset`, `SimpleGraph.Connected.kruskal_minimum_spanning_tree`)
  - `PaperLib.Combinatorics.Digraph.WeightedLaplacian` (`Matrix.outWeight`, `Matrix.inWeight`, `Matrix.outLaplacian`, `Matrix.IsWeightBalanced`)
  - `PaperLib.Combinatorics.Digraph.OutForest` (`Digraph.IsOutForest`)

## Module Map

| Module | Paper Sections | Key Contents |
|:--- |:--- |:--- |
| `Papers/arxiv-2504.14484.lean` | Umbrella export | Re-exports all modules of the formalization |
| `Papers/arxiv-2504.14484/Defs.lean` | Sections 1, 2.2, 3 | `arcWeightOn`, `arcWeight`, `enteringForestsK`, `phi`, `minEnteringForestsK`, `IsPseudoDescendant`, `IsDescendant`, `lambdaBullet`, `muBullet`, `muCirc`, `lambdaCirc` |
| `Papers/arxiv-2504.14484/SubsetMinima.lean` | Sections 2.1–2.2, 3 | `property1`, `property2`, `property3`, `theorem1`, `proposition1` |
| `Papers/arxiv-2504.14484/RelatedForests.lean` | Sections 4–5 | `property5`, `theorem2`, `corollary1`, `property4_forward`, `property4_backward`, `proposition2` |
| `Papers/arxiv-2504.14484/PotentialGraph.lean` | Section 6 | `undirWeight`, `undirForestsK`, `undirTreesOn`, `nu`, `barrierWeight`, `claim1`–`claim9`, `theorem3`, `theorem3_orient` |
| `Papers/arxiv-2504.14484/BarrierReduction.lean` | Sections 7.1, 7.4, 7.5 | `kruskal_barrier_minEnteringForest_one`, `root_min_potential_of_mem_minEnteringForestsK`, `enlargedGraph`, `enlargedPotentialWeight`, `enlargedBarrierWeight`, `enlargedBarrier_inf_eq` |
| `Papers/arxiv-2504.14484/MergeStep.lean` | Section 7.5 | `mergeTreeStep`, `mergeTreeStep_isDescendant`, `arcWeight_mergeTreeStep`, `mergeTreeStep_mem_minEnteringForestsK`, `enlarged_lambdaBullet_mergeTreeStep` |
| `Papers/arxiv-2504.14484/Algorithm.lean` | Sections 7.6–7.8, 8 | Enlarged-matrix recalculation, `componentEdgeFinset`, `reconstructEnteringForest_eq_self`, `IsAlgorithmStep`, `algorithmReachable_iff_mem_minEnteringForestsK`, `barrierForestIter_mem_minEnteringForestsK`, `isAlgorithmStep_edge_ssubset`, `barrierForestIter_edge_ssubset`, `O(N^2)`/`O(N^3)` counts |
| `Papers/arxiv-2504.14484/ExamplesAndStructure.lean` | Sections 7.2–7.3, 8, 9 | 3-vertex example (`example3_no_common_component_vertexSet`, `example3MinLoopOrientation_not_min`), forward/backward minimal-forest edge nesting, 4-vertex non-barrier counterexample (`non_barrier_minEnteringForest_not_nested`), `roadNetwork_effectiveCost_decomposition`, `roadNetwork_fullConnection_minimizes_direct` |
| `Papers/arxiv-2504.14484/ConductanceAndDuality.lean` | Section 10 | `outConductance`, `inConductance`, transpose/determinant/minor identities, 3-vertex asymmetry (`entering_outgoing_forest_structure_asymmetry`), arc-reversal equivalences (`minOutForestsKEquivMinEnteringForestsKReverse`) |

## Key Formalized Results

- **Subset minima & tree replacement** (`SubsetMinima.lean`, `RelatedForests.lean`):
  - `property1`, `property2`, `property3` ($\mu^{\bullet l}_{\mathcal{S}} = \mu^\bullet_{\mathcal{S}} = \lambda^\bullet_{\mathcal{S}} = \lambda^{\bullet l}_{\mathcal{S}} = \Upsilon^F_{\mathcal{S}}$)
  - `theorem1` ($\mu^\circ_{\mathcal{S}} = \lambda^\circ_{\mathcal{S}}$) and `proposition1`
  - `property5`, `theorem2`, `corollary1`, `property4_forward`, `property4_backward`, `proposition2`
- **Potential graphs, barrier weights, & Kruskal bridge** (`PotentialGraph.lean`, `BarrierReduction.lean`):
  - `claim1` (potential shift invariance), `claim2`, `theorem3`, `claim3` (orientation removal/assignment), and `claim4`–`claim9`
  - `kruskal_barrier_minEnteringTreesOnAt`, `kruskal_barrier_minEnteringForest_one` bridging barrier entering trees and undirected Kruskal MSTs (`PaperLib.Optimization.Combinatorial.SpanningTree`)
- **Recurrent algorithm, soundness/completeness, & complexity** (`MergeStep.lean`, `Algorithm.lean`):
  - `mergeTreeStep_mem_minEnteringForestsK` and `enlarged_lambdaBullet_mergeTreeStep`
  - `enlargedPotentialWeight_mergeTreeStep_absorber`, `enlargedBarrierWeight_mergeTreeStep_absorber_right`, and `reconstructEnteringForest_eq_self`
  - `algorithmReachable_iff_mem_minEnteringForestsK` and constructive soundness `barrierForestIter_mem_minEnteringForestsK`
  - `sum_stepD_potential_comparisons` ($O(N^2)$), `sum_stepD_barrier_updates` ($O(N^2)$), `sum_stepA_offDiag_entries_le` ($O(N^3)$), and `sum_total_algorithm_ops_le` ($O(N^3)$)
- **Structural examples, edge nesting, road networks, & duality** (`ExamplesAndStructure.lean`, `ConductanceAndDuality.lean`):
  - `example3_no_common_component_vertexSet` and `example3MinLoopOrientation_not_min`
  - `barrier_minEnteringForest_edge_ssubset_forward`, `barrier_minEnteringForest_edge_ssubset_backward`, `isAlgorithmStep_edge_ssubset`, `barrierForestIter_edge_ssubset`, and `non_barrier_minEnteringForest_not_nested`
  - `roadNetwork_effectiveCost_decomposition` and `roadNetwork_fullConnection_minimizes_direct`
  - `outConductance_transpose`, `entering_outgoing_forest_structure_asymmetry`, and `minOutForestsKEquivMinEnteringForestsKReverse`

## Formalization Notes

- **Canonical `WithTop ℝ` infima**: Empty tree/forest families (such as $\mathcal{F}^0$ or $\mathcal{T}^\circ_{\mathcal{S}}$ when $\mathcal{S} = \mathcal{N}$) evaluate to `⊤` (`∞`) in `WithTop ℝ`, allowing statements such as `proposition1`, `corollary1`, and `claim6` to be formulated without extraneous proper-subset or nonemptiness side conditions where `WithTop ℝ` arithmetic applies directly.
- **Explicit boundary arc condition**: In `SubsetMinima.exitingArcFinset`, the exiting-arc condition `D.Adj q r` is stated explicitly alongside `r ∉ S`, matching the paper's convention for $\min_{r \notin \mathcal{S}} v_{qr}$ over arcs $(q, r) \in \mathcal{A}D$.
- **Explicit connectedness in `Claim 9`**: `PotentialGraph.claim9` and `PotentialGraph.claim9_eq_sub_add` explicitly assume `S.Nonempty` and `(G.induce (S : Set V)).Connected` (implicitly assumed in the paper) so that $\nu_{\mathcal{S}}$ and $\lambda^\bullet_{\mathcal{S}}$ are finite rather than `⊤`.
