# Engineering Algorithms for $\ell$-Isolated Maximal Clique Enumeration (`arXiv:2511.03525`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, algorithms, and theorems from
Marco D'Elia, Irene Finocchi, and Maurizio Patrignani, *Engineering Algorithms for $\ell$-Isolated
Maximal Clique Enumeration* (`arXiv:2511.03525`), proved unconditionally under standard Lean
axioms.

## Source & Attribution

- **Title**: *Engineering Algorithms for $\ell$-Isolated Maximal Clique Enumeration*
- **Author(s)**: Marco D'Elia, Irene Finocchi, Maurizio Patrignani
- **Copyright**: Copyright © 2025 Marco D'Elia, Irene Finocchi, Maurizio Patrignani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.03525 (`arXiv:2511.03525v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, algorithmic correctness properties, and
pruning theorems in Sections 2 and 3 of `main.tex`, together with
the structural equivalence between the `combo` and `softcore` pruning strategies discussed in
Sections 4 and 5:

- **External degrees and $\ell$-isolation** (`Papers/arxiv_2511_03525/Defs.lean`): vertex external
  degree $\delta_e(v, I)$, set external degree $\delta_e(I)$ (built directly on
  `SimpleGraph.CoreOps.edgeBoundaryFinset`), external degree neglecting a vertex subset
  $\delta_e(I, L)$, $\ell$-isolation and average external degree equivalence, max-$\ell$-isolation
  implication (Footnote 1), monotonicity in $\ell$, saturation for $\ell \ge |V|$, and the four
  upper-bound heuristics (`size`, `degree`, `softcore`, `degeneracy`, reusing
  `SimpleGraph.degeneracy`).
- **Clique-number upper bounds** (`Papers/arxiv_2511_03525/UpperBounds.lean`): equivalence between
  `SimpleGraph.degeneracy` and the largest nonempty $k$-core order, Equation (3)
  (`eq:upper-bounds`), unconditional bounds on $\omega(G[P])$, and the 15-vertex 4-level complete
  binary tree separation example (`main.tex:449`).
- **Tomita–Tanaka–Takahashi maximal clique enumeration** (`Papers/arxiv_2511_03525/Tomita.lean`):
  inductive specification `IsTomitaTree` / `IsTomitaRootTree` of all valid search trees
  $\mathcal{T}_G$ of Algorithm 1 (`alg:bk`) under arbitrary valid pivot selection and loop
  ordering, invariant preservation (`ProcMCEInv`), duplicate-free exact enumeration of all maximal
  cliques of $G$, and a computable deterministic instantiation `tomitaRootTree`.
- **Pruning correctness and hierarchy** (`Papers/arxiv_2511_03525/Pruning.lean`): Equation (1)
  (`eq:necessary`), Lemma 1 (`le:pruning-preliminary`), Equation (2) (`eq:omega-equation`),
  Lemma 2 (`le:pruning-omega`), Equation (4) (`eq:upper-bound-pruning`), Theorem 3
  (`th:pruning-avg`), soundness of all four heuristics and `combo`, the pruning-power and
  recursive-call hierarchy, exact search-tree equality of `combo` and `softcore`, end-to-end
  duplicate-free exact enumeration of $\ell$-isolated maximal cliques, and concrete non-degenerate
  witnesses (including the Figure 1 diamond graph running example).

Sections 4 and 5 (`sec:setup`, `sec:experiments`) otherwise consist of empirical evaluations on
real-world KONECT and synthetic Barabási–Albert / $G_{n,m,p}$ benchmark graphs, and the concluding
remark of Section 3 (`main.tex:474`) states informal asymptotic computation times without formal
machine-model definitions; these empirical plots and informal complexity remarks are outside the
mathematical proof scope.

## Source-to-Lean Correspondence

All declarations live inside `namespace Papers.arxiv_2511_03525` and are exported through
`Papers/arxiv_2511_03525.lean`.

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| $\delta_e(v, I)$, $\delta_e(I)$, $\delta_e(I, L)$ (`main.tex:186-193`) | `externalDegreeAt`, `externalDegree`, `externalDegree_eq_sum`, `externalDegreeNeglecting`, `externalDegreeNeglecting_eq_card_edges` | `Defs.lean` |
| $\ell$-isolation, average degree, Footnote 1, monotonicity, saturation (`main.tex:198-223`) | `IsLIsolated`, `isLIsolated_iff_avg_lt`, `IsMaxLIsolated.isLIsolated`, `IsLIsolated.mono`, `isLIsolatedMaximalClique_iff_isMaximalClique_of_card_le` | `Defs.lean` |
| Algorithm 1 (`alg:bk`, `main.tex:266-289`) | `ProcMCEInv`, `IsTomitaPivot`, `SearchTree`, `IsTomitaTree`, `IsTomitaRootTree`, `IsTomitaRootTree.correct`, `tomitaRootTree`, `isTomitaRootTree_tomitaRootTree` | `Tomita.lean` |
| Figure 1 running example (`fig:tomita`, `main.tex:291-358`) | `diamondGraph`, `diamondGraph_tomita_witness` | `Pruning.lean` |
| Equation (1) (`eq:necessary`, `main.tex:374-379`) | `externalDegree_union_ge`, `not_isLIsolated_union_of_necessary` | `Pruning.lean` |
| Lemma 1 (`le:pruning-preliminary`, `main.tex:386-403`) | `pruning_preliminary` | `Pruning.lean` |
| Equation (2) & Lemma 2 (`eq:omega-equation`, `le:pruning-omega`, `main.tex:408-422`) | `PruningCondition`, `pruningCondition_iff_necessary`, `pruning_omega`, `pruning_omega_enumeratedCliques` | `Pruning.lean` |
| Four bounds & $k$-core degeneracy (`main.tex:431-436`) | `sizeBound`, `degreeBound`, `softcore`, `softcoreBound`, `degeneracyBound`, `HasKCore`, `hasKCore_iff_le_degeneracy`, `isGreatest_hasKCore_degeneracy` | `Defs.lean`, `UpperBounds.lean` |
| Equation (3) (`eq:upper-bounds`, `main.tex:447`) | `cliqueNum_le_degeneracy_add_one`, `degeneracy_add_one_le_softcore`, `softcore_le_maxDegree_add_one`, `upperBounds_chain` | `UpperBounds.lean` |
| 4-level binary tree separation (`main.tex:449`) | `completeBinaryTree4`, `completeBinaryTree4_bounds` | `UpperBounds.lean` |
| Equation (4) & Theorem 3 (`eq:upper-bound-pruning`, `th:pruning-avg`, `main.tex:454-472`) | `pruning_avg`, `pruning_avg_enumeratedCliques`, `pruning_size`, `pruning_degree`, `pruning_softcore`, `pruning_degeneracy`, `pruning_combo` | `Pruning.lean` |
| Pruning hierarchy, `combo` = `softcore`, and pruned enumeration (`main.tex:445-456, 481, 698`) | `pruning_power_hierarchy`, `comboPruningCondition_iff_softcore`, `pruneSearchTree_combo_eq_softcore`, `nodeCount_pruneSearchTree_hierarchy`, `prunedIsolatedCliques_correct`, `prunedIsolatedCliques_combo_correct` | `Pruning.lean` |
| Joint non-vacuity witness | `pruningWitnessGraph`, `pruning_joint_nonvacuity_witness` | `Pruning.lean` |

## Upstream Library Reuse

- **`Mathlib`**: `SimpleGraph`, `SimpleGraph.IsClique`, `SimpleGraph.cliqueNum`,
  `SimpleGraph.IsMaximumClique`, `SimpleGraph.maximumClique_exists`, `SimpleGraph.induce`,
  `SimpleGraph.neighborFinset`, `SimpleGraph.degree`, `SimpleGraph.maxDegree`,
  `SimpleGraph.IsAcyclic`, and `Finset.sort`.
- **`PaperLib`**: `SimpleGraph.CoreOps.edgeBoundaryFinset` and
  `SimpleGraph.CoreOps.card_edgeBoundaryFinset_eq_sum`
  (`PaperLib.Combinatorics.SimpleGraph.CoreOps.JoinNeighborhood`), and `SimpleGraph.degeneracy`,
  `SimpleGraph.IsSubgraphDegenerate`, `SimpleGraph.IsDegeneracyOrdering`,
  `SimpleGraph.isDegenerate_one_iff_isAcyclic`, and
  `SimpleGraph.degeneracy_le_iff_of_finite` (`PaperLib.Combinatorics.SimpleGraph.Degeneracy`).

## Formalization Notes

- In Equation (2) (`eq:omega-equation`, `main.tex:410`) and Equation (4) (`eq:upper-bound-pruning`,
  `main.tex:454`), the pruning inequality
  $\delta_e(C, P) + |C| |P| - \ell |C| \ge \overline{\omega}(G[P]) \cdot (\ell + |C|)$ is
  formalized over `ℤ` in `PruningCondition` (with an equivalent subtraction-free `ℕ`
  characterization `pruningCondition_iff_nat`) so that subtraction is exact even when
  $\delta_e(C, P) + |C| |P| < \ell |C|$.
- Lemma 1 (`pruning_preliminary`), Lemma 2 (`pruning_omega`), and Theorem 3 (`pruning_avg`) are
  proved for all natural numbers `ℓ : ℕ`, strictly generalizing the paper's positive-integer
  assumption $\ell > 0$.
- In Equation (3) (`eq:upper-bounds`, `main.tex:447`), `upperBounds_chain` explicitly records the
  standard nonemptiness condition `P.Nonempty` (corresponding to internal nodes of $\mathcal{T}_G$,
  since `P = ∅` is a leaf), while each individual upper bound
  $\omega(G[P]) \le \overline{\omega}(G[P])$ is also proved unconditionally for all `P : Finset V`.
