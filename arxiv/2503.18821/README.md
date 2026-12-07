# Formalization of Optimality Conditions for Smooth Constrained Optimization Problems (`arXiv:2503.18821v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, unconditional, `sorry`-free Lean 4 (`v4.36.0`) formalization of **arXiv:2503.18821v1** under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and no additional axioms or megatheorems.

## Formalization Notes

There are no substantive divergences from the source paper (`arXiv:2503.18821v1`); all definitions, lemmas, and theorems are formalized faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with Hilbert-space-compatible results generalized from $\mathbb{R}^n$ to arbitrary complete real inner product spaces.

## Source & Attribution

- **Title**: *Formalization of Optimality Conditions for Smooth Constrained Optimization Problems*
- **Authors**: Chenyi Li, Shengyang Xu, Chumin Sun, Li Zhou, and Zaiwen Wen
- **Copyright**: Copyright © 2025 Chenyi Li, Shengyang Xu, Chumin Sun, Li Zhou, and Zaiwen Wen (`\Copyright{Chenyi Li, Shengyang Xu, Chumin Sun, Li Zhou, and Zaiwen Wen}`), retained under CC BY 4.0.
- **Source**: https://arxiv.org/abs/2503.18821 (`arXiv:2503.18821v1`, posted 2025-03-24, `math.OC`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is licensed without warranties of any kind; see the disclaimer of warranties and limitation of liability in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: `Papers/arxiv-2503.18821.lean`, `Papers/arxiv-2503.18821/*.lean`, and `Papers/arxiv-2503.18821/README.md` constitute an AI-generated Lean 4 formalization adapted from `arXiv:2503.18821v1`, translating and proving all mathematical definitions, lemmas, and theorems in Lean 4 (and generalizing Hilbert-space-compatible results from $\mathbb{R}^n$ to arbitrary complete real inner product spaces). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every formalizable definition, lemma, and theorem in compiled `KKT-formalization.tex` (`arXiv:2503.18821v1`) is formalized and proved unconditionally under standard Lean axioms:

1. **Positive tangent cones and geometric optimality (Sections 2 & 3)**:
   - Equivalence of Mathlib's `posTangentConeAt` with both the vanishing-step feasible-sequence characterization ($z_k \in \Omega$, $z_k \to x$, $t_k > 0$, $t_k \to 0$, $t_k^{-1}(z_k - x) \to d$) and the diverging-scalar characterization ($x + d_n \in s$ eventually, $c_n \to +\infty$, $c_n d_n \to y$).
   - The constrained optimization problem carrier `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem E τ σ`, feasibility (`feasPoint`, `feasSet`), local and global extrema (`localMinima`, `globalMinimum`, `globalMaximum`), Lagrangian `lagrangeFunction` and its Fréchet derivative and gradient calculus, KKT point predicate `kktPoint`, and bridge `toNonlinearProgram` to `Optimization.NonlinearProgram`.
   - First-order geometric optimality (`posTangentCone_localmin_inner_nonneg`, `forall_mem_posTangentCone_inner_nonneg_iff`, `local_minima_tangentCone_inter_empty`) on any complete real inner product space.
2. **Constraint qualifications: LICQ and Linear CQ (Section 4)**:
   - Active constraint index set `activeSet` and linearized feasible direction cone `linearizedFeasibleDirections`.
   - Linear Independence Constraint Qualification (`licq`): inclusion $T_\Omega(x^\ast) \subseteq \mathcal{F}(x^\ast)$ for differentiable constraints (`linearizedFeasibleDirections_contain_tangentCone`), reverse inclusion and equality $\mathcal{F}(x^\ast) = T_\Omega(x^\ast)$ under $C^1$ constraints and LICQ on complete real inner product spaces (`licq_linearizedFeasibleDirections_subset_posTangentCone`, `licq_linearizedFeasibleDirections_eq_posTangentCone`, plus neighborhood-domain variants), the Euclidean active Jacobian matrix `activeJacobianMatrix` with full row rank (`licq_activeJacobianMatrix_rank`), cardinality bound $|\mathcal{A}(x^\ast)| \le n$ (`licq_card_activeSet_le`), nullspace basis matrix (`licq_exists_nullspace_matrix`), stacked operator bijectivity (`licq_stacked_bijective`), and absence of linearized descent directions at local minimizers (`local_minima_linearizedFeasibleDirections_licq`).
   - Linear Constraint Qualification (`isLinearFun`, `linearCQ`): local persistence of strictly inactive continuous inequality constraints along rays (`exists_pos_forall_inactive_pos`), equality $\mathcal{F}(x^\ast) = T_\Omega(x^\ast)$ (`linear_linearizedFeasibleDirections_eq_posTangentCone`, plus continuous-inactive / neighborhood-domain variants), and absence of linearized descent directions at local minimizers (`local_minima_linearizedFeasibleDirections_linearCQ`).
3. **Conic Carathéodory, closedness of finitely generated cones, and Farkas' lemma (Section 5)**:
   - Finitely generated conic hulls `conicHull` in `EuclideanSpace ℝ (Fin n)`, support reduction under linear dependence (`mem_conicHull_erase`), and the conic Carathéodory theorem (`conic_caratheodory`) with cardinality minimality.
   - Closedness of linearly independent conic hulls via closed linear embeddings (`isClosed_conicHull_of_linearIndependent`), finite-union decomposition (`conicHull_eq_biUnion_linearIndependent`), and closedness of arbitrary finitely generated conic hulls (`isClosed_conicHull`).
   - Farkas' lemma in Euclidean vector form via geometric Hahn–Banach separation (`farkas_euclidean`), on general complete real inner product spaces (`farkas_hilbert`), and in matrix form (`farkasMatrixCone`, `isClosed_farkasMatrixCone`, `farkas_matrix`, `farkas_matrix_xor`).
4. **First-order necessary KKT conditions and concrete $\mathbb{R}^2$ witnesses (Section 6)**:
   - Equivalence between absence of linearized descent directions and existence of active/full KKT multipliers (`no_linearized_descent_iff_exists_active_multipliers`, `no_linearized_descent_iff_exists_multipliers`, `no_linearized_descent_iff_exists_multipliers_euclidean`) and vanishing of multipliers on inactive inequality constraints (`multiplier_eq_zero_of_notMem_activeSet`).
   - First-order necessary KKT conditions at local minimizers under LICQ (`first_order_necessary_licq`, `first_order_necessary_licq_of_mem_nhds`, `exists_kktPoint_of_licq`, plus multiplier uniqueness `kktPoint_multipliers_unique_of_licq` and `existsUnique_kktPoint_of_licq`), under Linear CQ (`first_order_necessary_linearCQ`, `first_order_necessary_linearCQ_of_continuousAt`, `exists_kktPoint_of_linearCQ`), and under the combined disjunctive hypothesis `p.licq loc ∨ p.linearCQ loc` (`first_order_necessary_kkt`).
   - Non-degenerate smooth constrained optimization witnesses on `EuclideanSpace ℝ (Fin 2)` verifying joint satisfiability of LICQ (`exists_licq_kkt_witness_fin2`), Linear CQ without LICQ (`exists_linearCQ_not_licq_kkt_witness_fin2`), and convex KKT primal-dual optimality (`exists_convex_kkt_dual_optimal_witness_fin2`).
5. **Lagrangian dual problem, weak duality, and convex KKT dual optimality (Section 7)**:
   - Extended-real dual objective `dualObjective`, upper bound $q(\lambda, \mu) < \top$ on nonempty domains (`dualObjective_lt_top`), and packaged dual problem `dualProblem`.
   - Primal infimum `infValue`, dual supremum `supValue`, pointwise bound $q(\lambda, \mu) \le f(x)$ (`dualObjective_le_objective_of_feasPoint`), and weak duality (`weak_duality`, `weak_duality_sup_le_inf`).
   - Convexity of the Lagrangian (`convexOn_lagrangeFunction`), zero duality gap (`dualObjective_eq_objective_of_kkt_convex`), primal global optimality (`globalMinimum_of_kkt_convex`), dual global optimality of KKT multipliers (`kkt_multipliers_solution_dual_problem`), and strong duality (`strong_duality_of_kkt_convex`) for convex inequality-constrained problems.

## Section-to-Module Mapping

| Source section (`KKT-formalization.tex`) | Lean module | Key contents |
|:--- |:--- |:--- |
| Umbrella re-export | `Papers/arxiv-2503.18821.lean` | Publicly re-exports all five leaf modules below |
| Sections 2 & 3 (+ KKT predicate from Section 6) | `Papers/arxiv_2503_18821/Problem.lean` | Tangent cone sequential characterizations, `ConstrainedOptimizationProblem`, `lagrangeFunction`, `kktPoint`, geometric optimality |
| Section 4 (Constraint Qualifications; Section 4.2 Linear CQ) | `Papers/arxiv_2503_18821/ConstraintQualifications.lean` | `activeSet`, `linearizedFeasibleDirections`, `licq`, `activeJacobianMatrix`, `isLinearFun`, `linearCQ`, cone equalities $\mathcal{F}(x^\ast) = T_\Omega(x^\ast)$ |
| Section 5 (Farkas Lemma) | `Papers/arxiv_2503_18821/Farkas.lean` | `conicHull`, `conic_caratheodory`, `isClosed_conicHull`, `farkas_euclidean`, `farkas_hilbert`, `farkas_matrix` |
| Section 6 (KKT Conditions) | `Papers/arxiv_2503_18821/KKTConditions.lean` | Farkas-to-KKT multiplier equivalences, `first_order_necessary_licq`, `first_order_necessary_linearCQ`, `first_order_necessary_kkt`, `EuclideanSpace ℝ (Fin 2)` witnesses |
| Section 7 (Duality Property) | `Papers/arxiv_2503_18821/Duality.lean` | `dualObjective`, `dualProblem`, `infValue`, `supValue`, `weak_duality`, `weak_duality_sup_le_inf`, `kkt_multipliers_solution_dual_problem`, `strong_duality_of_kkt_convex` |
