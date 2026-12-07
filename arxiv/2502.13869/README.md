# Variable Aggregation for Nonlinear Optimization Problems (`arXiv:2502.13869v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Variable aggregation for nonlinear optimization problems* by Sakshi Naik, Lorenz Biegler, Russell Bent, and Robert Parker (`arXiv:2502.13869v3`).

## Formalization Notes

### Note

- **`var-elim.tex` (`arXiv:2502.13869v3`, Section 2.1, Equation (2), line 212)**:
  Section 2.1 adopts the variable-by-constraint Jacobian convention (`\nabla g \in \mathbb{R}^{n \times m_g}`
  and `\nabla h \in \mathbb{R}^{n \times m_h}`, lines 230–231, matching the `(1, 3)` and `(1, 4)`
  blocks `\nabla g` and `\nabla h` multiplying `d\lambda` and `d\nu` on line 200). On line 212, the
  first block of the right-hand side writes `\nabla f + \nabla g^T \lambda + \nabla h^T \nu +
  (Z_u^{-1} - Z_l^{-1})\mu\mathbbm{1}`. When `n \neq m_g` or `n \neq m_h`, the transposed products
  `\nabla g^T \lambda` and `\nabla h^T \nu` have incompatible inner dimensions; even when
  `n = m_g = m_h = 2`, `\nabla g^T \lambda + \nabla h^T \nu` differs from the primal gradient of
  the Lagrangian `L(z, \lambda, \nu) = f(z) + \lambda^T g(z) + \nu^T h(z)`, as witnessed on a
  smooth `ConstrainedNLP 2 2 2` at a strictly interior point by
  `Papers.arxiv_2502_13869.gradVec_nlpLagrangian_ne_transpose_counterexample` in
  `Papers/arxiv-2502.13869/NonlinearProgram.lean`. In `NonlinearProgram.lean`,
  `Papers.arxiv_2502_13869.gradVec_nlpLagrangian` and `Papers.arxiv_2502_13869.ipmKKTRhs` use
  the primal Lagrangian gradient residual `\nabla f + \nabla g\,\lambda + \nabla h\,\nu`.

## Source & Attribution

- **Title**: *Variable aggregation for nonlinear optimization problems*
- **Author(s)**: Sakshi Naik, Lorenz Biegler, Russell Bent, Robert Parker
- **Copyright**: Copyright © 2026 Sakshi Naik, Lorenz Biegler, Russell Bent, Robert Parker (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.13869 (`arXiv:2502.13869` / `arXiv:2502.13869v3`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers/arxiv-2502.13869/` live inside `namespace Papers.arxiv_2502_13869` and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproved conjecture or preprint hypotheses.

The formalization covers Sections 1–3 and Appendix A of the compiled manuscript `var-elim.tex` (`arXiv:2502.13869v3`):

- **Section 1 & Section 2.1 (`NonlinearProgram.lean`)**: Full-space constrained nonlinear optimization problems (Equation (1)) with extended-real lower and upper variable bounds, exact equivalence with `Optimization.NonlinearProgram` on `EuclideanSpace ℝ (Fin n)`, and interior-point primal-dual KKT search-direction linear systems (Equation (2)).
- **Section 2.2 (`ExpressionTree.lean`)**: Algebraic expression trees (`AlgExpr`, Figure 1), linear-time single-pass traversal (`analyze`, visiting every tree node exactly once) extracting total variable incidence, linearity, and linear coefficients, symbolic variable substitution, affine defining-expression extraction, and $C^k$ smoothness / chain rules.
- **Section 2.3 & Appendix A (`IncidenceGraph.lean` and `PaperLib/Combinatorics/Hall/BlockTriangular.lean`)**: Variable-constraint bipartite incidence graphs (`SimpleGraph.IsBipartiteWith`), linear incidence subgraphs, matching-projected digraph block triangularization (Algorithms 7–9: `block_triangularize`, `project`, `compress`), Dulmage–Mendelsohn Strong Hall irreducibility of diagonal blocks, lower-triangular Jacobian reorderings for size-1 blocks, algebraic realization of arbitrary incidence graphs, and valid ordered aggregation lists.
- **Section 2.4 (`SemilinearElimination.lean`)**: Partitioned full-space and reduced-space nonlinear programs (Equation (3)), local elimination via the implicit function theorem (`HasStrictFDerivAt`), and **Lemma 1** (`lma:semilinear`) establishing unique global explicit elimination maps, $C^k$ smoothness, constraint-graph acyclicity, and global/local minimizer equivalences for ordered semilinear equality constraints, together with the introductory circle and cascaded nonlinear examples.
- **Section 3.1 (`MaxAggregationProblem.lean`, `AggregationNPComplete.lean`)**: Combinatorial formulation of the maximum variable aggregation decision problem and balanced linear tearing, `NP` membership (`Computability.InNP`), and **Theorem 1** (`thm:np-complete`) proving `NP`-completeness (`Computability.IsNPComplete`) via polynomial-time Karp reductions from `Computability.IndependentSetInstance`, plus the `P = NP` polynomial-time solvability characterization.
- **Sections 3.1.1 & 3.1.2 (`MatchingAggregation.lean`)**: Greedy variable aggregation heuristic (Algorithm 1: `greedy_aggregation_set`), matching-based block-triangular aggregation algorithm (Algorithm 2: `linear_matching_aggregation_set`), **Theorem 2** (`thm:matching-bounds`) proving `n_block ≤ n_agg ≤ n_match` (where `n_match = |M_L|` is the maximum linear matching size and `n_block` is the number of diagonal blocks in its block-triangular partition), exact optimality `n_block = n_agg = n_match` when every diagonal block is `1 × 1`, equality `n_agg = n_block` (hence `n_agg ≥ n_match / 2`) when all diagonal blocks have size `≤ 2`, and the schematic witness of Figure 4.
- **Sections 3.2 & 3.3 (`AlgebraicElimination.lean`, `StructurePreserving.lean`, `RecursiveAggregation.lean`)**: Table 2 structural constraint filters (fixed-variable / degree-1, degree-2, linear degree-2, and equal unit-magnitude coefficient degree-2) and their strict inclusion hierarchy; Algorithms 3–6 (`degree_1_aggregation_set`, `degree_two_aggregation_set`, `linear_degree_two_aggregation_set`, `equal_coefficient_aggregation_set`); preservation of sparsity/incidence, linearity, and Jacobian singular-value bounds under substitution; well-founded multi-round recursive fixed-variable elimination and two-stage structure-preserving aggregation; and end-to-end equivalence of the induced reduced-space nonlinear optimization problems.

**Empirical sections and uncompiled source files**: Sections 4 and 5 (`sec:problems` and `sec:results`, lines 950–1550 of `var-elim.tex`) describe four empirical Pyomo/IPOPT test models (distillation column, moving bed reactor, gas pipeline network, and AC optimal power flow) and report numerical solver timings, non-zero counts, and 3,000-iteration convergence plots; they contain no mathematical theorems, propositions, lemmas, or corollaries. The un-`\input`ed scratch files under `test-expr/` are not part of the compiled manuscript `var-elim.tex`.

## Module Map

| File | Contents |
|:--- |:--- |
| `Papers/arxiv-2502.13869.lean` | Umbrella module re-exporting all 10 paper modules |
| `Papers/arxiv-2502.13869/NonlinearProgram.lean` | Section 2.1: Equations (1)–(2), `ConstrainedNLP`, `Optimization.NonlinearProgram` bridge, primal-dual IPM KKT matrix & RHS |
| `Papers/arxiv-2502.13869/ExpressionTree.lean` | Section 2.2: `AlgExpr`, Figure 1, linear-time `analyze`, `substVar`, `definingExpr`, smoothness & chain rules |
| `Papers/arxiv-2502.13869/IncidenceGraph.lean` | Section 2.3 & Appendix A: bipartite incidence & linear subgraphs, block triangularization, Strong Hall & lower-triangular criteria |
| `Papers/arxiv-2502.13869/SemilinearElimination.lean` | Section 2.4: Equation (3), implicit-function-theorem local elimination, Lemma 1 (`lma:semilinear`) global/local NLP equivalence |
| `Papers/arxiv-2502.13869/MaxAggregationProblem.lean` | Section 3.1: `MaxAggregationInstance`, `BalancedLinearTearingInstance`, `IsValidAggregationSet`, `InNP` proofs |
| `Papers/arxiv-2502.13869/AggregationNPComplete.lean` | Section 3.1: Theorem 1 (`thm:np-complete`) Karp reduction from `IndependentSet`, `IsNPComplete`, `P = NP` collapse |
| `Papers/arxiv-2502.13869/MatchingAggregation.lean` | Sections 3.1.1–3.1.2: Algorithm 1, Algorithm 2, Theorem 2 (`thm:matching-bounds`), Figure 4 & tightness witnesses |
| `Papers/arxiv-2502.13869/AlgebraicElimination.lean` | Sections 3.2–3.3: Table 2 constraint filters & strict hierarchy, symbolic substitution, incidence/linearity/Jacobian preservation |
| `Papers/arxiv-2502.13869/StructurePreserving.lean` | Sections 3.2–3.3: Algorithms 3–6 (`degree1AggregationList`, `degreeTwoAggregationList`, `linearDegreeTwoAggregationList`, `equalCoeffAggregationList`) & reduced-space NLP equivalences |
| `Papers/arxiv-2502.13869/RecursiveAggregation.lean` | Sections 3.2–3.3: well-founded multi-round `recursiveAggregate`, `recursiveFixedVarEliminate`, two-stage procedures, cascading witnesses |
| `PaperLib/Combinatorics/Hall/BlockTriangular.lean` | Reusable digraph/bipartite matching projection, SCC condensation block triangularization, and Strong Hall irreducibility |
