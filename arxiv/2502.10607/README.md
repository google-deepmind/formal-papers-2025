# Time-parameterized Optimal Transport (`arXiv:2502.10607`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kaiwen Shi, *Time-parameterized Optimal Transport* (`arXiv:2502.10607v1`,
submitted `2025-02-14`), verified under standard Lean axioms with zero `sorry`s. All paper
declarations live in `namespace Papers.arxiv_2502_10607`.

## Formalization Notes

These notes record hypothesis clarifications, formal counterexamples, and routine conventions
encountered while formalizing Kaiwen Shi, *Time-parameterized Optimal Transport*
(`arXiv:2502.10607v1`).

### 1. Source/sink capacity lemma in Section 5.1

- **Source location**: Section 5.1, Lemma and following paragraph.
- **Note**:
  1. The necessity clause states that if for some source index $j$, $\sum_k \mathbf{M}^i_{j,k} = 0$
     for all $i$, then no feasible solution exists; the proof invokes the strict inequality
     $0 < \mathbf{a}_j$, which is omitted from the lemma statement. For probability weight vectors
     allowing zero-mass atoms ($\mathbf{a}_j = 0$), a feasible transport plan sequence can exist
     even when $\sum_k \mathbf{M}^i_{j,k} = 0$ for all $i$.
  2. The forward sentence (*"If for every source index $j$, there exists at least one time step $i$
     such that $\sum_k \mathbf{M}^i_{j,k} > 0$, then a feasible solution to the problem can exist"*)
     holds only in the weak sense that feasibility is not ruled out for suitably small marginals:
     for fixed strictly positive probability marginals $\mathbf{a}, \mathbf{b}$, strictly positive
     capacities $\mathbf{M}^i_{j,k} > 0$ at every time step do not suffice for feasibility when
     cumulative capacity is smaller than total mass.
- **Lean counterexamples**:
  - `exists_isWeightVec_sum_row_eq_zero_and_nonempty_timeCapPlanSet` (`CapacityConstrained.lean`):
    on `Fin 2` over two steps with probability weight vectors $\mathbf{a} = \mathbf{b} = (0, 1)$
    and $\mathbf{M}^i = \begin{pmatrix} 0 & 0 \\ 0 & 1 \end{pmatrix}$,
    $\sum_k \mathbf{M}^i_{0,k} = 0$ for every step $i$, yet `timeCapPlanSet M a b` is nonempty.
  - `exists_isWeightVec_pos_capacity_timeCapPlanSet_eq_empty` (`CapacityConstrained.lean`): on
    `Fin 2` over two steps with strictly positive probability weight vectors
    $\mathbf{a} = \mathbf{b} = (1/2, 1/2)$ and strictly positive capacities
    $\mathbf{M}^i_{j,k} = 1/10 > 0$ (so all row and column sums are positive at every step),
    `timeCapPlanSet M a b = ∅`.
- **Amended statements**:
  - `exists_pos_row_sum_of_nonempty_timeCapPlanSet` and
    `timeCapPlanSet_eq_empty_of_pos_row_of_sum_eq_zero` (`CapacityConstrained.lean`), assuming
    $0 < \mathbf{a}_j$.
  - `exists_pos_col_sum_of_nonempty_timeCapPlanSet` and
    `timeCapPlanSet_eq_empty_of_pos_col_of_sum_eq_zero` (`CapacityConstrained.lean`), assuming
    $0 < \mathbf{b}_k$.
  - Cumulative row/column bounds `le_sum_sum_row_of_mem_timeCapPlanSet` and
    `le_sum_sum_col_of_mem_timeCapPlanSet`, and outer-product sufficient conditions
    `const_inv_smul_vecMulVec_mem_of_inv_mul_le` and
    `const_inv_smul_vecMulVec_mem_of_vecMulVec_le` (`CapacityConstrained.lean`).

### 2. Subfigure definition of $B_1$ vs. convex hull of $B_0$ in Section 6.1

- **Source location**: Section 6.1, Figure 2.
- **Note**: Subfigure 2(b) defines $B_1 = \{(c_1, \dots, c_n) : \sum_{i=1}^n |c_i| = 1\}$ (the
  $\ell_1$ unit sphere), whereas the figure caption states that *"$B_1$ is the convex hull of
  $B_0$"* for $B_0 = \bigcup_{i=1}^n \{(0, \dots, c_i, \dots, 0) : |c_i| \le 1\}$. Because
  $0 \in B_0$, the convex hull of $B_0$ contains $0$ and equals the closed $\ell_1$ unit ball
  $\{c : \sum_{i=1}^n |c_i| \le 1\}$ (matching the sublevel-set definition $B_\le$), rather than the
  $\ell_1$ unit sphere.
- **Lean counterexamples**:
  - `zero_mem_convexHull_l0UnitCross_and_notMem_l1UnitSphere` and
    `convexHull_l0UnitCross_finTwo_ne_l1UnitSphere` (`SparsityConstrained.lean`).
- **Amended statements**:
  - `convexHull_l0UnitCross`, `l1ClosedUnitBall_subset_of_convex_of_l0UnitCross_subset`, and
    `l1UnitSphere_subset_convexHull_l0UnitCross` (`SparsityConstrained.lean`).

### 3. Product-mass monotonicity of the reciprocal importance score in Section 6.2.1

- **Source location**: Section 6.2.1, definition of the reciprocal importance score and accompanying
  bullet points.
- **Note**: Section 6.2.1 defines the importance score
  $\mathbf{I}_{j,k} = \frac{1}{((\mathbf{a} \times \mathbf{b}) \circ \mathbf{C})_{j,k}} = \frac{1}{a_j b_k \mathbf{C}_{j,k}}$,
  and states that entries expected to transport larger masses $a_j b_k$ are assigned higher
  importance alongside cheaper entries (lower $\mathbf{C}_{j,k}$). While smaller positive cost
  $\mathbf{C}_{j,k}$ does strictly increase $\mathbf{I}_{j,k}$, placing $\mathbf{a} \times \mathbf{b}$
  in the denominator causes a larger positive expected product mass $a_j b_k$ (at fixed positive
  cost) to strictly *decrease* $\mathbf{I}_{j,k}$.
- **Lean counterexample**:
  - `exists_surrogateTwoScore_mass_inversion_finTwo` (`SparsityConstrained.lean`): for probability
    weight vectors $\mathbf{a} = (1/4, 3/4)$, $\mathbf{b} = (1/2, 1/2)$, and positive cost
    $\mathbf{C}_{j,k} = 1$, $(\mathbf{a} \otimes \mathbf{b})_{0,0} = 1/8 < 3/8 = (\mathbf{a} \otimes \mathbf{b})_{1,0}$,
    yet $\mathbf{I}_{1,0} = 8/3 < 8 = \mathbf{I}_{0,0}$.
- **Amended statements**:
  - `surrogateTwoScore_lt_of_cost_lt` (confirming strict decrease in cost $\mathbf{C}_{j,k}$) and
    `surrogateTwoScore_lt_of_mass_lt` (recording the exact anti-monotonicity in product mass
    $a_j b_k$) in `SparsityConstrained.lean`.

### 4. Per-step capacity preservation in the Section 7 two-stage procedure

- **Source location**: Section 7 (Discussion).
- **Note**: Section 7 proposes solving the capacity-constrained problem of Section 5 without
  sparsity to obtain step plans $\gamma_0^i$ and step marginals $(\mu^i, \nu^i)$, then applying the
  uncapacitated sparsity-constrained formulation of Section 6 to $(\mu^i, \nu^i)$ at each step,
  concluding that if every step's sparsity-constrained problem is solved, the resulting plans
  satisfy the overall merged problem of Section 4. Because the Section 6 subproblem omits the upper
  bounds $\gamma^i_{j,k} \le \mathbf{M}^i_{j,k}$, concentrating step mass onto fewer routes can
  exceed $\mathbf{M}^i_{j,k}$ even when both stages succeed individually.
- **Lean counterexample**:
  - `exists_stageOne_and_uncapacitated_stageTwo_not_mem_mergedTimeOTSet`
    (`SparsityConstrained.lean`): for $N = 1$ on `Fin 2 × Fin 2` with probability weight vectors
    $\mathbf{a} = \mathbf{b} = (1/2, 1/2)$, capacity
    $\mathbf{M}^1 = \begin{pmatrix} 1/4 & 1/4 \\ 1/4 & 1/4 \end{pmatrix}$, and row-sparsity bound
    $s^1 = (1, 1)$, Stage 1 admits $\gamma_0^1 = \mathbf{M}^1$ with step marginals $(1/2, 1/2)$ and
    uncapacitated Stage 2 admits $\gamma^1 = \begin{pmatrix} 1/2 & 0 \\ 0 & 1/2 \end{pmatrix}$, yet
    $\gamma^1$ violates $\gamma^1_{j,k} \le 1/4$ (and `mergedTimeOTSet M s a b = ∅`).
- **Amended statements**:
  - `mem_mergedTimeOTSet_of_stepwise_rowSparse_of_le` (soundness when Stage 2 retains
    $\gamma^i_{j,k} \le \mathbf{M}^i_{j,k}$) and
    `mem_mergedTimeOTSet_of_stepwise_rowSparse_of_rowSum_le` (automatic satisfaction whenever
    $(\gamma_0^i \mathbf{1})_j \le \mathbf{M}^i_{j,k}$) in `SparsityConstrained.lean`.

### Routine Conventions & Typographical Clarifications

- **Section 1, eq. (2)**: The discrete Monge objective is written without source weights as
  $\sum_i c(x_i, T(x_i))$; `inner_mongePlan` proves the general weighted identity
  $\langle \mathbf{C}, \mathrm{mongePlan}(a, \sigma)\rangle = \sum_i \mathbf{C}_{i,\sigma(i)} a_i$,
  and `inner_mongePlan_one` specializes to $\sum_i \mathbf{C}_{i,\sigma(i)}$ for unit weights.
- **Section 1, eq. (4) (Kantorovich formulation)**: Displays the typographical index
  $\sum_{i.j} \mathbf{C}_{i,k} \mathbf{P}_{i,j}$ for the Frobenius inner product
  $\sum_{i,j} \mathbf{C}_{i,j} \mathbf{P}_{i,j}$ described immediately below it; formalized via
  `⟪C, P⟫_ℝ`.
- **Section 4, marginal scaling lemma**: States the side condition $1/c < 1$ alongside $c > 0$
  (motivated by normalizing measures of mass $> 1$), while the proof uses only $c > 0$;
  `isMinOn_inv_smul_transportPolytope_iff` proves the equivalence for all $c > 0$.
- **Section 5.2.3, free-horizon proposition**: Taking
  $N = \max(1, \lceil \max_{j,k} (\mathbf{F}^*_{j,k} / \mathbf{M}_{j,k}) \rceil)$ ensures $N \ge 1$
  even when $\mathbf{F}^* = 0$, and yields equal optimal costs
  $\langle \mathbf{C}, \mathbf{F}^\dagger \rangle = \langle \mathbf{C}, \mathbf{F}^* \rangle$ in
  general and $\mathbf{F}^\dagger = \mathbf{F}^*$ whenever $\mathbf{F}^*$ is the unique Kantorovich
  minimizer (`exists_pos_isMinOn_capTransportPolytope_and_value_eq`,
  `eq_of_isMinOn_capTransportPolytope_of_unique`).

## Source & Attribution

- **Title**: *Time-parameterized Optimal Transport*
- **Author**: Kaiwen Shi
- **Copyright**: Copyright © 2025 Kaiwen Shi (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2502.10607> (`arXiv:2502.10607v1`, `math.OC`, submitted
  `2025-02-14`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source preprint and this adapted formalization are provided
  as-is, without warranties or representations of any kind (see Section 5 of CC BY 4.0 at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization
  (`Papers/arxiv_2502_10607.lean`, `Papers/arxiv_2502_10607/*.lean`, and `README.md`)
  is an AI-generated adaptation derived from the source preprint, translating and verifying its
  mathematical definitions, lemmas, propositions, examples, and proofs in Lean 4, together with
  repaired hypotheses and formal counterexamples documented in `## Formalization Notes`. No
  endorsement by or affiliation with the original author or copyright holder is implied.

## Mathematical Scope

- **Scope**: Covers all formalizable mathematical definitions, lemmas, propositions, observations,
  and worked examples across Sections 1, 3, 4, 5, 6, and 7 of the paper over general finite index
  types. Empirical timing percentages from external Python/HiGHS solver runs (Table 1 in
  Section 5.3.4 and Table 2 in Section 6.3) are experimental benchmarks rather than formal theorems;
  the underlying optimization problems, dimension reductions, surrogate score formulas, ideal-score
  optimality, and heuristic suboptimality are formalized directly.

## Module Structure & Source Correspondence

All declarations below reside in `namespace Papers.arxiv_2502_10607`.

| Module | Source sections | Key Lean declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2502_10607.lean`](Papers/arxiv_2502_10607/) | Top-level paper umbrella | Re-exports `KantorovichScaling`, `CapacityConstrained`, and `SparsityConstrained` |
| [`KantorovichScaling.lean`](Papers/arxiv_2502_10607/KantorovichScaling.lean) | Section 1, Section 4 (scaling lemma) | `hasMarginals_iff_mulVec_one`, `mem_transportPolytope_iff_mulVec_one`, `nonempty_transportPolytope_iff`, `kantorovichValue`, `exists_isMinOn_transportPolytope`, `map_finiteProbMeasure_eq_iff_fiber_sum`, `mongePlan`, `inner_mongePlan`, `nonempty_transportPolytope_and_forall_mongePlan_notMem_finOne_finTwo`, `kantorovichValue_dist_rpow_one_div_eq_wassersteinEDist`, `isMinOn_inv_smul_transportPolytope_iff`, `kantorovichValue_inv_smul` |
| [`CapacityConstrained.lean`](Papers/arxiv_2502_10607/CapacityConstrained.lean) | Section 5 (capacity-constrained OT) | `timeCapPlanSet`, `sum_mulVec_one_le_of_mem_timeCapPlanSet`, `timeCapValue`, `exists_isMinOn_timeCapPlanSet_iff_nonempty`, `timeCapPlanSet_eq_empty_of_pos_row_of_sum_eq_zero`, `timeCapPlanSet_eq_empty_of_pos_col_of_sum_eq_zero`, `capTransportPolytope`, `mem_capTransportPolytope_iff_le_natCast_mul`, `timeCapValue_const_eq_capKantorovichValue`, `mineWarehouseSeq_mem_timeCapPlanSet`, `isMinOn_mineWarehouseTotal`, `kantorovichValue_le_capKantorovichValue`, `exists_pos_isMinOn_capTransportPolytope_and_value_eq`, `exists_isMinOn_capTransportPolytope_iff_nonempty`, `const_inv_smul_vecMulVec_mem_of_vecMulVec_le`, `unifCapTransportPolytope`, `unifCapTransportPolytope_eq_capTransportPolytope_of_pos`, `sInf_image_inner_capTransportPolytope_eq_unif_of_pos`, `finrank_fin_fun_matrix` |
| [`SparsityConstrained.lean`](Papers/arxiv_2502_10607/SparsityConstrained.lean) | Section 4 (merged problem), Section 6 (sparsity-constrained OT), Section 7 (two-stage discussion) | `rowSupportCard`, `rowSparseTransportSet`, `not_convex_rowSparseTransportSet_finTwo`, `rowSparseTransportSet_eq_biUnion_sparseTransportPolytope`, `exists_isMinOn_rowSparseTransportSet_iff`, `rowSparseKantorovichValue_eq_sInf_feasibleSupportMasks`, `l0UnitCross`, `l1ClosedUnitBall`, `convexHull_l0UnitCross`, `l1ClosedUnitBall_subset_of_convex_of_l0UnitCross_subset`, `lassoResidualSq`, `isMinOn_lassoResidualSq_of_isMinOn_penalized`, `l1RelaxedTransportSet_dichotomy`, `surrogateOneScore`, `surrogateTwoScore`, `IsSurrogateThreeScore`, `exists_isSurrogateThreeScore`, `surrogateFourScore`, `exampleImportanceScore_strict_row_min`, `isMinOn_sparseTransportPolytope_of_support_subset`, `exists_surrogateTwoScore_topTwo_strictly_suboptimal_finThree`, `mergedTimeOTSet`, `exists_isMinOn_mergedTimeOTSet_iff`, `mem_mergedTimeOTSet_of_stepwise_rowSparse_of_le` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module Papers.arxiv_2502_10607
```
