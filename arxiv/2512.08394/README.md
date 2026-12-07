# Global Optimization of Low-Rank Polynomials (`arXiv:2512.08394v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, and theorems from *Global optimization of low-rank polynomials* (`arXiv:2512.08394v1`, 9 December 2025) by Llorenç Balada Gaggioli, Didier Henrion, and Milan Korda.

## Source & Attribution

- **Title**: *Global optimization of low-rank polynomials*
- **Author(s)**: Llorenç Balada Gaggioli, Didier Henrion, Milan Korda
- **Copyright**: Copyright © 2025 Llorenç Balada Gaggioli, Didier Henrion, Milan Korda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.08394 (`arXiv:2512.08394`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized content**: All mathematical definitions, lemmas, propositions, theorems, corollaries, complexity bounds, worked examples, and numerical-conditioning analyses from Sections 1–3, 4.2, and Appendices A–D of `Full_draft.tex` (`arXiv:2512.08394v1`), including:
  - Canonical polyadic (CP) low-rank polynomial decompositions, separability, finite CP-rank existence and exact tensor rank `cpRank`, recursive lifting variables `(x, t)`, lifting equality constraints `h_{l,i}`, lifted feasible set equivalence, and the LRPOP primal moment `(P^{LR}_k)` and dual SOS `(D^{LR}_k)` hierarchies with weak duality, monotonicity, and dense Lasserre comparison (Section 3, Equations 15–18, using the `≤ 2k` equality-multiplier degree bound matching Section 3.5 `Full_draft.tex:618` rather than the strict `< 2k` display in Equations 16–17).
  - Archimedeanness of the lifted quadratic module plus equality ideal (Proposition 3.1), ambient and clique-augmented Archimedeanness alongside a sharp counterexample for unaugmented clique quadratic modules (Corollary 3.1.1; see `## Formalization Notes` below), and asymptotic convergence of both dual SOS and primal moment LRPOP relaxations to the global infimum (Theorem 3.2).
  - Exact treewidth `tw(G_{r,n}) = min(n, r + 1)` of the lifted variable interaction graph `G_{r,n}` for all `r ≥ 1` and `n ≥ 0` via column-by-column elimination, row-by-row comb decompositions, and `K_{n,r}` / `K_{r+2}` graph minors (Definition 3.1, Theorem 3.3, Appendices A–C).
  - Exact combinatorial block-dimension and linear-equality counts (Section 3.5, Equations 19–21) and minimal relaxation order scaling.
  - Affine-rescaled Bernstein basis properties on `[-1, 1]`, exact global minimum `p^* = r` on the large-scale Bernstein benchmark family (Section 4.2), univariate and low-rank coefficient Lipschitz stability bounds (Lemmas D.1 and D.2), and `(r e^{2δ}) n` linear dimension scaling (Appendix D).
  - Worked `r = 2, n = 5` example and 10-bag clique tree decomposition of `G_{2,5}` (Example 3.1, Figures 1–3) plus a joint intended-domain non-vacuity instantiation of Theorem 3.2.
- **Out of scope**: Empirical solver runtimes and floating-point SDP benchmark tables in Section 4 (`Tables 1–8`; the exact mathematical formulation and global minimum of the Section 4.2 Bernstein family are formalized in `Bernstein.lean`).

## Section-to-Module Mapping

| Source Location (`Full_draft.tex`, `arXiv:2512.08394`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 1 (`lines 106–116`), Section 3 (`lines 261–270`, `421–451`) | `Papers/arxiv-2512.08394/Defs.lean` | `univarLift`, `cpTerm`, `cpPoly`, `HasCPRankLe`, `IsSeparablePoly`, `exists_hasCPRankLe`, `cpRank`, `cpRank_X_zero_add_X_one`, `LiftedVar`, `lrLiftEq`, `lrLiftedObj`, `liftedFeasible`, `liftPoint`, `liftedOptVal_eq_popOptVal`, `IsLRMomentFeasible`, `lrMomentVal`, `IsLRSOSFeasible`, `lrSOSVal`, `lrSOSVal_le_lrMomentVal`, `lrSOSVal_le_popOptVal`, `lrMomentVal_le_popOptVal`, `lrMomentVal_le_dense` |
| Section 3.3 (`Proposition 3.1`, `Corollary 3.1.1`, `Theorem 3.2`, `lines 453–527`) | `Papers/arxiv-2512.08394/Convergence.lean` | `liftedCombinedGens`, `isArchimedean_lifted_of_isArchimedean`, `exists_archimedean_decomp_lifted`, `ambient_clique_norm_bound_of_isArchimedean`, `isCliqueArchimedean_lifted_augmented`, `not_isCliqueArchimedean_unaugmented_example`, `exists_isLRSOSFeasible_of_lt_popOptVal`, `tendsto_lrSOSVal`, `tendsto_lrMomentVal` |
| Section 3 (`Definition 3.1`, `lines 318–320`), Section 3.4 (`Theorem 3.3`, `lines 533–586`), Appendices A–C (`lines 886–1161`) | `Papers/arxiv-2512.08394/Treewidth.lean` | `lowRankAdj`, `lowRankGraph`, `adj_lowRankGraph_of_mem_vars_lrLiftEq`, `columnBag`, `hasTreewidthLe_lowRankGraph_add_one`, `hasTreewidthLe_lowRankGraph_n`, `isMinor_completeBipartiteGraph_lowRankGraph`, `isMinor_completeGraph_lowRankGraph`, `treewidth_lowRankGraph`, `treewidth_lowRankGraph_zero` |
| Section 3.5 (`Complexity`, `Equations 19–21`, `lines 589–630`) | `Papers/arxiv-2512.08394/Complexity.lean` | `card_liftedVar`, `psdBlockDim`, `psdBlockDim_clique_le`, `separatorSize_le_of_not_subset`, `card_upperTriangular_eq_symmEntryCount`, `separatorEqCount_le`, `totalSeparatorEqCount_le`, `liftingMulDim_le`, `totalLiftingEqCount_le`, `liftingMulDim_minimalOrder_le` |
| Section 4.2 (`lines 798–813`), Appendix D (`Lemmas D.1–D.2`, `lines 1165–1232`) | `Papers/arxiv-2512.08394/Bernstein.lean` | `bernsteinIntervalPoly`, `bernsteinIntervalPoly_nonneg`, `sum_bernsteinIntervalPoly`, `bernsteinPoly`, `le_eval_bernsteinPoly`, `eval_bernsteinPoly_le`, `eval_bernsteinPoly_const_one`, `unitBoxConstraints`, `popOptVal_bernsteinBenchmark`, `abs_eval_bernsteinPoly_sub_le`, `abs_eval_cpPoly_bernstein_sub_le`, `abs_eval_cpPoly_bernstein_sub_le_exp` |
| Section 3 (`Example 3.1`, `Figures 1–3`, `lines 274–418`) & Theorem 3.2 witness | `Papers/arxiv-2512.08394/Example25.lean` | `example25Factors`, `example25Expanded`, `example25Expanded_eq_cpPoly`, `example25PublishedExpanded_ne_cpPoly`, `example25_all_pairs_cooccur`, `example25Bag`, `example25Tree`, `isCorrelativeSparsityDecomp_example25`, `example25Bag_covers_lowRankGraph`, `isLRMomentFeasible_witness`, `exists_isLRSOSFeasible_witness`, `tendsto_lrSOSVal_nonvacuous_witness`, `tendsto_lrMomentVal_nonvacuous_witness` |
| Root export module | `Papers/arxiv-2512.08394.lean` | Exports all declarations in `Papers.arxiv_2512_08394` |

### Reusable Mathematical Foundations (`PaperLib/`)

- `PaperLib/Combinatorics/GraphMinor/BipartiteTreewidth.lean`: finite complete bipartite graph treewidth bounds, `K_{\min(n,r)+1}` graph minors, and `Fintype.card` treewidth formula `treewidth_completeBipartiteGraph_eq_min_card`.
- `PaperLib/Optimization/SumOfSquares/DenseLasserre.lean`: dense Lasserre primal moment and dual SOS hierarchy, Gram-matrix PSD characterization, weak duality, degree monotonicity, and Putinar convergence.
- `PaperLib/Optimization/SumOfSquares/SparsePutinar.lean`: correlative sparsity tree decompositions (running intersection property) and Grimm–Netzer–Schweighofer sparse Putinar Positivstellensatz for inequality and mixed equality-inequality systems.
- `PaperLib/Optimization/SumOfSquares/CorrelativeSparseHierarchy.lean`: correlative sparse moment–SOS (CSSOS) hierarchy with equality and inequality constraints, weak duality, dense comparison, and asymptotic convergence.

## Formalization Notes

This section records mathematical discrepancies identified during the Lean 4 formalization of *Global optimization of low-rank polynomials* (`arXiv:2512.08394v1`, 9 December 2025, `Full_draft.tex`), together with compiling counterexamples and repaired statements.

### 1. Clique-Restricted Quadratic Module in Corollary 3.1.1

- **Source location**: `Full_draft.tex:494` (`Full_draft.tex`, Section 3.3 `Convergence`, Corollary 3.1.1 and proof at `Full_draft.tex:494`–`509`).
- **Discrepancy**: The proof establishes that for any clique $I_a$, $R' - \|\mathbf{z}_{I_a}\|^2$ lies in the *ambient* lifted quadratic module plus equality ideal $\mathcal{Q}(\mathbf{g}) + \mathcal{I}(\mathbf{h})$ in $\mathbb{R}[\mathbf{x}, \mathbf{t}]$ (`Full_draft.tex:505`). However, the stated conclusion claims that the *clique-restricted* quadratic module $\mathcal{Q}_a$ generated solely by the assigned clique inequalities $\{g_j\}_{j \in J_a}$ and clique equalities $\{h_{l,i}\}_{(l,i) \in H_a}$ in $\mathbb{R}[\mathbf{z}_{I_a}]$ is Archimedean without adding implied variable bounds on the clique variables. When a clique $I_a$ contains a lifting variable $t_{l,i-1}$ whose defining equation $h_{l,i-1} = 0$ is assigned to an adjacent clique rather than $I_a$, the unaugmented clique quadratic module $\mathcal{Q}_a$ lacks any upper bound on $t_{l,i-1}^2$ and is not Archimedean.
- **Counterexample (`Papers/arxiv-2512.08394/Convergence.lean`)**: `Papers.arxiv_2512_08394.not_isCliqueArchimedean_unaugmented_example` instantiates $r = 1$, $n = 2$, unit-box constraints $g_0(x_0) = 1 - x_0^2$, $g_1(x_1) = 1 - x_1^2$ (for which $K = [-1, 1]^2$ is Archimedean), constant factors $f_{0,0} = f_{0,1} = 1$, and the 2-clique tree decomposition $I_0 = \{x_0, t_{0,0}, t_{0,1}\}$ (assigned $g_0, h_{0,0}$) and $I_1 = \{x_1, t_{0,0}, t_{0,1}\}$ (assigned $g_1, h_{0,1}$). Evaluating at $(x_1, t_{0,0}, t_{0,1}) = (0, N + 1, N + 1)$ satisfies $g_1 \ge 0$ and $h_{0,1} = 0$ for arbitrarily large $N \in \mathbb{N}$, proving that $\mathcal{Q}(g_1, \pm h_{0,1}) \subseteq \mathbb{R}[x_1, t_{0,0}, t_{0,1}]$ is not Archimedean.
- **Repaired statement (`Papers/arxiv-2512.08394/Convergence.lean`)**:
  1. `Papers.arxiv_2512_08394.ambient_clique_norm_bound_of_isArchimedean` formalizes the exact ambient containment $R' - \|\mathbf{z}_{I_a}\|^2 \in \mathcal{Q}(\mathbf{g}) + \mathcal{I}(\mathbf{h})$ proved at `Full_draft.tex:505`.
  2. `Papers.arxiv_2512_08394.exists_liftedVar_bound_of_isArchimedean` and `Papers.arxiv_2512_08394.isCliqueArchimedean_lifted_augmented` prove that augmenting each clique $I_a$ with valid implied variable bounds $B_v^2 - z_v^2 \ge 0$ (which hold on the entire lifted feasible set $K'$ by Proposition 3.1) makes every clique quadratic module Archimedean without changing $K'$.

### 2. Omitted Degree-4 Monomial in the Expanded Display of Example 3.1

- **Source location**: `Full_draft.tex:278` (`Full_draft.tex`, Section 3 `LRPOP hierarchy`, Example 3.1 at `Full_draft.tex:278`–`282`).
- **Discrepancy**: Expanding the factored rank-2 polynomial
  \[
    (1+2x_1)(-2+x_2)(-x_3)(3+x_4)(2-3x_5) + (-1+x_1)(2x_2)(1+3x_3)(-x_4)(1-x_5)
  \]
  produces $+3 x_2 x_3 x_4 x_5$ from the first rank-one product and $-6 x_2 x_3 x_4 x_5$ from the second rank-one product, giving a net monomial $-3 x_2 x_3 x_4 x_5$ that is omitted in the 19-term expanded sum displayed at `Full_draft.tex:278`–`281`.
- **Counterexample (`Papers/arxiv-2512.08394/Example25.lean`)**: `Papers.arxiv_2512_08394.example25PublishedExpanded_ne_cpPoly` proves that the 19-term polynomial at `Full_draft.tex:278`–`281` is unequal to `cpPoly 2 5 example25Factors`, as evaluating both at $(x_1, x_2, x_3, x_4, x_5) = (0, 1, 1, 1, 1)$ yields $-1$ versus $-4$.
- **Repaired statement (`Papers/arxiv-2512.08394/Example25.lean`)**: `Papers.arxiv_2512_08394.example25Expanded_eq_cpPoly` proves the exact polynomial identity after restoring $-3 x_2 x_3 x_4 x_5$.
