# Curvature of Basis Exchange Walks (`arXiv:2509.18510`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Isabel Detherage, *"Curvature of basis exchange walks"* (`arXiv:2509.18510`), proving lower and upper bounds on the Ollivier–Ricci curvature of the uniform basis exchange (down-up) walk on finite matroids, along with positively curved and negatively curved examples.

## Formalization Notes

Formalization of Isabel Detherage, *"Curvature of basis exchange walks"* (`arXiv:2509.18510`, submitted `2026-01-28`, `math.PR`), compiled source `curvature_of_basis_exchange_walks.tex`.

### Note

#### 1. Definition 2.6: Minimum vs. Maximum Contraction Constant
- **Source location**: `curvature_of_basis_exchange_walks.tex`, Section 2.2 (*Ollivier--Ricci curvature*), Definition (Ollivier--Ricci curvature), lines 92–94.
- **Source statement**: Defines the Ollivier–Ricci curvature of a Markov chain $P$ over $(X, d)$ *"as the minimum $\kappa$ such that for all $S, T \in X$, $\mathcal{W}(P(S, \cdot), P(T, \cdot)) \leq (1-\kappa)\cdot d(S,T)$."*
- **Note**: Decreasing $\kappa$ increases $(1 - \kappa)\cdot d(S, T)$ since $d(S, T) \ge 0$. Thus, for every finite positive-rank matroid $M$ (both when the basis exchange graph has edges and when it is edgeless), the feasible set of constants $c \in \mathbb{R}$ satisfying $\mathcal{W}(P(S, \cdot), P(T, \cdot)) \le (1 - c)\cdot d(S, T)$ for all reachable bases $S, T$ is downward-closed, nonempty, and unbounded below, so it admits no least element (`IsLeast`). Whenever at least one edge $S \sim T$ exists, the Ollivier–Ricci curvature is the **maximum** (`IsGreatest`) of this feasible set (equivalently $\inf_{S \neq T} (1 - \mathcal{W}(P_S, P_T)/d(S, T))$). Every subsequent proof in the paper uses the maximum/infimum characterization rather than the literal minimum phrasing.
- **Lean disproofs and adjusted formulation**:
  - `Papers.arxiv_2509_18510.not_exists_isLeast_wasserstein_contraction` (`Papers/arxiv_2509_18510/LowerBound.lean`): proves unconditionally for every finite positive-rank matroid $M$ that no least contraction constant exists.
  - `Papers.arxiv_2509_18510.not_exists_isLeast_wasserstein_contraction_of_adj` and `Papers.arxiv_2509_18510.exists_kappa_isGreatest_wasserstein_contraction_of_adj` (`Papers/arxiv_2509_18510/LowerBound.lean`): proves nonexistence of a least contraction constant in the adjacent-pair formulation and proves that global Ollivier–Ricci curvature is the greatest element `IsGreatest` (built on `ProbabilityTheory.Kernel.isGreatest_setOf_forall_wasserstein_of_adj` in `PaperLib/Probability/MarkovChain/OllivierRicci.lean`).
  - `Papers.arxiv_2509_18510.not_exists_isLeast_unif_one_two` (`Papers/arxiv_2509_18510/PositiveExamples.lean`): concrete counterexample on the rank-1 uniform matroid $U_{1,2}$ (`Matroid.unif 1 2`, which has ground set size $2$, rank $1 > 0$, two adjacent bases $\{0\}$ and $\{1\}$, and global Ollivier–Ricci curvature $1$), proving `ollivierRicci = 1`, `IsGreatest { c : ℝ | ... } 1`, and `¬ ∃ m : ℝ, IsLeast { c : ℝ | ... } m`.

## Source & Attribution

- **Title**: *Curvature of basis exchange walks*
- **Author(s)**: Isabel Detherage
- **Copyright**: Copyright © 2026 Isabel Detherage (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.18510 (`arXiv:2509.18510v2`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, intermediate propositions, main theorems, corollaries, figures, and counterexamples are proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` placeholders and zero extra axioms. All paper-specific declarations live inside `namespace Papers.arxiv_2509_18510`, built on canonical matroid, graph, Markov-kernel, and Ollivier–Ricci carriers in `Mathlib`, `TauCeti`, and `PaperLib/`.

- **Compiled source covered**: Sections 1–6 (all definitions, lemmas, propositions, theorems, corollaries, Figure 1 $K_4$ table, Figure 2 Vámos matroid, Figure 3 $K_6$ outer-cycle trees, Section 6.1 rank-3 linear matroid, and Section 6.2 $K_6$ table) in `curvature_of_basis_exchange_walks.tex` (`arXiv:2509.18510`, submitted `2026-01-28`).
- **Formalization notes**: One phrasing discrepancy in Definition 2.6 (`minimum` vs. `maximum` contraction constant) is documented with both general and concrete (`Matroid.unif 1 2`) disproofs and the sharp `IsGreatest` characterization in `## Formalization Notes`.

## Shared Upstream Foundations (`PaperLib/`)

- `PaperLib/Probability/MarkovChain/OllivierRicci.lean`: Ollivier–Ricci curvature on graph metric spaces, adjacent-edge infimum reduction, primal/dual Wasserstein coupling bounds, and `IsGreatest` / `¬ BddBelow` characterization.
- `PaperLib/Combinatorics/Matroid/BasisExchangeWalk.lean`: `Matroid.BasisSet`, `basisExchangeGraph`, shortest-path metric `(S \ T).ncard`, `upNeighbors`, the basis exchange Markov kernel `Matroid.basisExchangeWalk`, and iterated-kernel path distance equivalence.
- Additional reused carriers: `PaperLib/Combinatorics/Matroid/Rank.lean` (`Matroid.unif`, `Matroid.unifOn`), `PaperLib/Combinatorics/Matroid/Representable.lean` (`Matroid.vectorMatroid`, `Matroid.IsRepresentableOver`), `PaperLib/Optimization/Combinatorial/SpanningTree.lean` (`SimpleGraph.graphicMatroid`, `SimpleGraph.IsSpanningTree`), `PaperLib/Combinatorics/BlockGraph/Cactus.lean` (`SimpleGraph.IsCactus`), and `PaperLib/Combinatorics/Graph/CycleMatroid.lean` (`Graph.cycleMatroid`).

## Module Map

| File | Contents | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2509_18510.lean` | Root umbrella module | Exports all 10 submodules |
| [Defs.lean](Papers/arxiv_2509_18510/Defs.lean) | Exchange sets, Vámos, rank-3 linear, $K_6$ bases | `exchangeJ`, `exchangeA`, `vamosMatroid`, `negCurvRankThreeMatroid`, `k6BasisS`, `k6BasisT` |
| [DownStepCoupling.lean](Papers/arxiv_2509_18510/DownStepCoupling.lean) | Case-1 invariance & down-step coupling | `upNeighbors_eq_of_notMem`, `downStepWeight`, `isDiscreteCoupling_downStepWeight`, `dist_le_two_of_downStepWeight_pos` |
| [K4Coupling.lean](Papers/arxiv_2509_18510/K4Coupling.lean) | Section 3.1 example & Figure 1 ($K_4$) | `k4_upNeighbors_*`, `k4_pairCouplingJ_values`, `k4_downStepWeight_figure1` |
| [DownStepDistance.lean](Papers/arxiv_2509_18510/DownStepDistance.lean) | Expected-distance bounds under `downStepWeight` | `pairCouplingJ_mul_dist_sum_le`, `sum_downStepWeight_mul_dist_le` |
| [LowerBound.lean](Papers/arxiv_2509_18510/LowerBound.lean) | Theorem 3.1, Corollary 3.2, Def 2.6 disproof | `le_pairOllivierRicci_of_jsum`, `ollivierRicci_ge_of_gt_rank_add_one`, `not_exists_isLeast_wasserstein_contraction` |
| [PositiveExamples.lean](Papers/arxiv_2509_18510/PositiveExamples.lean) | Corollaries 4.1–4.3, uniform & Vámos lemmas | `ollivierRicci_rank_two_pos`, `ollivierRicci_ncard_le_seven_nonneg`, `ollivierRicci_unif_eq`, `ollivierRicci_vamosMatroid_ge_quarter` |
| [DisjointCycleGraphic.lean](Papers/arxiv_2509_18510/DisjointCycleGraphic.lean) | Lemma 4.6 (disjoint circuits, cactus, graphic) | `ollivierRicci_pos_of_pairwise_disjoint_isCircuit`, `ollivierRicci_graphicMatroid_of_edgeDisjoint_cycles_pos`, `ollivierRicci_graphicMatroid_isCactus_pos`, `ollivierRicci_cycleMatroid_of_edgeDisjoint_cycles_pos` |
| [UpperBound.lean](Papers/arxiv_2509_18510/UpperBound.lean) | Proposition 5.2, Theorem 5.1, Corollary 5.3 | `neighfar_two_le_dist`, `pairOllivierRicci_le`, `ollivierRicci_le`, `ollivierRicci_lt_zero_of_sum_gt_one` |
| [RankThreeExample.lean](Papers/arxiv_2509_18510/RankThreeExample.lean) | Section 6.1 rank-3 $\mathbb{R}$-linear example | `negCurv_pairOllivierRicci_le`, `negCurv_ollivierRicci_lt_zero`, `exists_rank_three_isRepresentableOver_real_neg_ollivierRicci` |
| [K6GraphicExample.lean](Papers/arxiv_2509_18510/K6GraphicExample.lean) | Section 6.2 $K_6$ outer-path trees & table | `k6_table_graphic_example`, `k6_pairOllivierRicci_le`, `k6_ollivierRicci_lt_zero`, `exists_graphicMatroid_neg_ollivierRicci` |

## Main Results Correspondence

| Paper Result | Lean Declaration(s) |
|:--- |:--- |
| Definition 2.6 (Ollivier–Ricci curvature) | `ProbabilityTheory.Kernel.ollivierRicci`, `exists_kappa_isGreatest_wasserstein_contraction_of_adj`, `not_exists_isLeast_unif_one_two` |
| Definition 3.2 & Figure 1 ($K_4$ coupling) | `downStepWeight`, `isDiscreteCoupling_downStepWeight`, `k4_downStepWeight_figure1` |
| Theorem 3.1 | `ollivierRicci_ge_of_gt_rank_add_one`, `ollivierRicci_ge_of_eq_rank_add_one`, `ollivierRicci_eq_top_of_eq_rank` |
| Corollary 3.2 (`J`-sum lower bound) | `le_pairOllivierRicci_of_jsum`, `coe_le_ollivierRicci_of_forall_adj_jsum`, `ollivierRicci_ge_jsum` |
| Corollary 4.1 (Rank-2 positivity) | `ollivierRicci_rank_two_pos` |
| Corollary 4.2 (`|E| ≤ 7` non-negativity) | `ollivierRicci_ncard_le_seven_pos`, `ollivierRicci_ncard_le_seven_nonneg` |
| Corollary 4.3 (`#V ≤ 4` simple graphs) | `ollivierRicci_graphicMatroid_card_le_four_pos`, `ollivierRicci_graphicMatroid_card_le_four_nonneg` |
| Lemma 4.4 (Uniform matroid) | `ollivierRicci_unif_ge`, `ollivierRicci_unif_eq`, `ollivierRicci_unifOn_ge`, `ollivierRicci_unifOn_eq` |
| Lemma 4.5 (Vámoš matroid) | `vamosMatroid_pairOllivierRicci_ge_quarter`, `ollivierRicci_vamosMatroid_ge_quarter`, `ollivierRicci_vamosMatroid_pos` |
| Lemma 4.6 (Edge-disjoint cycles) | `ollivierRicci_pos_of_pairwise_disjoint_isCircuit`, `ollivierRicci_graphicMatroid_of_edgeDisjoint_cycles_pos`, `ollivierRicci_graphicMatroid_isCactus_pos`, `ollivierRicci_cycleMatroid_of_edgeDisjoint_cycles_pos` |
| Proposition 5.2 | `neighfar_two_le_dist`, `neighfar_two_le_dist_of_adj_T`, `neighfar_two_le_dist_of_adj` |
| Theorem 5.1 | `pairOllivierRicci_le`, `ollivierRicci_le`, `ollivierRicci_le_of_adj` |
| Corollary 5.3 (Negative curvature criterion) | `pairOllivierRicci_lt_zero_of_sum_gt_one`, `ollivierRicci_lt_zero_of_sum_gt_one`, `ollivierRicci_lt_zero_of_exists_adj_sum_gt_one` |
| Section 6.1 (Rank-3 linear example) | `negCurv_ollivierRicci_le` (`≤ -1/21`), `negCurv_ollivierRicci_lt_zero` |
| Section 6.2 ($K_6$ graphic example) | `k6_table_graphic_example`, `k6_ollivierRicci_le` (`≤ -2/25`), `k6_ollivierRicci_lt_zero` |
