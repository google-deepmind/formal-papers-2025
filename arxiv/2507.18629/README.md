# Formalization of *On $t$-intersecting Families of Spanning Trees* (`arXiv:2507.18629v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On $t$-intersecting Families of Spanning Trees*
- **Author(s)**: Pitchayut Saengrungkongka
- **Copyright**: Copyright © 2025 Pitchayut Saengrungkongka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.18629 (`arXiv:2507.18629v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and tightness constructions in the compiled source `tree_paper_O_n_.tex` (`arXiv:2507.18629v1`). All Lean declarations sit inside `namespace Papers.arxiv_2507_18629`, reuse canonical set-family, Boolean-measure, Lovász Local Lemma, and Cayley tree foundations from `Mathlib` and `PaperLib`, and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero `sorry`.

Where the source text states conditions that fail under edge or inverted parameter choices, the Lean statements incorporate the sharp repaired hypotheses and record concrete finite counterexamples to the unamended wording; see `## Formalization Notes` below for details. In addition, the $t = 1$ theorem (`\label{thm:original}`, `card_le_two_mul_pow_add_card_sub_two_of_one_intersecting`) is proved directly under standard Lean axioms via `small_t_spread_reduction` and the avoiding-tree bounds, alongside the full unified proof of `\label{thm:main}` across both small-$t$ and large-$t$ regimes (`exists_const_card_le_of_tIntersecting`).

## Formalization Notes

All entries below document statement discrepancies in the compiled source `tree_paper_O_n_.tex` (`arXiv:2507.18629v1`), paired with a compiling finite counterexample under the stated assumptions and the sharp repaired Lean formalization.

1. **Definition of $(r, t)$-spreadness and relative maximum degree decay**
   - **Source location**: `tree_paper_O_n_.tex:274–280` (`\label{subsec:spread}`, `arXiv:2507.18629v1`).
   - **Discrepancy**: The text defines a family $\mathcal{A} \subseteq 2^{[N]}$ to be $(r, t)$-spread if $\mathcal{A}(T)$ is $r$-spread for every $t$-element subset $T \subseteq [N]$, and immediately concludes that $d_i(\mathcal{U}) \le r^{-(i - j)} d_j(\mathcal{U})$ whenever $i > j$ and $j \le t$. Because subsets $T$ with $|T| < t$ are not constrained, the decay inequality can fail for $j < t$.
   - **Counterexample**: On `Fin 4`, the nonempty $3$-uniform family $\mathcal{U} = \{\{0, 1, 2\}, \{0, 1, 3\}\}$ satisfies the exact-size $(10, 3)$-spread condition (`Papers.arxiv_2507_18629.IsExactSizeTSpread 10 3 𝒰`), yet $d_2(\mathcal{U}) = 1 > \frac{1}{100} = 10^{-2} d_0(\mathcal{U})$ (`Papers.arxiv_2507_18629.exists_isExactSizeTSpread_not_relMaxDegreeAt_le_fin_four` in [SpreadPreliminaries.lean](Papers/arxiv_2507_18629/SpreadPreliminaries.lean)).
   - **Repair**: `Papers.arxiv_2507_18629.IsRTSpread r t 𝒰` requires $\mathcal{U}(T)$ to be $r$-spread for every $T$ with $|T| \le t$, under which `Papers.arxiv_2507_18629.IsRTSpread.relMaxDegreeAt_le` holds for all $j \le t$ and $j < i$ (and is satisfied by $\mathcal{T}_n$ in `Papers.arxiv_2507_18629.treeEdgeFamily_isRTSpread`).

2. **Neighbor-only conditioning in the negative dependency graph definition**
   - **Source location**: `tree_paper_O_n_.tex:680–684` (`\label{subsec:llll}`, `arXiv:2507.18629v1`).
   - **Discrepancy**: The definition of a negative dependency graph $G$ checks only the single conditional inequality $\mathbb{P}(A_i \mid \bigwedge_{j,\, (j, i) \in E(G)} \overline{A_j}) \le \mathbb{P}(A_i)$ over neighbors of $i$ (omitting quantification over arbitrary subsets $I$ of non-neighbors of $i$).
   - **Counterexample**: On the uniform two-point probability space `Bool` with edgeless graph $G = \bot$, complementary events $A_0 = \{\mathrm{true}\}$, $A_1 = \{\mathrm{false}\}$, and weights $x_0 = x_1 = 1 / 2$, every displayed hypothesis of `\label{lem:llll}` holds (conditioning on the empty neighbor intersection gives probability $1/2 \le 1/2$), yet $\mathbb{P}(\overline{A_0} \wedge \overline{A_1}) = 0 < \frac{1}{4} = \prod_i (1 - x_i)$ (`Papers.arxiv_2507_18629.exists_neighborCond_counterexample_llll` in [LopsidedLocalLemma.lean](Papers/arxiv_2507_18629/LopsidedLocalLemma.lean)).
   - **Repair**: `Papers.arxiv_2507_18629.IsNegativeDependencyGraph` ([NegativeDependency.lean](Papers/arxiv_2507_18629/NegativeDependency.lean)) requires $\mathbb{P}(A_i \cap \bigcap_{j \in I} A_j^c) \le \mathbb{P}(A_i)\,\mathbb{P}(\bigcap_{j \in I} A_j^c)$ for all finite subsets $I$ of distinct non-neighbors of $i$ in $G$, matching Erdős–Spencer (1991).

3. **Missing upper bound $x_i < 1$ in the Lopsided Lovász Local Lemma**
   - **Source location**: `tree_paper_O_n_.tex:689` (`\label{lem:llll}`, `arXiv:2507.18629v1`).
   - **Discrepancy**: The statement assumes $x_1, \dots, x_n > 0$ without requiring $x_i < 1$. When $x_i > 1$, the product $\prod_{j \in N_G(i)} (1 - x_j)$ and inductive ratios no longer match the lower bound $\prod_i (1 - x_i)$.
   - **Counterexample**: On the uniform four-point space `Bool × Bool` with $G = \bot$, independent coordinate events $A_0 = \{\omega \mid \omega_1 = \mathrm{true}\}$, $A_1 = \{\omega \mid \omega_2 = \mathrm{true}\}$, and weights $x_0 = x_1 = 2 > 0$, `IsNegativeDependencyGraph ⊥ A P` and $\mathbb{P}(A_i) = \frac{1}{2} \le 2$ hold, yet $\mathbb{P}(\overline{A_0} \wedge \overline{A_1}) = \frac{1}{4} < 1 = (1 - 2)^2$ (`Papers.arxiv_2507_18629.exists_gt_one_weight_counterexample_llll` in [LopsidedLocalLemma.lean](Papers/arxiv_2507_18629/LopsidedLocalLemma.lean)).
   - **Repair**: `Papers.arxiv_2507_18629.lopsided_lovasz_local_lemma` imposes $0 \le x_i < 1$ for all $i \in J$.

4. **Inverted adjacency condition in the forest negative dependency graph**
   - **Source location**: `tree_paper_O_n_.tex:764–766` (`\label{lem:dep_graph}`, `arXiv:2507.18629v1`).
   - **Discrepancy**: The lemma puts $(i, j) \in E(G)$ if and only if $H_i$ and $H_j$ are $F$-disjoint, whereas a negative dependency graph requires *non-neighbors* to be $F$-disjoint (so edges must join pairs $H_i, H_j$ that are *not* $F$-disjoint).
   - **Counterexample**: On `Fin 3` with $F = \bot$ and $H_0 = \{s(0, 1)\}$, $H_1 = \{s(0, 2)\}$, $H_2 = \{s(1, 2)\}$, $H_0$ and $H_1$ share vertex $0$ and are therefore not neighbors in the literal graph $G_{\mathrm{lit}}$, yet $\mathbb{P}(A_{H_0} \cap \overline{A_{H_1}}) = \frac{1}{3} > \frac{2}{9} = \mathbb{P}(A_{H_0})\,\mathbb{P}(\overline{A_{H_1}})$ (`Papers.arxiv_2507_18629.exists_fDisjoint_depGraph_not_negativeDependency_fin_three` in [ForestDependency.lean](Papers/arxiv_2507_18629/ForestDependency.lean)).
   - **Repair**: `Papers.arxiv_2507_18629.forestDepGraph F H` makes distinct $i \ne j$ adjacent whenever `¬ FDisjoint F (H i) (H j)`, yielding `Papers.arxiv_2507_18629.isNegativeDependencyGraph_forestDepGraph`.

5. **Missing edge-exclusion hypothesis $e \notin E(F)$ in the edge probability bound**
   - **Source location**: `tree_paper_O_n_.tex:803–806` (`\label{cor:prob_edge}`, `arXiv:2507.18629v1`).
   - **Discrepancy**: The corollary states $\mathbb{P}(A_e) \le 2 / n$ "for any edge $e$", omitting the condition $e \notin E(F)$.
   - **Counterexample**: On `Fin 3` with $F = \{s(0, 1)\}$ and $e = s(0, 1) \in E(F)$, every spanning tree extending $F$ contains $e$, so $\mathbb{P}(A_e) = 1 > \frac{2}{3}$ (`Papers.arxiv_2507_18629.exists_mem_edgeSet_prob_gt_two_div_card_fin_three` in [TreeSpread.lean](Papers/arxiv_2507_18629/TreeSpread.lean)).
   - **Repair**: `Papers.arxiv_2507_18629.prob_edge_le` and `Papers.arxiv_2507_18629.card_filter_mem_edgeSet_le` require `e ∉ F.edgeSet`.

6. **Missing nonemptiness / ambient-cardinality condition in the nontrivial core structure theorem**
   - **Source location**: `tree_paper_O_n_.tex:569–581` (`\label{thm:structure}`, `arXiv:2507.18629v1`).
   - **Discrepancy**: The definition of a nontrivial $t$-intersecting family and `\label{thm:structure}` assume $N, r, q, t \ge 1$ and $\varepsilon r \ge 24 q$, without requiring $\mathcal{S} \neq \emptyset$ (or $t \le N$). When $N < t$, the empty family $\mathcal{S} = \emptyset$ is vacuously $t$-intersecting and contains no $t$-element subset, yet no $t$-element subset $T \subseteq [N]$ exists.
   - **Counterexample**: On `Fin 2` with $r = 200$, $q = t = 3$, $\varepsilon = 1 / 2$ ($\varepsilon r = 100 \ge 72 = 24 q$), the nonempty $(200, 3)$-spread family $\mathcal{A} = \{\emptyset\}$ and $\mathcal{S} = \emptyset \subseteq \binom{\mathrm{Fin}\,2}{\le 3}$ satisfy all displayed hypotheses, yet no $3$-element subset $T \subseteq \mathrm{Fin}\,2$ exists (`Papers.arxiv_2507_18629.exists_isNontriviallyTIntersecting_not_exists_card_eq_fin_two` in [SpreadApproximation.lean](Papers/arxiv_2507_18629/SpreadApproximation.lean)).
   - **Repair**: `Papers.arxiv_2507_18629.IsNontrivialTIntersecting t 𝒮` in [SpreadApproximation.lean](Papers/arxiv_2507_18629/SpreadApproximation.lean) requires `𝒮.Nonempty` (which automatically forces $t \le N$), under which `Papers.arxiv_2507_18629.structure_of_nontrivial_tIntersecting` holds verbatim.

## Module Map

| Module | Source Sections & Labels | Principal Declarations |
| :--- | :--- | :--- |
| [arxiv-2507.18629.lean](Papers/arxiv_2507_18629/) | Root export | Re-exports all 13 modules below |
| [SpreadPreliminaries.lean](Papers/arxiv_2507_18629/SpreadPreliminaries.lean) | Sec. 2 (`lem:binom_bound`, `eq:d_i`, `subsec:spread`, `lem:spread_family`) | `choose_le_exp_mul_div_pow`, `relMaxDegreeAt`, `IsRTSpread`, `IsRTSpread.relMaxDegreeAt_le`, `exists_linkAt_isRSpread_and_card_le`, `exists_isExactSizeTSpread_not_relMaxDegreeAt_le_fin_four` |
| [TaoSpreadLemma.lean](Papers/arxiv_2507_18629/TaoSpreadLemma.lean) | Sec. 2.2 (`lem:spread_lemma`) | `spread_lemma` |
| [DensityBoost.lean](Papers/arxiv_2507_18629/DensityBoost.lean) | Sec. 3 (`sec:density_boost`, `lem:density_boost`) | `densityBoostDelta`, `density_boost_core`, `density_boost_of_delta`, `exists_density_boost` |
| [SpreadApproximation.lean](Papers/arxiv_2507_18629/SpreadApproximation.lean) | Sec. 4 (`lem:find_spread_set`, `lem:strong_spread_approx`, `thm:structure`) | `find_spread_set`, `strong_spread_approx`, `IsNontrivialTIntersecting`, `structure_of_nontrivial_tIntersecting`, `exists_isNontriviallyTIntersecting_not_exists_card_eq_fin_two` |
| [NegativeDependency.lean](Papers/arxiv_2507_18629/NegativeDependency.lean) | Sec. 5.1 (`subsec:llll`) | `neighborIn`, `IsNegativeDependencyGraph`, `IsNegativeDependencyGraph.cond_measureReal_le`, `isNegativeDependencyGraph_of_isEventDependencyDigraph` |
| [LopsidedLocalLemma.lean](Papers/arxiv_2507_18629/LopsidedLocalLemma.lean) | Sec. 5.1 (`lem:llll`) | `lopsided_lovasz_local_lemma`, `lopsided_lovasz_local_lemma_const`, `card_filter_forall_notMem_ge_of_negativeDependency`, `exists_neighborCond_counterexample_llll`, `exists_gt_one_weight_counterexample_llll` |
| [CountingTrees.lean](Papers/arxiv_2507_18629/CountingTrees.lean) | Sec. 5 & 5.3 (`lem:counting_trees`, `cor:trivial_case`) | `sum_isTree_prod_pow_ncard_neighborSet`, `forestExtensionEquiv`, `card_spanningTrees_containing_eq`, `IsMatchingGraph`, `card_spanningTrees_containing_of_isMatchingGraph`, `card_spanningTrees_containing_le_of_not_isMatchingGraph` |
| [StarLikeTrees.lean](Papers/arxiv_2507_18629/StarLikeTrees.lean) | Sec. 1, 5 & 5.3 (`lem:few_star_like_trees`) | `SimpleGraph.IsStar`, `ncard_inter_edgeSet_le_one_of_isStar`, `ncard_setOf_isStar_notMem_edgeSet_le`, `IsStarLike`, `card_isTree_isStarLike_le`, `card_isTree_isStarLike_twelve_explicit_le`, `card_isTree_isStarLike_twelve_le` |
| [TreeSpread.lean](Papers/arxiv_2507_18629/TreeSpread.lean) | Sec. 5 & 5.1 (`cor:tree_spread`, `cor:prob_edge`) | `spanningTreeFinset`, `treeEdgeFamily`, `prob_edge_le`, `treeEdgeFamily_isRTSpread`, `exists_mem_edgeSet_prob_gt_two_div_card_fin_three` |
| [ForestDependency.lean](Papers/arxiv_2507_18629/ForestDependency.lean) | Sec. 5.1 (`lem:forest_independent`, `lem:dep_graph`) | `FDisjoint`, `card_spanningTrees_sup_mul_eq`, `forestDepGraph`, `isNegativeDependencyGraph_forestDepGraph`, `exists_fDisjoint_depGraph_not_negativeDependency_fin_three` |
| [SpreadCoreReduction.lean](Papers/arxiv_2507_18629/SpreadCoreReduction.lean) | Sec. 6 (`sec:main_proof`) | `maxDegreeAt_treeEdgeFamily_le`, `extract_matching_or_card_le_of_core`, `small_t_spread_reduction`, `large_t_spread_reduction`, `exists_nat_log_lt_rpow_regime` |
| [AvoidingTrees.lean](Papers/arxiv_2507_18629/AvoidingTrees.lean) | Sec. 5.2 & 6 (`lem:counting_avoiding_trees`) | `card_avoiding_trees_ge_of_not_isStarLike`, `card_avoiding_trees_ge_of_isStarLike_not_isStar`, `card_avoiding_trees_ge_of_isStarLike_not_isStar_large`, `two_le_ncard_spanningTrees_containing_inter_lt_of_isStar` |
| [MainTheorem.lean](Papers/arxiv_2507_18629/MainTheorem.lean) | Sec. 1 & 6 (`thm:main`, `thm:original`) | `exists_const_card_le_of_tIntersecting`, `exists_const_card_le_of_tIntersecting_fin`, `card_le_two_mul_pow_add_card_sub_two_of_one_intersecting`, `exists_tIntersecting_card_eq_two_pow_mul_pow`, `exists_oneIntersecting_card_eq_two_mul_pow_add_sub_two`, `exists_tight_tIntersecting_fin_of_const`, `exists_tight_oneIntersecting_fin_two_pow_nineteen` |
