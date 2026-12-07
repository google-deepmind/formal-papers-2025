# Assortment Optimization and the Sample Average Approximation (`arXiv:2510.00850v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Assortment Optimization and the Sample Average Approximation* by Hassaan Khalid and Bradley Sturt (`arXiv:2510.00850v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All notes below apply to the staged preprint version `arXiv:2510.00850v1` (Hassaan Khalid and Bradley Sturt, *Assortment Optimization and the Sample Average Approximation*, 2025).

### 1. Rank vs. Inverse-Rank Expression for $L_k$ (Section 2.3 & Section 4.1)

- **Source location**: `2_preliminaries.tex`, line 75 (Section 2.3), repeated in `4_accelerated_benders.tex`, line 32 (Section 4.1).
- **Source text**: Section 2.3 defines a ranking as a bijection $\sigma : \{1,\ldots,N+1\} \to \{1,\ldots,N+1\}$ under which product $i$ is preferred to product $j$ whenever $\sigma(i) < \sigma(j)$ (`2_preliminaries.tex`, line 62), and Section 2.4.1 orders products by preference so that $\sigma_k(i_{k,1}) < \cdots < \sigma_k(i_{k,N+1})$ (`2_preliminaries.tex`, line 87), i.e., $i_{k,\ell} = \sigma_k^{-1}(\ell)$ in 1-based indexing. Line 75 of `2_preliminaries.tex` writes
  $$L_k \triangleq \sigma_k^{-1}(N+1) - 1$$
  for the number of products preferred by ranking $k$ to the no-purchase option $N+1$.
- **Note**: Because $\sigma_k(i)$ denotes the preference position of product $i$ (so $i_{k,\ell} = \sigma_k^{-1}(\ell)$), the position of the no-purchase option $N+1$ in the sorted order is $\sigma_k(N+1)$, making the number of products preferred to $N+1$ equal to $\sigma_k(N+1) - 1$ (so that $i_{k,L_k+1} = \sigma_k^{-1}(\sigma_k(N+1)) = N+1$, as used in Section 3.1, Footnote 3, `3_exclusion_set.tex`, line 8). The expression $\sigma_k^{-1}(N+1) - 1$ instead evaluates the product index located in the last preference slot minus one, which does not coincide with $\sigma_k(N+1) - 1$ when $\sigma_k$ is not an involution at $N+1$.
- **Formalization resolution & verified witness**: Throughout `Papers.arxiv_2510_00850`, `numPreferred σ` formalizes the intended count `(σ (Fin.last N)).val` ($\sigma_k(N+1) - 1$ in 1-based indexing), under which $i_{k,L_k+1} = N+1$ (`sortedProduct_numPreferred` / `prefProduct_last`) and all downstream results in Sections 2–4 and Appendices A–G hold as stated. In `Preliminaries.lean`, `invRankCount σ` formalizes the literal inverse expression `(σ.symm (Fin.last N)).val`, and theorem `Papers.arxiv_2510_00850.exists_invRankCount_truncation_strict_suboptimal_fin4` exhibits a concrete instance on `Fin 4` ($N = 3$) satisfying `IsAssortmentRevenue r`, $L_1 = 2 \ge 1$, and $\sigma_1^{-1}(4) - 1 = 1 \ge 1$ for which $i_{1, (\sigma_1^{-1}(4)-1)+1} \neq 4$ and truncating the reduced MIP `(prob:misic_no_extra)` at $\sigma_1^{-1}(N+1) - 1$ caps the objective at $10$, strictly below the true optimal assortment revenue $100$.

## Source & Attribution

- **Title**: *Assortment Optimization and the Sample Average Approximation*
- **Author(s)**: Hassaan Khalid, Bradley Sturt
- **Copyright**: Copyright © 2025 Hassaan Khalid, Bradley Sturt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.00850 (`arXiv:2510.00850v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: All mathematical definitions, optimization formulations, lemmas, propositions, theorems, claims, and illustrative examples in Sections 2–4, Section 5.1.2 (out-of-sample SAA validation unbiasedness and upward SAA optimality bias), Appendices A–G, and Appendix H.1.3 (initial Benders cuts) of `arXiv:2510.00850v1` are formalized inside `namespace Papers.arxiv_2510_00850`.
- **Empirical & complexity remarks**: Numerical experiments and solver timing tables in Section 5 and Appendix H are empirical and outside formalization scope. Asymptotic random-access operation counts (such as the $\mathcal{O}(L_k \log L_k)$ runtime of the pool-adjacent-violators implementation cited from Ahuja and Orlin 2001 in Section 4.2.1, and $\mathcal{O}(L_k)$ scan counts) are informal algorithmic remarks; the mathematical separable convex chain decomposition (`chainDualObj_eq_sum_chainTermObj`, `convexOn_chainTermObj`), compactness and existence of Phase 1 optimal cuts (`exists_isOptimalChainCut`), closed-form Phase 2 optimality (`prop_phase2_optimal`), and exact four-subroutine Pareto transformation (`transformChainCut_spec`, `transformChainCut_optimal_and_pareto`) are proved in full.

## Module Structure

| Module | Source Sections | Key Formalized Results |
|:--- |:--- |:--- |
| `Preliminaries.lean` | Sections 2.1–2.3, 5.1.2 | Random utility maximization (`rumExpectedRev`), SAA (`saaObjective`, validation unbiasedness `integral_saaObjective_validation_eq`, upward bias `sup_rumExpectedRev_le_integral_sup_saaObjective`), ranking aggregation (`saaObjective_eq_rankingObjective`), cutoff count `numPreferred`, WLOG removal of `numPreferred = 0` rankings, and `Fin 4` notation-discrepancy witness. |
| `BendersPreliminaries.lean` | Section 2.4, Appendix A | Binary/relaxed assortment convex hull (`convexHull_binaryAssortment`), Bertsimas–Mišić MIP equivalence (`misicObjective_eq_rankingObjective_of_isMisicFeasible`), inner primal–dual strong LP duality (`inner_strong_duality`), outer/semi-infinite master equivalence (`misic_outer_equivalence`, `isSemiInfiniteOuterFeasible_iff_isOuterFeasible`), and finite-cut stopping (`isOuterOptimal_of_isFiniteCutOuterOptimal`). |
| `ExclusionSet.lean` | Section 3, Appendix B | Reduced cutoff MIP (`misicYEquivReducedMisicY`), prefix-collision inequality-to-equality lemma (`isPrefixInequalityConsistent_iff_isPrefixEqualityConsistent`), strict LP tightness example (`tightnessExample_extra_lp_strictly_tighter`, `100 < 225 / 2`), exclusion-set formulation equivalence (`extraMisicEquivExclusionSet`, `Theorem:Formulation`), variable/constraint bounds, and unit-budget LP integrality (`unitBudget_lp_equivalence_and_integrality`). |
| `DualReformulation.lean` | Section 4.1, Appendix C | Dual and chain Pareto dominance (`DominatesDualCut`, `DominatesChainCut`, binary vertex equivalences), chain-constrained dual problem (`ChainDualFeasible`, `chainDualObj`), forward/reverse mappings `dualCutOfChain` and `chainOfDualCut` (`thm_reform_easy`, `thm_reform_hard`), and value/Pareto equivalence (`sInf_chainDualObj_eq_innerValue`, `thm_reform`). |
| `ParetoStructure.lean` | Sections 4.2–4.3, Appendices D, E, H.1.3 | Separable convex chain decomposition (`chainDualObj_eq_sum_chainTermObj`, `convexOn_chainTermObj`, `exists_isOptimalChainCut`), Phase 2 closed-form optimal cut (`phase2ChainCut`, `prop_phase2_optimal`), initial cut (`initialChainCut`), threshold index `thresholdIdx`, four Pareto properties (`IsParetoStructured`), and Examples 1–4 (`example_property1_violated`–`example_property4_violated`). |
| `GapClosure.lean` | Section 4.4, Appendices G.1–G.3 | Second-highest considered revenue `secondMaxConsideredRev`, Subroutines 1–3 (`subroutine1`, `subroutine2`, `subroutine3`), backward-induction monotonicity and summand bounds, and `prop_subroutine_1`, `prop_subroutine_2`, `prop_subroutine_3`. |
| `ReverseFlattening.lean` | Section 4.4, Appendix G.4 | Tail revenue cap `tailMaxRev` / `subroutine4Cap`, Subroutine 4 (`subroutine4`), both tail-revenue regimes (`subroutine4_case1_thresholdIdx_and_apply`, `subroutine4_case2_splitIdx_bounds`, `subroutine4_case2_apply`), and `prop_subroutine_4`. |
| `StructuredNonDominance.lean` | Appendix F (Cases 1–5) | Exhaustive five-regime non-dominance analysis (`prop_case1`–`prop_case5`) and mutual non-dominance of structured chain cuts (`not_dominatesChainCut_of_isParetoStructured`). |
| `ParetoCharacterization.lean` | Sections 4.3–4.4, Appendix F | Full transformation operator `transformChainCut` (`transformChainCut_spec`), necessity (`thm_transformation`), structured-dominator reduction (`lem_transformation_property_domination`), sufficiency (`thm_sufficient`), exact Pareto biconditional (`isParetoChainCut_iff_isParetoStructured`), Phase 1 & 2 Pareto dual cut synthesis (`exists_phase1_optimal_pareto_dualCut`, `phase2ParetoDualCut_optimal_and_pareto`), and joint intended-domain witness (`intended_domain_joint_witness`). |
