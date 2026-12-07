# Formalization of `arXiv:2504.03996v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Samuel Burer, Karthik Natarajan, and Rick Willemsen,
> *On the Semidefinite Representability of Continuous Quadratic Submodular Minimization
> With Applications to Pricing and Moment Problems*, `arXiv:2504.03996v3` (`main1.tex`).

## Overview and Carriers

- All declarations are isolated inside `namespace Papers.arxiv_2504_03996`, verified `sorry`-free under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`TauCeti.IsSubmodular`, `Matrix.PosSemidef`, `Matrix.PosDef`, `Matrix.SymmFrobenius`, `ProperCone.psdCone`, `ProperCone.nonnegOrthant`, `ProperCone.prodLp`, `SimpleGraph.lapMatrix`, and `MeasureTheory.Measure`).
- Section 2 proves unconditional tightness of the RLT-upper-bound SDP relaxation (Eq. (2)) for all `n ≤ 3` (`qsmb_sdp_tight_three`, `qsmb_sdp_tight_of_le_three`, `box_qsmb_sdp_tight_of_le_three`; Theorem 1) and strict failure for every `n ≥ 4` (`not_qsmbSDPTightAt_of_four_le`, `qsmbSDPTightAt_iff_le_three : QSMBSDPTightAt n ↔ n ≤ 3`) via the 4-dimensional rational counterexample (Example 4, Proposition 12) and full-RLT plus 16-triangle-inequality certificate (Section 6.4).
- Sections 3–5 formalize the moment-cone duality (Proposition 6), exact SDP representations of $\mathcal{M}_0$ and $\mathcal{K}_0$ (Proposition 7), distributionally robust optimization (Proposition 8, without Slater interiority), and covariance bounds (Proposition 9) for `n ≤ 3`, closed-form bivariate (Proposition 10) and `n`-dimensional overlap (Proposition 11 and Corollary 1) covariance bounds, `n = 3` multi-product pricing (Section 5.2), distributionally robust stratified sampling allocation (Section 5.3, Table 4), grounded graph Laplacian subquantile bounds (Section 5.4, unconditional over both $\mathcal{P}$ and $\mathcal{Q}$ for all `n`), minimum expected Laplacian energy (Section 5.4, general-`n` SDP lower bound and `n ≤ 3` exactness), the Table 1 footnote QUBO diagonal-shift identity and spectral PSD theorem, and Section 7 block-separable sparsity decompositions for arbitrary finite partitions.

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Defs.lean` | Sections 1–2 | `quadFun`, `frobInner`, `sdpObj`, `IsSubmodularMatrix`, `IsDRSubmodularMatrix`, `isSubmodular_quadFun_iff`, `unitBox`, `boxAffineMap`, `qsmbOptVal`, `RLTUpperBound`, `borderedMatrix`, `qsmbSDPFeasible`, `qsmbSDPOptVal`, `qsmb_sdp_tight_zero`, `qsmb_sdp_tight_one` |
| `QSMBRay.lean` | Sections 2 & 6 | `activeRLTSet`, `exists_rankOne_tangent`, `exists_ray_exit_step` |
| `QSMBRankTwo.lean` | Sections 2 & 6 | `exists_rankOne_pos_of_submodular`, `exists_ray_exit_step'`, `exists_rankOne_nonneg_tangent` |
| `QSMBVerification.lean` | Sections 2 & 6 | `optFace`, `exists_psd_rank_factor`, `exists_rankTwo_ray_step_signed` |
| `QSMBLowDim.lean` | Sections 2 & 6 | `qsmb_sdp_tight_two`, `qsmb_sdp_tight_of_posSemidef` |
| `PatakiAndCP.lean` | Section 2.2 | `borderedRank`, `activeRLTCount`, `pataki_rank_bound`, `pataki_low_rank_cases` (Lemma 1), `cpBoxCone`, `homogSDPSet`, `qsmb_sdp_tight_of_mem_cpBoxCone` (Lemma 2), `exists_sorted_perm_qsmbSDPFeasible` |
| `RankTwoFace.lean` | Sections 2.3 & 6.1 | `rank_two_mem_cpBoxCone` (Lemma 4), `exists_rankTwo_or_rankThree_of_not_ge` (Lemma 5), `qsmb_sdp_tight_or_properFace_rank_ge_three` (Proposition 3) |
| `BoundaryAndDiagonal.lean` | Sections 2.3, 6.2–6.3 | `nearly_maximal_all_diag_mem_cpBoxCone`, `nearly_maximal_one_diag_mem_cpBoxCone` (Lemma 6), `pro_diag` (Proposition 4), `cols_eq_of_isSLowerActive` (Lemma 7), `qsmb_sdp_tight_of_exists_isSLowerActive` (Proposition 5) |
| `Counterexample.lean` | Sections 2.3 & 6.4 | `counterQ`, `counterC`, `pro_counter` (Example 4, Proposition 12), `FullRLTFeasible`, `SatisfiesTriangleIneqs` (Section 6.4 triangle inequalities), `exists_fullRLT_triangle_strict_gap`, `exists_qsmb_sdp_strict_gap_of_four_le`, `exists_qsmbSDPOptVal_lt_qsmbOptVal_of_four_le` |
| `TightRelaxation.lean` | Section 2.3 | `qsmb_sdp_tight_succ`, `QSMBSDPTightAt`, `qsmb_sdp_tight_three`, `qsmb_sdp_tight_of_le_three` (Theorem 1), `box_qsmb_sdp_tight_of_le_three`, `not_qsmbSDPTightAt_of_four_le`, `qsmbSDPTightAt_iff_le_three` |
| `PricingAndRobust.lean` | Sections 1.1, 2.1 & 5.2 | `kim_kojima_sdp_tight` (Proposition 1), `burer_anstreicher_sdp_tight_two` (Proposition 2), `multiProductProfit`, `multiProductPricing_with_cost_le_sdp`, `multiProductPricing_with_cost_sdp_exact_of_le_three`, `pricingOpt_is_global_max`, `pricing_sdp_exact_val` |
| `MomentCones.lean` | Section 3.1 | `MomentSpace`, `ambiguitySetP`, `momentConeM`, `copositiveSubmodConeK`, `momentSDPSet`, `copositiveSubmodSDPSet`, `isClosed_momentConeM` |
| `MomentDuality.lean` | Section 3.1 | `innerDual_momentConeM`, `innerDual_copositiveSubmodConeK` (Proposition 6), `copositiveSubmodConeK_eq_copositiveSubmodSDPSet_of_le_three`, `momentConeM_eq_momentSDPSet_of_le_three` (Proposition 7), `nonempty_ambiguitySetP_iff_sdp_of_le_three` (Eq. (8)) |
| `DROTheorem.lean` | Sections 3.2–3.3 | `piecewiseQuadCost`, `dro_weak_duality`, `dro_inner_eq_sdpOptVal`, `dro_inner_eq_sdpOptVal_of_le_three`, `dro_le_sdpOptVal`, `dro_eq_sdpOptVal`, `dro_eq_sdpOptVal_of_le_three` (Proposition 8), `delageYe_nonempty_iff`, `delageYe_dro_weak_duality`, `exists_nonPosSemidef_ambiguitySetP_nonempty` |
| `CovarianceBounds.lean` | Sections 4.1–4.2 | `nonempty_covarianceProblemFeasible_iff` (Lemma 3), `covarianceProblemOptVal_le_sdpOptVal`, `covarianceProblemOptVal_eq_sdpOptVal_of_le_three` (Proposition 9), `expected_prod_le_min_bounds`, `bivariateCrossMomentOptVal_eq`, `bivariateCrossMomentSDPOptVal_eq` (Proposition 10) |
| `CovarianceClosedForm.lean` | Section 4.3 | `allPairsHalfMatrix` (Section 4.3 all-pairs matrix), `MarginalsOverlap` (Section 4.3 marginal overlap condition), `covarianceProblemOptVal_allPairs_le_sum_min`, `exists_comonotone_extremal_measure`, `allPairsCrossMomentOptVal_eq` (Proposition 11), `allPairsCrossMomentOptVal_eq_of_const` (Corollary 1) |
| `StratifiedAllocation.lean` | Section 5.3 | `allocLoss`, `allocDRO_eq_sdpOptVal_of_le_three`, `allocDelageYe_le_sdpOptVal`, `alloc_expected_cond_var`, `alloc_delageYe_exact`, `alloc_delageYe_mQ_optimal`, `alloc_P_at_mP`, `alloc_P_at_mQ`, `alloc_P_mP_unique_optimal`, `alloc_P_mP_optimal` (Table 4) |
| `GraphApplications.lean` | Sections 5.4, 7 & Table 1 fn. | `groundedLapMatrix`, `groundedGraphQuadEnergy`, `lapMatrix_mulVec_const`, `posDef_groundedLapMatrix_of_connected`, `subquantile_zero_eq_expectation`, `groundedSubquantile_lower_bound_P` (unconditional for all `n`), `groundedSubquantile_P_eq_sdp_of_le_three`, `subquantile_lower_bound_Q` (Section 5.4 subquantile bounds), `minExpectedGraphEnergy_ge_neg_covarianceSDPOptVal`, `minExpectedGraphEnergy_eq_neg_covarianceProblemOptVal_of_le_three`, `bivariatePairwiseEnergyBound_le` (Section 5.4 Laplacian energy), `qubo_convex_shift_eq`, `qubo_convex_shift_posSemidef`, `qubo_convex_shift_minEigenvalue_posSemidef` (Table 1 footnote), `qsmb_block_separable_eq` (Section 7 for arbitrary finite block partitions) |

## Formalization Notes

None.

## Source & Attribution

- **Title**: *On the Semidefinite Representability of Continuous Quadratic Submodular Minimization With Applications to Pricing and Moment Problems*
- **Author(s)**: Samuel Burer, Karthik Natarajan, Rick Willemsen
- **Copyright**: Copyright © 2026 Samuel Burer, Karthik Natarajan, Rick Willemsen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.03996 (`arXiv:2504.03996v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
