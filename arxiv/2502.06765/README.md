# Are all models wrong? Fundamental limits in distribution-free empirical model falsification

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the main text and appendix of Manuel M. Müller, Yuetian Luo, and Rina
Foygel Barber, *Are all models wrong? Fundamental limits in distribution-free empirical model
falsification* (`arXiv:2502.06765`).

## Source & Attribution

- **Title**: *Are all models wrong? Fundamental limits in distribution-free empirical model
  falsification*
- **Author(s)**: Manuel M. Müller, Yuetian Luo, Rina Foygel Barber
- **Copyright**: Copyright © 2025 Manuel M. Müller, Yuetian Luo, Rina Foygel Barber (retained under
  CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.06765 (`arXiv:2502.06765v2`, dated 2025-06-05; `arXiv
  math.ST (2025)`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, lemmas, propositions, theorems, corollaries, and
supporting remarks from `main.tex` (Sections 2–5) and `supp.tex` (Appendices A–C) of
`arXiv:2502.06765` are formalized and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no extra axioms or external megatheorems. All paper
declarations live inside `namespace Papers.arxiv_2502_06765` and are re-exported from
`Papers/arxiv_2502_06765.lean`.

A reusable lower-tail concentration theorem for strongly `(a, b)`-self-bounding functions with
`a ≥ 1` (Boucheron, Lugosi, and Massart, *Concentration Inequalities*, 2013, Theorem 6.20), used
in the occupancy extension bound (`lem:occupancy_extension`), is proved under standard Lean axioms
in `PaperLib.Probability.SelfBounding.Strong`.

## Section-to-Module Map

| Paper section / item | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2 (`def:L_U_DF`, Footnote 1, `eqn:trivial_alpha`), Section 3.1 | `Papers.arxiv_2502_06765.Defs` | `modelRisk`, `modelClassRisk`, `empiricalRisk`, `empiricalClassRisk`, `truncEmpiricalRisk`, `truncEmpiricalClassRisk`, `Interpolates`, `DFLowerBound`, `DFUpperBound`, `RandDFLowerBound`, `RandDFUpperBound`, `trivialRandLowerBound`, `interpolationCapacity`, `posInterpolationCapacity` |
| Section 3.2–3.3 (`eqn:lower_bound_E`, `thm:low_complexity`, `cor:low_complexity_interpolation_capacity`, Footnote 4, `thm:high_complexity`, `cor:high_complexity_interpolation_capacity`), Appendix A.2 | `Papers.arxiv_2502_06765.Extremes` | `lintegral_empiricalClassRisk_le`, `ermLowerBound`, `dfLowerBound_ermLowerBound`, `ae_pos_ermLowerBound_of_posInterpolationCapacity_lt`, `zeroOneLoss`, `constClassifierClass`, `interpolationCapacity_constClassifierClass_eq_one`, `posInterpolationCapacity_constClassifierClass_eq_top`, `exists_constantClassifier_capacity_gap_witness`, `prob_gt_empiricalClassRisk_le`, `rand_prob_gt_empiricalClassRisk_le`, `prob_pos_le_of_interpolationCapacity`, `rand_prob_pos_le_of_interpolationCapacity` |
| Appendix A.1 (`thm:low_complexity_bounded_loss`, `thm:low_complexity_trunc_loss`, `lemma:empirical_multiplicative_chernoff`), Section 5 holdout bound | `Papers.arxiv_2502_06765.TighterBounds` | `chernoffDelta`, `empirical_multiplicative_chernoff`, `ermTruncLowerBound`, `dfLowerBound_ermTruncLowerBound`, `ermBoundedLowerBound`, `dfLowerBound_ermBoundedLowerBound`, `holdoutUpperBound`, `dfUpperBound_holdoutUpperBound` |
| Appendix B (`lem:occupancy`, `lem:occupancy_extension`) | `Papers.arxiv_2502_06765.Occupancy` | `uniqueCount`, `esymm_simplex_le`, `prob_uniqueCount_le_sub_one`, `prob_uniqueCount_le_sub_one_of_supported`, `occupancyExtensionRadius`, `lee_barber_occupancy_expectation_ineq`, `prob_uniqueCount_le_sub_radius`, `prob_uniqueCount_le_sub_radius_of_supported` |
| Section 4 shared regression carriers | `Papers.arxiv_2502_06765.Regression` | `sqLoss`, `rowMatrix`, `gramMatΩ`, `gramMat`, `invSqrtDetGramΩ` |
| Section 4.1 (`thm:piecewise_constant_example`), Appendix B (`thm:piecewise_constant_example_extension`, `thm:piecewise_constant_example_extension_trunc_loss`) | `Papers.arxiv_2502_06765.PiecewiseConstant` | `piecewiseConstClass`, `interpolationCapacity_piecewiseConstClass_ge`, `pwcLowerBound`, `dfLowerBound_pwcLowerBound`, `ae_pos_pwcLowerBound_of_noAtoms`, `pwcExtLowerBound`, `dfLowerBound_pwcExtLowerBound`, `pwcExtTruncLowerBound`, `dfLowerBound_pwcExtTruncLowerBound` |
| Section 4.2 (`thm:linear_example`, capacity `N = N_+ = d`), Appendix C.3 (`thm:linear_example_extension_trunc_loss`) | `Papers.arxiv_2502_06765.LinearDefs` | `tvProb`, `linearClass`, `NoiselessLinear`, `noiselessLinearMixtures`, `lambdaLin`, `interpolationCapacity_linearClass_eq`, `posInterpolationCapacity_linearClass_eq`, `prob_pos_le_alpha_add_lambdaLin`, `rand_prob_pos_le_alpha_add_lambdaLin`, `ermTruncLowerBound_linearClass_ge`, `exists_const_ermTruncLowerBound_linearClass_ge` |
| Appendix C.1 Gaussian--Wishart & digamma estimates | `Papers.arxiv_2502_06765.GaussianWishartBound` | `half_integral_abs_div_integral_sub_one_le_sqrt_log_sub`, `integral_invSqrtDetGramΩ_gaussian`, `integral_log_invSqrtDetGramΩ_gaussian`, `half_integral_abs_invSqrtDetGramΩ_ratio_sub_one_le_gaussian` |
| Section 4.2 (`prop:general-bound-lambda`, `cor:Gaussian-error`), Appendix C.1 | `Papers.arxiv_2502_06765.LinearDensityBound` | `lambdaLin_le_half_integral_abs_invSqrtDetGramΩ`, `lambdaLin_le_gaussian_error` |
| Appendix C.2 (`prop:lambda_extension`, `lem:rejection_sampling`) | `Papers.arxiv_2502_06765.RejectionSampling` | `rejectionMeasure`, `rejectionEstimator`, `integral_rejectionEstimator_eq`, `rejection_sampling_bounds`, `lambdaLin_le_of_rnDeriv_le` |
