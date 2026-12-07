# Learning What to Learn: Experimental Design when Combining Experimental with Observational Evidence

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

* **Authors**: Aristotelis Epanomeritakis, Davide Viviano
* **Source**: `arXiv:2510.23434v6` (`https://arxiv.org/abs/2510.23434`)
* **Lean Toolchain**: `leanprover/lean4:v4.36.0` (`module` system)
* **Axioms**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`s, zero custom axioms.

## Overview

This directory contains a complete Lean 4 formalization of *Learning What to Learn: Experimental Design when Combining Experimental with Observational Evidence* (`arXiv:2510.23434v6`). The paper studies experimental design $(\mathcal{E}, \Sigma)$—optionally paired with a linear or nonlinear estimator—when combining unbiased randomized experiments with potentially misspecified observational estimates whose bias $b$ lies in $B\mathcal{C}$ (or whose second moments lie in an audience prior class $\Pi_B$) with unknown bias scale $B \ge 0$, under the worst-case proportional regret criterion relative to an oracle knowing $B$.

## Module Structure & Source Correspondence

| Module | Source Coverage (`arXiv:2510.23434v6`) | Key Definitions & Main Theorems |
| --- | --- | --- |
| [`Setup.lean`](Papers/arxiv_2510_23434/Setup.lean) | Section 2 & Section 5.3 | `ExperimentDesign`, `UncertaintySet`, `dualSeminormSq`, `alphaVar`, `betaSens`, `riskCurve`, `regretRatio`, `IsReportedEstimateLaw`, `IsReportedEstimateRV`, `IsFeasibleDesignSet`, `linearizedTarget`, `jacobianMatrix`, `linear_risk_curve_eq`, `multivariate_risk_curve_eq` |
| [`LinearRegret.lean`](Papers/arxiv_2510_23434/LinearRegret.lean) | Section 3, Section 5.2, Section 5.3 | `linearEstimatorWeights`, `linearEstimatorThetaHat`, `IsAdmissibleWeightMatrix`, `weightedLeastSquaresObj_min`, `oracleMinRisk`, `alphaStar`, `betaStar`, `mseProportionalRegret_eq_max`, `restrictedMSEProportionalRegret_eq_max`, `multivalued_mseProportionalRegret_eq_max`, `linfUncertaintySet`, `betaSens_directWeightEstimator` |
| [`GaussianAudience.lean`](Papers/arxiv_2510_23434/GaussianAudience.lean) | Section 4.1 & Appendix | `min_quadForm_eq_inv`, `woodbury_inv_eq`, `tendsto_quadForm_woodbury_atTop`, `covarianceHull`, `sSup_quadForm_covarianceHull_eq_betaSens`, `minimax_riskCurve_eq_iSup_min_quadForm`, `IsAdmissiblePrior`, `audienceBayesRisk`, `worstCaseAudienceRisk`, `gaussianTestPrior_mem_priorClass`, `audienceBayesRisk_gaussianTestPrior_eq`, `worstCaseAudienceRisk_eq_min_riskCurve` |
| [`FrontierGeometry.lean`](Papers/arxiv_2510_23434/FrontierGeometry.lean) | Section 4.2 & Appendix | `oracleAudienceRisk`, `audienceRegret`, `oracleAudienceRisk_pos`, `one_le_audienceRegret`, `designFrontier`, `oracleFrontier`, `exists_isMinOn_scalarized_risk`, `designUpperSet`, `convex_designUpperSet`, `designFrontier_add_nonneg_eq`, `isClosed_designUpperSet`, `sInf_designUpperSet_eq` |
| [`AudienceFrontier.lean`](Papers/arxiv_2510_23434/AudienceFrontier.lean) | Section 4.2 & Appendix | `audienceRegret_le_iff_frontier_domination`, `audienceRegret_eq_frontier_domination`, `scalarizedDesignRisk`, `scalarizedOracleRisk`, `gridProgramMinRisk`, `exists_lipschitz_scalarizedDesignRisk`, `audienceRegret_eq_iSup_scalarized`, `finite_frontier_approximation`, `finite_frontier_approximation_of_min` |
| [`ConfidenceIntervals.lean`](Papers/arxiv_2510_23434/ConfidenceIntervals.lean) | Section 5.1 & Appendix | `lowerConfBound`, `lowerConfBound_eq`, `expectedExcessLengthFn`, `expectedExcessLengthFn_eq_integral_max`, `worstCaseExcessLength_eq`, `ciProportionalRegret_eq_max`, `ciProportionalRegret_argmin_eq_mse` |
| [`ConfidenceAndAdaptive.lean`](Papers/arxiv_2510_23434/ConfidenceAndAdaptive.lean) | Section 5.4, Section 5.5 & Appendix | `estimatorBayesRisk`, `worstCaseEstimatorRisk`, `oracleAdaptiveRisk`, `adaptiveRegret`, `oracleAdaptiveRisk_eq_oracleAudienceRisk`, `adaptiveRegret_sandwiched`, `unconstrained_linear_minimax_regret_eq`, `taylor_second_order_bound`, `tendsto_sqrt_mul_taylor_remainder_zero`, `tendsto_asymptoticCov_drift`, `tendstoInMeasure_asymptoticCov_plugin` |
| [`OptimizationAndExamples.lean`](Papers/arxiv_2510_23434/OptimizationAndExamples.lean) | Section 3.3, Section 6 & Appendix | `twoParamAlpha`, `twoParamBeta`, `twoParamOptWeight`, `twoParam_optimal_weight_trichotomy`, `optimalSampleSize`, `variance_ge_optimalSampleSizeVar`, `linearRegret_epigraph_iff`, `sInf_profiledGridEpigraph_eq`, `kenyaSchoolUtility`, `kenyaGEStimand_hasFDerivAt`, `kenyaGEStimand_gradient_eq`, `intendedDomain_joint_nonvacuity`, `twoParam_trichotomy_benchmarks` |
| [`../arxiv-2510.23434.lean`](Papers/arxiv_2510_23434/) | Umbrella Export | Publicly re-exports all eight formalization modules |

## Source & Attribution

- **Title**: *Learning What to Learn: Experimental Design when Combining Experimental with Observational Evidence*
- **Author(s)**: Aristotelis Epanomeritakis, Davide Viviano
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2510.23434 (`arXiv:2510.23434v6`); arXiv econ.EM (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
