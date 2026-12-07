# Test Set Sizing for the Ridge Regression (*Test Set Sizing for Regularized Models*)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Test Set Sizing for the Ridge Regression* (compiled manuscript title: *Test Set Sizing for Regularized Models*)
- **Author(s)**: Alexander Dubbs
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2504.19231 (`arXiv:2504.19231v2`); arXiv stat.ML (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes `arXiv:2504.19231v2` in Lean 4 inside `namespace Papers.arxiv_2504_19231` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In the source model, an $m \times n$ Gaussian design matrix $X$ has independent centered rows with positive-definite covariance matrix $\Sigma$, the regression parameter is $b \sim \mathcal{N}(0, c^2 I_n)$, the observation noise is $\epsilon \sim \mathcal{N}(0, I_m)$, and the response is $y = X b + \sigma \epsilon$ with $\sigma > 0$. Splitting the $m$ observations into $p$ training rows $X_{1:p,:}$ and $q = m - p$ test rows $X_{p+1:m,:}$, the ridge estimator with tuning parameter $\alpha > 0$ is
$$
  \hat{b} = \left(X_{1:p,:}^t X_{1:p,:} + \alpha I_n\right)^{-1} X_{1:p,:}^t y_{1:p},
$$
and the Integrity Metric (Equations (1) and (13)) is
$$
  \mathrm{IM} = \mathbb{E}\left[\left(\frac{1}{m - p} \|X_{p+1:m,:} \hat{b} - y_{p+1:m}\|^2 - \sigma^2\right)^2\right].
$$
The formalization establishes all preliminary matrix and inverse-Wishart moment lemmas in Section 2, the conditional expectation and eight Wishart trace identities in Section 3, the leading rational approximation $f(m, p)$ of the Integrity Metric and its stationary polynomial $-(m - p)^2 p^5 \frac{\partial f}{\partial p}$, the literal single-space joint model `(X, b, ε)` and Tonelli/Fubini agreement with the iterated expectation, the $O(p^{-7/2} + q^{-1} p^{-2})$ two-variable third-order asymptotic expansion, strict convexity and unique interior critical point asymptotics of $f(m, p)$, finite-sample global minimizer existence and $O(m^{1/6})$ accuracy for every integer global minimizer sequence $p^*(m) \in \{1, \dots, m - 1\}$, the two-term asymptotic limits
$$
  p^*(m) = n^{1/3}(2 + n)^{1/3} m^{2/3} - \frac{2 n^{2/3}(1 + n)}{3(2 + n)^{1/3}} m^{1/3} + \mathrm{L.O.T.}
$$
and training-to-testing ratio limit $\lim_{m \to \infty} p^*(m) / (m - p^*(m)) = 0$ of Theorem 6, and joint non-vacuity for arbitrary positive-definite $\Sigma$ as well as an explicit non-diagonal covariance matrix on the eight computational parameter regimes of Section 4 (Figures 1 and 2).

## Formalization Notes

None.

Note on Section 4 (`sn-article.tex`, lines 312–377): The computational simulation plots in Figures 1 and 2 (`0.eps`–`7.eps`) compare Monte Carlo estimates ($10^5$ samples per $p \in [n, m]$ with a randomly generated positive-definite $\Sigma$) against the two-term formula of Theorem 6 across the eight parameter regimes ($n \in \{5, 10\}$, $c = 0.1$, $\sigma \in \{0.1, 0.2\}$, $\alpha \in \{2, 4\}$). While the raw simulation code and synthetic covariance matrices are not bundled in the arXiv source archive, the mathematical theorem governing both unrestricted minimizers (`1 ≤ p < m`) and restricted minimizers (`n ≤ p < m`, `isBigO_Ico_n_minimizer_sub_optimalTrainingSize`), together with explicit joint non-vacuity witnesses for arbitrary positive-definite $\Sigma$ and explicit non-diagonal covariance matrices (`section4_panel_joint_nonvacuity`, `section4_nondiagonal_panel_joint_nonvacuity`), is proved under standard Lean axioms.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Main Declarations |
| :--- | :--- | :--- |
| Section 2: Gaussian design model, Proposition 1 Eq. (2), Lemmas 2–4 | `Papers/arxiv-2504.19231/InverseWishartMoments.lean` | `HasGaussianRows`, `gaussianMatrixMeasure`, `prop1_eq2_expect_trace_cov_mul_inv_gram`, `lemma2_trace_mul_le`, `lemma3_trace_inv_one_add_smul_gram_le`, `lemma3_trace_inv_gram_add_smul_one_le`, `lemma4_pow_mul_expect_trace_inv_gram_pow_mul_trace_le`, `lemma4_isBigO_pow_mul_expect_trace_inv_gram_pow_mul_trace` |
| Section 2: Proposition 1 Eqs. (3)–(4) (second-order inverse-Wishart trace moments) | `Papers/arxiv-2504.19231/InverseWishartSecondMoments.lean` | `integral_sq_trace_inverseWishartMeasure_one`, `integral_trace_sq_inverseWishartMeasure_one`, `expect_sq_trace_cov_mul_inv_gram`, `expect_trace_sq_cov_mul_inv_gram`, `prop1_eq3_isBigO_expect_sq_trace_cov_mul_inv_gram`, `prop1_eq4_isBigO_expect_trace_sq_cov_mul_inv_gram` |
| Section 2: Lemma 5 Eqs. (5)–(12) (ridge resolvent trace asymptotics) | `Papers/arxiv-2504.19231/RidgeTraceAsymptotics.lean` | `trace_cov_mul_ridgeResolventSq_bounds`, `trace_sq_cov_mul_ridgeResolventSq_bounds`, `sq_trace_cov_mul_ridgeResolventSq_bounds`, `trace_cov_mul_inv_sub_ridge_bounds`, `trace_sq_cov_mul_inv_sub_ridge_bounds`, `sq_trace_cov_mul_inv_sub_ridge_bounds`, `trace_cov_mul_ridge_mul_cov_mul_gram_ridge_bounds`, `trace_cov_mul_ridge_mul_trace_cov_mul_gram_ridge_bounds`, `lemma5_eq5_isBigO` through `lemma5_eq12_isBigO` |
| Section 3: Integrity Metric model, Eq. (14), and 8 Wishart trace identities | `Papers/arxiv-2504.19231/IntegrityMetric.lean` | `ridgeG`, `ridgeH`, `ridgeEstimator`, `ridgeA`, `ridgeB`, `testResidual`, `integrityMetricLoss`, `integrityMetricConditionalAB`, `expect_integrityMetricLoss_eq_integrityMetricConditionalAB`, `expect_trace_ridgeA_transpose_mul_ridgeA` through `expect_trace_ridgeA_mul_trace_ridgeB`, `integrityMetricConditionalTrain`, `expect_integrityMetricConditionalAB_eq_integrityMetricConditionalTrain`, `integrityMetric`, `integrityMetric_eq_expect_integrityMetricConditionalTrain` |
| Section 3 & Section 4: Leading rational approximation and derivative polynomial | `Papers/arxiv-2504.19231/OptimalSplit.lean` | `integrityMetricLeading`, `integrityMetricLeadingPQ`, `isBigO_integrityMetric_sub_integrityMetricLeadingPQ`, `stationaryPolyLeading`, `stationaryPolyLOT`, `hasDerivAt_integrityMetricLeading`, `neg_sq_mul_pow_five_mul_deriv_integrityMetricLeading`, `optimalSplitCoeff1`, `optimalSplitCoeff2`, `optimalTrainingSize`, `theorem6_leading_rational_train_test_split`, `section4_leading_rational_nonvacuity` |
| Section 1 & Section 3: Single-space joint model `(X, b, ε)`, Fubini agreement, and lower bounds | `Papers/arxiv-2504.19231/JointModel.lean` | `trainRows`, `testRows`, `trainVec`, `testVec`, `fullResponse`, `fullIntegrityMetricLoss`, `jointModelMeasure`, `jointIntegrityMetric`, `jointIntegrityMetric_eq_integrityMetric`, `expect_fullIntegrityMetricLoss_eq_integrityMetric`, `two_mul_pow_four_div_le_integrityMetric`, `exists_pos_lower_bound_integrityMetric_le` |
| Section 2 & Section 3: Third-order inverse-Wishart & ridge expansions | `Papers/arxiv-2504.19231/ThirdOrderAsymptotics.lean` | `isBigO_expect_trace_cov_invSq_cov_inv`, `isBigO_expect_trace_cov_invSq_mul_trace_cov_inv`, `integrityMetricThirdOrderCoeff`, `exists_uniform_thirdOrder_bound_integrityMetric` |
| Section 3: Strict convexity, critical point uniqueness, and `O(1)` expansion | `Papers/arxiv-2504.19231/CriticalPointAsymptotics.lean` | `integrityMetricLeading_partialFrac`, `integrityMetricLeading_taylor_eq`, `strictConvexOn_integrityMetricLeading`, `existsUnique_criticalPoint_integrityMetricLeading`, `criticalPointLeading`, `integrityMetricLeading_strictMinOn`, `isBigO_criticalPointLeading_sub_optimalTrainingSize` |
| Section 1 & Section 3: Global minimizer existence, `O(m^{1/6})` accuracy, and two-term limits | `Papers/arxiv-2504.19231/MinimizerAsymptotics.lean` | `IsGlobalMinimizerSeq`, `exists_global_minimizer_jointIntegrityMetric`, `exists_global_minimizer_fullIntegrityMetricLoss`, `isBigO_global_minimizer_sub_optimalTrainingSize`, `isBigO_Ico_n_minimizer_sub_optimalTrainingSize`, `tendsto_global_minimizer_div_rpow_two_thirds`, `tendsto_global_minimizer_sub_coeff1_div_rpow_one_third`, `tendsto_global_minimizer_train_test_ratio_zero` |
| Section 1, Section 3 & Section 4: Main Theorem 6 and Section 4 joint non-vacuity | `Papers/arxiv-2504.19231/SplitOptimalityMain.lean` | `theorem6_optimal_ridge_train_test_split`, `section4_panel_joint_nonvacuity`, `section4_nondiagonal_panel_joint_nonvacuity` |
