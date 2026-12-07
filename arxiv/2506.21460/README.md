# Wild Refitting for Black Box Prediction (`arXiv:2506.21460v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of all mathematical definitions, lemmas, and
theorems in:

- **Author**: Martin J. Wainwright
- **Title**: *"Wild refitting for black box prediction"*
- **Preprint**: [`arXiv:2506.21460v2`](https://arxiv.org/abs/2506.21460) (July 8, 2025)

All mathematical results from Sections 1–7 of `arXiv:2506.21460v2` are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2506_21460`,
with zero imported megatheorems or conditional open-conjecture hypotheses. Empirical simulation
curves and image/motion-capture benchmark plots in Sections 2.4 and 4 are numerical illustrations;
their underlying mathematical models, penalty functionals, nuclear-norm constrained estimators,
master-bound scale curves, and oracle/wild parameter-selection rules are formalized across
`Defs.lean`, `MasterBound.lean`, `NRSFM.lean`, `ParameterSelection.lean`, and `Applications.lean`.

## Source & Attribution

- **Title**: *Wild refitting for black box prediction*
- **Author(s)**: Martin J. Wainwright
- **Copyright**: Copyright © 2025 Martin J. Wainwright (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.21460 (`arXiv:2506.21460v2`); arXiv stat.ML (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2506_21460/`, the root module `Papers/arxiv_2506_21460.lean`, and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

Given fixed-design regression observations $y_i = f^*(x_i) + w_i$ for $i \in \{1, \dots, n\}$ and a
prediction procedure $\widehat{f} = \mathcal{M}(y)$ returning a function in a class $\mathcal{F}$,
the fixed-design population excess risk under squared error decomposes as

$$
\widebar{\mathcal{E}}(\widehat{f}) = \|\widehat{f} - f^*\|_n^2
= \widehat{\mathcal{E}}_n(\widehat{f}) + 2\,\mathrm{Opt}^\star(\widehat{f}),
\qquad
\mathrm{Opt}^\star(\widehat{f}) := \frac{1}{n} \sum_{i=1}^n w_i \big(\widehat{f}(x_i) - f^*(x_i)\big).
$$

The wild refitting procedure forms residuals $\widetilde{w}_i := y_i - \widetilde{f}(x_i)$ from a
recentering/pilot predictor $\widetilde{f}$, generates Rademacher-symmetrized synthetic responses
$y_i^{\mathrm{wild}} := \widehat{f}(x_i) + \rho \varepsilon_i \widetilde{w}_i$ with independent
Rademacher signs $\varepsilon_i \in \{-1, +1\}$ and scale $\rho > 0$, and refits
$\widehat{f}^{\mathrm{wild}} := \mathcal{M}(y^{\mathrm{wild}})$.

The formalization establishes:
1. **Equivalence of wild optimism and localized wild noise complexity (Lemma 1)**: for constrained
   least-squares refitting over $\mathcal{F}$ at any noise scale $\rho > 0$,
   $\mathrm{Opt}^{\mathrm{wild}}(\widehat{f}^{\mathrm{wild}}) = W_n(\|\widehat{f}^{\mathrm{wild}} - \widehat{f}\|_n)$.
2. **High-probability upper bound on true optimism via wild optimism (Theorem 1, Lemmas 2–4)**:
   both conditionally on noise amplitudes under `jointRademacherMeasure n` and unconditionally over
   any probability space carrying independent symmetric observation noise `IsIndepSymmetricNoise`,
   for any radius $r \ge \|\widehat{f} - f^\dagger\|_n$ and noise scale $\rho > 0$ such that
   $\|\widehat{f}^{\mathrm{wild}} - \widehat{f}\|_n = 2r$, with probability at least $1 - 4 e^{-t^2}$,

   $$
   \mathrm{Opt}^\star(\widehat{f}) \le \mathrm{Opt}^{\mathrm{wild}}(\widehat{f}^{\mathrm{wild}})
   + H_n(t) + A_n(\widetilde{f}).
   $$

3. **Data-dependent estimation error bounds via wild complexity (Theorem 2, Lemmas 5–7)**: under
   firm non-expansiveness around $f^*$ and independent symmetric observation noise (both on
   `jointRademacherMeasure n` and on arbitrary probability spaces under `IsIndepSymmetricNoise`),
   for any $t \ge 3$, with probability at least $1 - 2 e^{-t^2}$, the statistical estimation error
   $\widehat{r}_n := \|\widehat{f} - f^\dagger\|_n$ satisfies

   $$
   \widehat{r}_n^2 \le \max\!\Big\{W_n\big((2 + \tfrac{1}{t})\widehat{r}_n\big),\;
   \tfrac{t^4}{n}\Big\} + \frac{6\|w\|_\infty}{t}\widehat{r}_n^2 + A_n(\widetilde{f}),
   $$

   and when $\mathcal{F}$ is convex, for any noise scale $\rho > 0$,

   $$
   \widehat{r}_n^2 \le \max\!\Big\{r_{\mathrm{wild}}^2,\;
   \frac{\widehat{r}_n}{r_{\mathrm{wild}}}\,W_n\big((2 + \tfrac{1}{t})r_{\mathrm{wild}}\big),\;
   \tfrac{t^4}{n}\Big\} + \frac{6\|w\|_\infty}{t}\widehat{r}_n^2 + A_n(\widetilde{f}),
   $$

   leading to the computable master upper bound
   $B(\rho) := \max\big\{r_{\mathrm{wild}}(\rho),\, 2\,\mathrm{Opt}^{\mathrm{wild}}(\widehat{f}^{\mathrm{wild}}(\rho)) / r_{\mathrm{wild}}(\rho)\big\}$
   whose first branch is non-decreasing and second branch is non-increasing in $\rho > 0$.

## Section-to-Module Mapping

| Source Paper Section / Result | Lean 4 Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1, Sections 2.1–2.2, Section 2.4, Section 3.1.1: Population & empirical excess risk, optimism, penalized/constrained least squares, noiseless projection $f^\dagger$, firm non-expansiveness, equispaced grid & $q$-variation penalties | `Papers/arxiv_2506_21460/Defs.lean` | `generalSqRisk`, `generalExcessRisk`, `generalExcessRisk_eq_integral_sq_of_condExp`, `generalExcessRisk_nonneg_of_condExp`, `empInner`, `empNorm`, `empBall`, `popExcessRisk`, `empExcessRisk`, `trueOptimism`, `popExcessRisk_eq_empExcessRisk_add_two_mul_trueOptimism`, `IsPenalizedLeastSquaresEst`, `IsNoiselessPenalizedProj`, `IsConstrainedLeastSquaresEst`, `exists_isConstrainedLeastSquaresEst_of_isCompact`, `IsFirmlyNonExpansiveAround`, `isFirmlyNonExpansiveAround_of_convex_constrainedLeastSquares`, `equispacedGrid`, `qVariationPenalty`, `tikhonovPenalty`, `tvPenalty` |
| Regularity, continuity, and Borel measurability of constrained least-squares estimators and localized noise complexities | `Papers/arxiv_2506_21460/Measurability.lean` | `continuous_empNorm_constrainedLeastSquares`, `continuous_eval_constrainedLeastSquares`, `continuous_projNoiseComplexity_comp`, `continuous_projRademacherComplexity`, `continuous_projRademacherComplexity_comp`, `continuous_idealWildComplexity_comp`, `measurable_projNoiseComplexity_comp`, `measurable_projRademacherComplexity_comp`, `measurable_idealWildComplexity_comp` |
| Section 2.3 (wild refitting), Section 3.1.2 Lemma 1 (wild optimism to wild complexity), Section 5.1 Lemma 4 (idealized wild complexity bound), Section 5.2.2 Lemma 7 (concavity of wild complexity), Section 7 (proof of Lemma 1) | `Papers/arxiv_2506_21460/WildComplexity.lean` | `wildResidual`, `wildNoise`, `wildResponse`, `wildOptimism`, `wildComplexity`, `wildOptimism_eq_wildComplexity`, `wildComplexity_eq_zero_of_empNorm_wildRefit_eq_zero`, `empNorm_wildRefit_mono`, `concaveOn_wildComplexity`, `wildComplexity_div_antitone`, `idealWildComplexity_le_wildComplexity_add_pilotError`, `idealWildComplexity_two_mul_le_wildOptimism_add_pilotError_of_eq` |
| Section 3.1.1 (independent symmetric noise condition), Rademacher sign space & Hoeffding linear bounds | `Papers/arxiv_2506_21460/RademacherMeasure.lean` | `rademacherMeasure`, `jointRademacherMeasure`, `rademacherMul`, `measurePreserving_rademacherMul_left`, `IsIndepSymmetricNoise`, `measureReal_le_of_isIndepSymmetricNoise`, `measureReal_prod_rademacher_le_of_isIndepSymmetricNoise`, `rademacherLinear`, `measureReal_rademacherLinear_le_two_ge` |
| Two-sided Rademacher supremum concentration (supporting proofs of Lemmas 2 and 3) | `Papers/arxiv_2506_21460/RademacherConcentration.lean` | `rademacherSup`, `mgf_rademacherSup_sub_mean_le`, `mgf_mean_sub_rademacherSup_le`, `measureReal_rademacherSup_le_mean_add_ge`, `measureReal_mean_le_rademacherSup_add_ge` |
| Section 3.2 Theorem 1 (wild optimism bound), Section 5.1 Lemmas 2–3 (optimism and wild complexity concentration) | `Papers/arxiv_2506_21460/WildOptimismBound.lean` | `measureReal_trueOptimism_le_projOptimism_add`, `measureReal_trueOptimism_le_projOptimism_add_of_isIndepSymmetricNoise`, `measureReal_max_projOptimism_projRademacherComplexity_le`, `measureReal_max_projOptimism_projRademacherComplexity_le_of_isIndepSymmetricNoise`, `expected_projRademacherComplexity_le_expected_idealWildComplexity_estError`, `measureReal_expected_idealWildComplexity_le`, `measureReal_trueOptimism_le_wildOptimism_add_of_eq`, `measureReal_trueOptimism_le_wildOptimism_add_on_event`, `measureReal_popExcessRisk_le_empExcessRisk_add_two_mul_wildOptimism` |
| Section 3.3 Theorem 2 (estimation error bounds via wild complexity), Section 5.2 Lemmas 5–6 (basic error inequality and uniform peeling concentration) | `Papers/arxiv_2506_21460/EstimationErrorBound.lean` | `estError_sq_le_projNoiseComplexity`, `measureReal_peeling_step_thm2_le`, `measureReal_rademacher_conc_step_thm2_le`, `measureReal_centerShift_linear_step_thm2_le`, `measureReal_forall_projNoiseComplexity_le_ge`, `measureReal_forall_projNoiseComplexity_le_ge_of_isIndepSymmetricNoise`, `measureReal_estError_sq_le_max_wildComplexity`, `measureReal_estError_sq_le_max_wildRefit` |
| Sections 3.1.1, 3.2, 3.3: General-noise lifts of Theorem 1 and Theorem 2 under independent symmetric noise | `Papers/arxiv_2506_21460/GeneralNoiseGuarantees.lean` | `measureReal_expected_idealWildComplexity_le_of_isIndepSymmetricNoise`, `measureReal_trueOptimism_le_wildOptimism_on_event_of_isIndepSymmetricNoise`, `measureReal_trueOptimism_le_wildOptimism_on_event_clse_of_isIndepSymmetricNoise`, `measureReal_popExcessRisk_le_wildOptimism_on_event_of_isIndepSymmetricNoise`, `measureReal_estError_sq_le_max_wildComplexity_of_isIndepSymmetricNoise`, `measureReal_estError_sq_le_max_wildComplexity_clse_of_isIndepSymmetricNoise`, `measureReal_estError_sq_le_max_wildRefit_of_isIndepSymmetricNoise`, `measureReal_estError_sq_le_max_wildRefit_clse_of_isIndepSymmetricNoise` |
| Section 3.4: Master upper bound $B(\rho) = \max\{B_1(\rho), B_2(\rho)\}$, scale monotonicity, linear & quadratic master guarantees | `Papers/arxiv_2506_21460/MasterBound.lean` | `masterBoundB1`, `masterBoundB2`, `masterBoundB`, `masterBoundB1_mono`, `masterBoundB2_antitone`, `max_wildRefit_wildComplexity_two_mul_le_masterBound`, `estError_sq_le_masterBound_of_sq_le_max_wildRefit`, `estError_le_masterBound_of_sq_le_max_wildRefit`, `measureReal_estError_sq_le_masterBound`, `measureReal_estError_le_masterBound`, `measureReal_estError_sq_le_masterBound_clse_of_isIndepSymmetricNoise`, `measureReal_estError_le_masterBound_clse_of_isIndepSymmetricNoise` |
| Section 4.1: Non-rigid structure-from-motion (NRSFM) nuclear-norm estimator, Gaussian symmetry & end-to-end guarantees | `Papers/arxiv_2506_21460/NRSFM.lean` | `nuclearNormBall`, `convex_nuclearNormBall`, `isCompact_nuclearNormBall`, `nrsfmObserve`, `IsNrsfmNuclearNormEst`, `exists_isNrsfmNuclearNormEst`, `exists_nrsfmNuclearNormEstMap`, `nrsfmGrid`, `nrsfmPredClass`, `nrsfmPredMap`, `isConstrainedLeastSquaresEst_nrsfmPredMap`, `isFirmlyNonExpansiveAround_nrsfm`, `isIndepSymmetricNoise_pi_gaussianReal`, `measureReal_nrsfm_trueOptimism_le_wildOptimism`, `measureReal_nrsfm_estError_sq_le_max_wildComplexity`, `measureReal_nrsfm_estError_sq_le_max_wildRefit`, `measureReal_nrsfm_gaussian_estError_sq_le_masterBound`, `measureReal_nrsfm_gaussian_estError_le_masterBound` |
| Section 4.2: Plug-and-play image restoration, oracle tuning choice $\gamma^*$ & wild-risk parameter selection (`IsWildSelectedParam`) | `Papers/arxiv_2506_21460/ParameterSelection.lean` | `IsOracleTuningParam`, `exists_isOracleTuningParam_finset`, `wildRiskEstimate`, `IsWildSelectedParam`, `exists_isWildSelectedParam_finset`, `popExcessRisk_wildSelected_le_oracle_add`, `measureReal_popExcessRisk_wildSelected_finset_le`, `measureReal_popExcessRisk_wildSelected_le_oracle_finset`, `measureReal_popExcessRisk_wildSelected_finset_le_of_isIndepSymmetricNoise`, `measureReal_popExcessRisk_wildSelected_le_oracle_finset_clse_of_isIndepSymmetricNoise` |
| Section 4.2: Master-bound parameter selection ($\widehat{\gamma}_{\mathrm{wild}}$) & Section 4.1: NRSFM nuclear-norm radius selection | `Papers/arxiv_2506_21460/Applications.lean` | `IsMasterBoundSelectedParam`, `exists_isMasterBoundSelectedParam_finset`, `estError_masterBoundSelected_le`, `measureReal_estError_masterBoundSelected_finset_le`, `measureReal_estError_masterBoundSelected_finset_le_of_isIndepSymmetricNoise`, `measureReal_estError_masterBoundSelected_finset_le_clse_of_isIndepSymmetricNoise`, `measureReal_nrsfm_radiusSelected_le_oracle_finset` |
| Cross-Module Joint Intended-Domain Non-Vacuity Witnesses | `Papers/arxiv_2506_21460/NonVacuity.lean` | `nonvacuous_wild_refitting_guarantees`, `nonvacuous_convex_constrained_least_squares_wild_refit`, `nonvacuous_nonconvex_firmlyNonExpansive_wild_refit`, `nonvacuous_nrsfm_nuclearNorm_est`, `nonvacuous_qVariationPenalty_zero_and_pos` |
