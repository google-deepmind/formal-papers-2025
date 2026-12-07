# On the bias of the Gini coefficient estimator for zero-truncated Poisson distributions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Roberto Vila and Helton Saulo, *"On the bias of the Gini coefficient
estimator for zero-truncated Poisson distributions"* (`arXiv:2504.04518v1`).

## Source & Attribution

- **Title**: *On the bias of the Gini coefficient estimator for zero-truncated Poisson distributions*
- **Author(s)**: Roberto Vila, Helton Saulo
- **Copyright**: Copyright © 2025 Roberto Vila, Helton Saulo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.04518 (`arXiv:2504.04518v1`); arXiv stat.ME (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, propositions, lemmas, and theorems in Sections 2, 3, and 4 of
`arXiv:2504.04518v1` are formalized on canonical shared carriers (`ProbabilityTheory.ztPoissonMeasure`,
`ProbabilityTheory.ztpMean`, `ProbabilityTheory.ztpMeanInv`, `ProbabilityTheory.lawGiniIndex`,
`ProbabilityTheory.giniIndex`, `ProbabilityTheory.pairGiniMeanDiff`, `ProbabilityTheory.marcumQ`,
`ProbabilityTheory.marcumQ1`, `ProbabilityTheory.sampleGiniMeanDiff`, and
`ProbabilityTheory.sampleMean`) and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Zero-truncated Poisson (ZTP) and size-biased distributions (Section 2.1)**:
  probability measure `ztpMeasure`, probability mass function `ztpPmf`, incomplete-gamma cumulative
  distribution function `ztpCdf` (`TauCeti.lowerIncompleteGamma` and `Real.Gamma`), expected value
  `ztpExpectedValue` bridged to `ProbabilityTheory.ztpMean`, and size-biased ZTP distribution
  `ztpSizeBiasedPmf` / `ztpSizeBiasedMeasure` identified with the `1`-shifted Poisson distribution.
- **Population Gini coefficient (Section 2.2)**:
  mean-difference Gini coefficient (`half_pairGiniMeanDiff_div_eq_lawGiniIndex`, `ztpGini`,
  `ztpGini_eq_giniIndex`, `ztpGini_pos`), size-biased characterization
  `G = 2 P(X < X*) - 1 + P(X = X*)`, and Proposition 2.1 expressing `G` in terms of the modified
  Bessel functions `Real.besselI 0` and `Real.besselI 1`.
- **Laplace transform and Marcum Q-function identities (Section 3.1)**:
  truncated Laplace sum `ztpH` and Proposition 3.2, closed-form Laplace transform `ztpLaplace`
  (Proposition 3.3), size-biased expectation series and improper-integral representations
  (Proposition 3.4), Lemma 3.5 limiting identities as `ε → 1` and `ε → ∞` in terms of canonical
  `ProbabilityTheory.marcumQ 1`, unconditional improper-integral existence and `Filter.limUnder`
  limits for `R_ε(F)` (`ztpR`, `ztpR1`, `ztpRInfty`), Theorem 3.6 (via Brychkov's diagonal identity
  `ProbabilityTheory.marcumQ_one_self` in `PaperLib.Probability.MarcumQ.Diagonal`), kernel
  `ztpGKernel`, and Theorem 3.7 for `E[g(X*, X) 1_{X = X*}]`.
- **Sample Gini estimator, bias, ZTP MLE, and bias-corrected estimator (Sections 3.2 and 4)**:
  sample Gini estimator `sampleGini` defined via `ProbabilityTheory.sampleGiniMeanDiff` and
  `ProbabilityTheory.sampleMean` and proved equal to Eq. (9) (`sampleGini_eq_sum_lt`),
  first-principles proof of Theorem 3.1 (`ztpSampleGiniExpectedValue_eq_decomposition` and
  `Filter.limUnder` random-variable forms for finite samples and infinite sequences), closed-form
  modified-Bessel expressions for `E[Ĝ]` and `Bias(Ĝ, G) = E[Ĝ] - G`, plug-in bias-corrected
  estimator `biasCorrectedSampleGini`, canonical ZTP maximum likelihood estimator `ztpMle` with
  rigorous global log-likelihood optimality (`ztpLogLik`, `hasDerivAt_ztpLogLik`,
  `isMaxOn_ztpLogLik_Ioi_ztpMle`, `eq_ztpMle_of_isMaxOn_ztpLogLik_Ioi`, and boundary monotonicity
  `strictAntiOn_ztpLogLik_Ioi_of_sampleMean_eq_one`), `biasCorrectedSampleGiniMle`, exact oracle
  unbiasedness at the true rate parameter, Algorithm 1 Monte Carlo summary metrics (`mcRelativeBias`,
  `mcMse`), and parameter-grid non-vacuity witnesses (`section4_simulation_grid_nonvacuous`).
  Section 4's empirical simulation plots (`plot_bias.eps` and `plot_mse.eps`) and informal
  discussion in Section 5 contain numerical/illustrative commentary rather than formal theorems.

## Section-to-Module Mapping

| Paper Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2.1; Eqs. (1)–(2) and (6) | `Papers/arxiv_2504_04518/ZtpDistribution.lean` | `ztpMeasure`, `ztpPmf`, `ztpMeasure_real_singleton`, `ztpCdf`, `ztpCdf_eq_ite`, `ztpExpectedValue`, `ztpExpectedValue_eq_ztpMean`, `ztpExpectedValue_eq`, `ztpSizeBiasedPmf`, `ztpSizeBiasedMeasure`, `ztpSizeBiasedPmf_eq_mul_div_expectedValue` |
| Section 2.2, Definition 2.1; Eq. (3) | `Papers/arxiv_2504_04518/PopulationGini.lean` | `lawGiniIndex_eq_giniIndex`, `half_pairGiniMeanDiff_div_eq_lawGiniIndex`, `ztpGini`, `ztpGini_eq_giniIndex`, `ztpGini_pos` |
| Section 2.2, Proposition 2.1; Eqs. (4)–(5) and (7)–(8) | `Papers/arxiv_2504_04518/PopulationGini.lean` | `ztpGini_eq_sizeBiased_prob`, `ztpProb_lt_sizeBiased_eq_besselI_integral`, `ztpProb_eq_sizeBiased_eq_besselI_one`, `ztpGini_eq_besselI`, `half_pairGiniMeanDiff_div_ztp_eq_besselI` |
| Section 3.1, Propositions 3.2–3.4 and Lemma 3.5; Eqs. (11) and (13) | `Papers/arxiv_2504_04518/LaplaceTransform.lean` | `ztpH`, `ztpHReal`, `ztpH_eq_upperIncompleteGamma`, `ztpLaplace`, `ztpLaplace_eq`, `tendsto_ztpH_atTop`, `ztpSizeBiasedExpH`, `ztpSizeBiasedExpH_eq_tsum`, `ztpSizeBiasedExpH_eq_integral`, `ztpSizeBiasedExpH_one`, `tendsto_ztpSizeBiasedExpH_nhds_one`, `tendsto_ztpSizeBiasedExpH_atTop` |
| Diagonal Marcum Q-function (Brychkov 2012, used in Theorem 3.6) | `PaperLib/Probability/MarcumQ/Diagonal.lean` | `ProbabilityTheory.marcumQ_one_eq_marcumQ1`, `ProbabilityTheory.marcumQ1_self`, `ProbabilityTheory.marcumQ_one_self`, `ProbabilityTheory.exp_mul_marcumQ_one_sqrt_eq_integral` |
| Section 3.1, Theorems 3.6–3.7; Eqs. (10) and (12) | `Papers/arxiv_2504_04518/TechnicalResults.lean` | `ztpR`, `ztpR1`, `ztpRInfty`, `integrableOn_ztpR`, `integrableOn_ztpRInfty`, `limUnder_ztpR_nhds_one`, `limUnder_ztpR_atTop`, `ztpR1_eq`, `ztpRInfty_eq`, `ztpGKernel`, `integrableOn_ztpGKernel`, `ztpDiagGExpectedValue`, `ztpDiagGExpectedValue_eq`, `integral_ztpGKernel_indicator_diag_rv` |
| Section 3, Theorem 3.1; Eq. (9) | `Papers/arxiv_2504_04518/SampleGini.lean` | `sampleGini`, `sampleGini_eq_sum_lt`, `sampleGini_eq_sum_offDiag`, `ztpSampleMeasure`, `ztpSampleGiniExpectedValue`, `ztpSampleGiniExpectedValue_eq_decomposition`, `integral_sampleGini_ztp_eq_decomposition_rv`, `integral_sampleGini_ztp_seq_eq_decomposition_rv` |
| Section 3.2; Eqs. (14)–(15) | `Papers/arxiv_2504_04518/EstimatorBias.lean` | `ztpSampleGiniExpectedValue_eq_besselI`, `integral_sampleGini_ztp_eq_besselI`, `ztpSampleGiniBias`, `ztpSampleGiniBias_eq_besselI`, `sampleGiniBiasRV`, `sampleGiniBiasRV_ztp_eq_besselI` |
| Section 4, Algorithm 1; Eq. (16) | `Papers/arxiv_2504_04518/EstimatorBias.lean` | `biasCorrectedSampleGini`, `biasCorrectedSampleGini_eq_besselI`, `ztpMle`, `ztpLogLik`, `hasDerivAt_ztpLogLik`, `isMaxOn_ztpLogLik_Ioi_ztpMle`, `eq_ztpMle_of_isMaxOn_ztpLogLik_Ioi`, `biasCorrectedSampleGiniMle`, `integral_biasCorrectedSampleGini_true_param`, `mcRelativeBias`, `mcMse`, `section4_simulation_grid_nonvacuous` |
