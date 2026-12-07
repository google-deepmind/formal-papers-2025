# Local--Global Correlations of Dynamics on Disordered Energy Landscapes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jacob Calvert and Dana Randall, *Local--global correlations of dynamics on disordered energy landscapes* (`arXiv:2508.04501v1`, `math.PR`, 2025).

## Source & Attribution

- **Title**: *Local--global correlations of dynamics on disordered energy landscapes*
- **Author(s)**: Jacob Calvert, Dana Randall
- **Copyright**: Copyright © 2025 Jacob Calvert, Dana Randall (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.04501 (`arXiv:2508.04501v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, and main theorems of `arXiv:2508.04501v1` are formalized and proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Remark 4.1 is a qualitative discussion of degree dependence, and Figures 1–3 present illustrative numerical simulations rather than mathematical claims.

## Module Map

- [`Papers/arxiv_2508_04501.lean`](Papers/arxiv_2508_04501/): root module re-exporting the full formalization.
- [`Definitions.lean`](Papers/arxiv_2508_04501/Definitions.lean): generalized and reversible Arrhenius Markov rate matrices (`arrheniusGenRateMatrix`, `arrheniusRateMatrix`), Boltzmann stationary distribution (`boltzmannDist`), local--global correlation (`localGlobalCorr`, `WellDefinedCorr`), disordered and separable energy landscapes (`IsDisorderedEnergyLandscape`, `IsSeparableDisorderedLandscape`), and random energy model dynamics (`remRateMatrix`).
- [`CorrelationRatio.lean`](Papers/arxiv_2508_04501/CorrelationRatio.lean): algebraic correlation formula Eq. (9) (`localGlobalCorr_arrheniusRateMatrix_eq_formula`), Proposition 3.1 (`expected_localGlobalCorr_ge_one_sub_two_mul_expected_variance_ratio`), and the Cauchy--Schwarz decoupling inequality (`integral_mul_le_integral_mul_add_sqrt_two_mul_variance`).
- [`InverseGammaVar.lean`](Papers/arxiv_2508_04501/InverseGammaVar.lean): Lemma 4.1 (`hasLaw_inv_sampleVariance`, `integral_inv_sampleVariance`, `variance_inv_sampleVariance`) identifying the inverse-gamma distribution and first two moments of `(Var W_I)⁻¹` for `n ≥ 6`.
- [`GaussianConcentration.lean`](Papers/arxiv_2508_04501/GaussianConcentration.lean): Lemma 4.2 (`lipschitzWith_one_logSumExp`), Lemma 4.3 (`measureReal_abs_sub_integral_ge_le_of_lipschitzWith_gaussian`), Lemma 4.4 (`centralMoment_le_of_lipschitzWith_gaussian`), Lemma 4.5 (`expected_sampleVariance_le_variance`, `expected_sampleVariance_sq_le_forty_mul_centralMoment_four`), and Lemma 4.6 (`expected_sampleVariance_barrierLogSum_le`, `expected_sampleVariance_barrierLogSum_sq_le`).
- [`MainTheorems.lean`](Papers/arxiv_2508_04501/MainTheorems.lean): Proposition 4.7 (`expected_variance_ratio_le`, `expected_variance_ratio_le_asymptotic`), Theorem 1 (`expected_localGlobalCorr_ge`, `expected_localGlobalCorr_ge_asymptotic`), and Theorem 2 (`expected_localGlobalCorr_remRateMatrix_ge`, `expected_localGlobalCorr_remRateMatrix_ge_asymptotic`).

## Formalization Notes

- **Integrability hypothesis in Proposition 3.1**: `expected_localGlobalCorr_ge_one_sub_two_mul_expected_variance_ratio` explicitly includes `Integrable (fun ω ↦ sampleVariance (barrierLogSum G (B ω)) / sampleVariance (W ω)) P`, making explicit the finiteness assumption needed for Lean's Bochner integral (established under the hypotheses of Proposition 4.7 and Theorem 1 by `integrable_variance_ratio`).
- **Moment hypotheses in Lemma 4.5**: `expected_sampleVariance_le_variance` assumes square-integrability (`MemLp · 2 P`), matching the paper's hypothesis, while `expected_sampleVariance_sq_le_forty_mul_centralMoment_four` explicitly assumes `MemLp · 4 P` so that the fourth central moment `μ₄(X_{i₀})` and `E[(Var X_I)²]` are well-defined finite Bochner integrals.
- **Explicit finite-size factor**: Proposition 4.7, Theorem 1, and Theorem 2 are formalized both with the explicit finite-`n` correction factor `finiteSizeFactor n = n / (n - 3) + √430 · n / ((n - 3) √(n - 5))` and in the universal `1 + C · n^{-1/2}` asymptotic form.
