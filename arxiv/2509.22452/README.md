# Formalization of `arXiv:2509.22452v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of:

> Andrea Rotnitzky, Ezequiel Smucler, and James M. Robins,
> *A note on the relation between one-step, outcome regression and IPW-type estimators of parameters with the mixed bias property*,
> `arXiv:2509.22452v2` (2025).

## Source & Attribution

- **Title**: A note on the relation between one-step, outcome regression and IPW-type estimators of parameters with the mixed bias property
- **Authors**: Andrea Rotnitzky, Ezequiel Smucler, James M. Robins
- **Retained Copyright**: Copyright © 2025 the author(s)
- **Source**: <https://arxiv.org/abs/2509.22452> (`arXiv:2509.22452v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see Section 5 of CC BY 4.0 at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2509_22452.lean` and `Papers/arxiv_2509_22452/**/*.lean`), together with `README.md`, is an AI-generated adaptation translating the mathematical definitions, propositions, and proofs of the preprint into machine-checked Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, algebraic identities, estimator specializations, and asymptotic double-robustness statements in Sections 2–4 of `arXiv:2509.22452v2` (`augmented_note_v6.tex`) under standard Lean axioms:

- **Section 2 (`Papers/arxiv_2509_22452/MixedBias/Defs.lean`, `MixedBias/Asymptotics.lean`, `MixedBias.lean`, & `MixedBias/NonVacuity.lean`)**:
  - Nonparametric statistical models (`IsNonparametricModel`) whose tangent space equals `MeasureTheory.zeroMeanL2 P` and uniqueness of the scalar pathwise influence function (`influenceFunction`).
  - The mixed bias property (`HasMixedBiasProperty`, `IsMixedBiasParameter`), bridge to `MeasureTheory.vonMisesRemainder`, linear-map influence function decompositions (`HasMixedBiasInfluenceRep`, `IsMixedBiasDecomposition`), sufficiency and Riesz-moment necessity (`riesz_moment_eq_of_hasMixedBiasProperty`, `isMixedBiasDecomposition_of_hasMixedBiasProperty`), the three expectation representations of $\chi(P)$, conditional-expectation formulas for $a_P(Z)$ and $b_P(Z)$ via Riesz representers (`IsRieszRepresenter`), and the Bruns-Smith et al. (2025) parameter subclass on general measurable spaces (`brunsSmith_nuisance_a_ae_eq_condExp_of_measurable`).
  - Finite-sample one-step (`mixedBiasEstimator`), outcome regression-type (`outcomeRegressionEstimator`), and IPW-type (`ipwTypeEstimator`) estimators, reduction of `MeasureTheory.oneStepEstimator`, population product-bias double robustness, and convergence in probability (`MeasureTheory.TendstoInMeasure`) for both finite-basis linear nuisance estimators (`tendstoInMeasure_mixedBiasEstimator`) and general non-linear nuisance estimators (`tendstoInMeasure_mixedBiasEstimator_general`).
  - Joint intended-domain non-vacuity witness on a strictly positive nonparametric model over `Bool × Bool` (`MixedBias/NonVacuity.lean`).
- **Section 3 (`Papers/arxiv_2509_22452/RobinsIdentities.lean` & `RobinsIdentities/OlsBridge.lean`)**:
  - Finite-sample estimating-equation collapse characterizations (`SatisfiesOutcomeRegCollapseEq` for `\eqref{l1}` and `SatisfiesIpwCollapseEq` for `\eqref{l2}`) and simultaneous three-way collapse.
  - Linear feature parameterizations (`linearFeatureMap`, `SatisfiesLinearOutcomeEq` for `\eqref{main-alpha-eq}`, and `SatisfiesDualLinearIpwEq`), bilinear expansion when both nuisances are linear, closed-form OLS-type estimators (`olsBetaHat`, `olsAHat`, `olsAlphaHat`, `olsBHat`), simultaneous OLS three-way equality, and reduction to `ProbabilityTheory.multipleOlsEstimate`.
- **Sections 2–3 Counterfactual Outcome Mean (`Papers/arxiv_2509_22452/CounterfactualMean.lean`, `CounterfactualMean/GeneralOverlapModel.lean`, `CounterfactualMean/GeneralMixedBias.lean`, `CounterfactualMean/GeneralDecomposition.lean`, `CounterfactualMean/StrictOverlapAtoms.lean`, `CounterfactualMean/StrictOverlapModel.lean`, & `CounterfactualMean/ErrataExamples.lean`)**:
  - Potential-outcome identification (`integral_potentialOutcome_true_eq_counterfactualMeanParam`) under consistency (`ProbabilityTheory.realizedOutcome`), unconfoundedness (`ProbabilityTheory.IsUnconfounded`), and strict positivity, agreement of `cfCondOutcomeReg P (l, true)` with `cfOutcomeReg P l` on general measurable covariate spaces (`cfCondOutcomeReg_true_ae_eq_cfOutcomeReg`), and agreement with `MeasureTheory.aipwScore` (`CounterfactualMean.lean`).
  - General-covariate nonparametric tangent space (`isNonparametricModel_cfOverlapModel`, `isNonparametricModel_cfDominatedOverlapModel` in `CounterfactualMean/GeneralOverlapModel.lean`), DQM pathwise derivative via Hellinger $L^2$ stability (`tendsto_counterfactualMeanParam_of_hasDQMScoreAt` in `CounterfactualMean/GeneralMixedBias.lean`), linear-map mixed-bias decomposition (`isMixedBiasDecomposition_cfOverlapModel`, `isMixedBiasDecomposition_cfDominatedOverlapModel`), mixed bias property (`hasMixedBiasProperty_cfDominatedOverlapModel`), and a continuous-covariate non-vacuity witness on `ℝ × Bool × ℝ` (`CounterfactualMean/GeneralDecomposition.lean`).
  - Discrete strict-overlap verification (`StrictOverlapAtoms.lean`, `StrictOverlapModel.lean`) and compiling counterexamples (`ErrataExamples.lean`).
- **Section 4 (`Papers/arxiv_2509_22452/BrunsSmithAugmentation.lean`, `BrunsSmithAugmentation/Regularization.lean`, & `BrunsSmithAugmentation/NonVacuity.lean`)**:
  - Generalization of Bruns-Smith et al. (2025) Proposition 3.1 (`\eqref{eq:basic}` and `\eqref{eq:linear_transform}`) for arbitrary (possibly non-linear) $\widehat{b}$.
  - Proposition 1 (`\label{prop:main}`, `\eqref{eq:main_aug}`: `mixedBiasEstimator_eq_outcomeRegressionEstimator_augmented`) and its exact unconditional algebraic identity (`mixedBiasEstimator_sub_outcomeRegressionEstimator_augmented`).
  - Specializations to Bruns-Smith et al. (2025) Proposition 3.2, Ridge regression (`ridgeBetaHat`, `ridgeBetaHat_eq_ridgeEstimate`, `ridge_augmentedBeta_formula`, `mixedBiasEstimator_ridge_eq_outcomeRegressionEstimator_augmented`), canonical Lasso (`Matrix.IsLassoMinimizer`) and Dantzig selector (`Matrix.IsDantzigSelector`) bridges (`Regularization.lean`), the symmetric IPW dual (`augmentedIpwEst`, `mixedBiasEstimator_eq_ipwTypeEstimator_augmented`), unification of perfectly balanced estimators (`IsPerfectlyBalanced`, $\gamma_j = 1$) with the simultaneous collapse identities of Section 3, and joint non-vacuity witnesses (`NonVacuity.lean`).

## Formalization Notes

During formalization of `augmented_note_v6.tex` (`arXiv:2509.22452v2`), two minor typographical discrepancies were observed in the compiled source; both are repaired in the main statements and documented with explicit standard-Lean-axiom counterexamples on `Papers.arxiv_2509_22452.cfErratumMeasure ∈ cfStrictOverlapModel`:

1. **Section 2, item 1 (`augmented_note_v6.tex:140`, `arXiv:2509.22452v2`)**: The first line of the three-way identity for $\chi(P)$ writes $\chi(P) = E_P\{m_1(O, b_P)\} + E_P(S_0)$, applying $m_1$ to $b_P \in \mathcal{B}$ rather than $a_P \in \mathcal{A}$ (compare line 130 and Theorem 2(i) of Rotnitzky, Smucler, and Robins, *Biometrika* 108(1), 231–238, 2021). The formalization proves the intended identity $\chi(P) = E_P\{m_1(O, a_P)\} + E_P(S_0)$ in `Papers.arxiv_2509_22452.IsMixedBiasDecomposition.param_eq_integral_m₁_add` and records the counterexample `Papers.arxiv_2509_22452.erratum1_integral_m₁_nuisanceB_ne_counterfactualMeanParam` ($2 \neq 5/4$).
2. **Section 3 (`augmented_note_v6.tex:220`, `arXiv:2509.22452v2`)**: In the review of Robins et al. (2007) for the counterfactual outcome mean with $O = (A, L, Y)$ and $Z = (A, L)$, line 220 writes $b_P(Z) = A Y / P(A = 1 \mid L)$, whereas Section 2 (line 199) gives the $Z$-measurable inverse-propensity Riesz representer $b_P(Z) = A / P(A = 1 \mid L)$. The formalization uses the line 199 definition in `Papers.arxiv_2509_22452.cfNuisanceB` and documents the outcome-dependence and expectation discrepancy in `Papers.arxiv_2509_22452.erratum2_wrong_nuisanceB_depends_on_outcome` and `Papers.arxiv_2509_22452.erratum2_integral_wrong_nuisanceB_ne_counterfactualMeanParam` ($9/4 \neq 5/4$).

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2509_22452.lean` | Root umbrella importing all public modules |
| `Papers/arxiv_2509_22452/MixedBias/Defs.lean` | Section 2: core definitions for nonparametric models, mixed bias, Riesz representers, and estimators |
| `Papers/arxiv_2509_22452/MixedBias/Asymptotics.lean` | Section 2: one-step equivalence, double robustness, and consistency in probability |
| `Papers/arxiv_2509_22452/MixedBias.lean` | Section 2: unique influence functions, linear-map decompositions, Riesz representers, and Bruns-Smith subclass |
| `Papers/arxiv_2509_22452/MixedBias/NonVacuity.lean` | Joint intended-domain non-vacuity witness on a nonparametric `Bool × Bool` model |
| `Papers/arxiv_2509_22452/RobinsIdentities.lean` | Section 3: finite-sample estimating-equation collapse and linear nuisance parameterizations |
| `Papers/arxiv_2509_22452/RobinsIdentities/OlsBridge.lean` | Section 3: weighted Gram matrix, OLS-type estimators, three-way collapse, and `multipleOlsEstimate` bridge |
| `Papers/arxiv_2509_22452/CounterfactualMean.lean` | Sections 2–3: counterfactual outcome mean identification and estimator specializations |
| `Papers/arxiv_2509_22452/CounterfactualMean/GeneralOverlapModel.lean` | Sections 2–3: general-covariate overlap models and nonparametric tangent space |
| `Papers/arxiv_2509_22452/CounterfactualMean/GeneralMixedBias.lean` | Sections 2–3: general DQM pathwise derivative of `counterfactualMeanParam` via Hellinger stability |
| `Papers/arxiv_2509_22452/CounterfactualMean/GeneralDecomposition.lean` | Sections 2–3: general-covariate mixed-bias decomposition and continuous-covariate non-vacuity witness |
| `Papers/arxiv_2509_22452/CounterfactualMean/StrictOverlapAtoms.lean` | Sections 2–3: discrete 12-atom reference support and conditional expectation formulas |
| `Papers/arxiv_2509_22452/CounterfactualMean/StrictOverlapModel.lean` | Sections 2–3: discrete strict-overlap nonparametric model and mixed-bias decomposition |
| `Papers/arxiv_2509_22452/CounterfactualMean/ErrataExamples.lean` | Sections 2–3: compiling counterexamples for the two typographical slips in the compiled source |
| `Papers/arxiv_2509_22452/BrunsSmithAugmentation.lean` | Section 4: Proposition 1, Ridge specialization, IPW dual, and perfect balance |
| `Papers/arxiv_2509_22452/BrunsSmithAugmentation/Regularization.lean` | Section 4: canonical Lasso (`IsLassoMinimizer`) and Dantzig selector (`IsDantzigSelector`) bridges and witness |
| `Papers/arxiv_2509_22452/BrunsSmithAugmentation/NonVacuity.lean` | Section 4: joint finite-sample non-vacuity witnesses for augmentation, Ridge, and perfect balance |
