# Exponential Hedging for the Ornstein–Uhlenbeck Process in the Presence of Linear Price Impact

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Exponential hedging for the Ornstein–Uhlenbeck process in the presence of linear price impact*
- **Author(s)**: Yan Dolinsky
- **Copyright**: Copyright © 2026 Yan Dolinsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.25472 (`arXiv:2509.25472v2`); DOI: https://doi.org/10.1017/jpr.2026.10124; Journal of Applied Probability
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview

This directory formalizes in Lean 4 the mathematical results of Sections 1–3 of
`arxiv.tex` (`arXiv:2509.25472`, single compiled version) inside
`namespace Papers.arxiv_2509_25472`, exported via
[`Papers/arxiv-2509.25472.lean`](Papers/arxiv_2509_25472/).

Rather than assuming external duality, Hitsuda change-of-measure, or $L^2$-density results as
axioms, the formalization proves directly from the upstream stochastic-calculus library:

1. The Hitsuda–Girsanov measure change $\hat{\mathbb{P}} \sim P$ turning $B_t = S_t - S_0$ into a
   standard Brownian motion (`HitsudaGirsanov.lean`), via subinterval Novikov bounds.
2. Exact Riccati–Itô factorization, conditional-expectation representation Eq. (2.3),
   dual KL optimality Eq. (2.2), primal verification and a.e./pathwise uniqueness
   (Theorem 1.1, generalized to arbitrary $\alpha > 0$ and $\Phi_0 \in \mathbb{R}$),
   and dynamic-programming optimality on $[t_0, T]$ (`FeedbackStrategy.lean` through
   `IntervalOptimality.lean`).
3. Both the unconditional extended-nonnegative (`∫⁻`) lower bound
   `ofReal_exp_neg_optimalCertaintyEquivalent_le_lintegral` (with no integrability hypothesis on
   $\exp(-V_T^{\Phi_0,\phi})$) and the Bochner expectation optimality theorem
   `expectedExpUtility_le_optimalFeedbackStrategy` (for $\exp(-V_T^{\Phi_0,\phi}) \in L^1(P)$).
4. Simple bounded adapted dual drift representation and $L^2$ density (Lemma 2.1,
   Eqs. (2.4)–(2.10), plus the repaired Eq. (2.8)), proved across
   `DualSimpleApprox.lean`, `FiltrationTransfer.lean`, `SimpleDualRepresentation.lean`, and
   `SimpleDualDensity.lean`.
5. All comparative statics, market-depth and long-horizon asymptotics (Eq. (1.6)),
   mean-reverting target analysis, and general $(\kappa, \sigma)$ parameter rescaling of Remark 1.2
   (`VariationalKernel.lean`, `ComparativeStatics.lean`).

---

## Formalization Notes

During formalization of `arxiv.tex` (`arXiv:2509.25472`), four
minor intermediate or limiting expressions in the source text were found to require minor
adjustments; each has a compiling counterexample on genuine model objects in
[`WitnessesAndErrata.lean`](Papers/arxiv_2509_25472/WitnessesAndErrata.lean) together with the repaired theorem:

1. **Missing outer expectation $\mathbb{E}_{\mathbb{Q}}$ in Eq. (2.8) (Section 2,
   `arxiv.tex:384-388`)**:
   In the proof of Lemma 2.1, Eq. (2.8) equates the pathwise random variable
   $\int_0^T (\mathbb{E}_{\mathbb{Q}}[B_T - B_t \mid \mathcal{F}_t])^2\,\mathrm{d}t$ to the
   deterministic constant
   $\int_0^T (\int_t^T a_u\,\mathrm{d}u)^2\,\mathrm{d}t + \int_0^T \mathbb{E}_{\mathbb{Q}}[\int_s^T (\int_t^T l_{u,s}\,\mathrm{d}u)^2\,\mathrm{d}t]\,\mathrm{d}s$.
   The equality holds once the outer expectation $\mathbb{E}_{\mathbb{Q}}[\cdot]$ is placed on the
   left-hand side (as used in Eq. (2.2) at line 328 and Eq. (2.5) at lines 353–359).
   - Counterexample: `Papers.arxiv_2509_25472.counterexample_eq_5_gluedWiener` (on canonical
     Wiener space `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi, gluedWienerProcess)` with $T = 5$
     and $\eta_t = \mathbf{1}_{(1,5]}(t)\mathbf{1}_{\{B_1 > 0\}}$, showing the un-integrated integral
     is $\le 16$ on $\{B_1 \le 0\}$ and $\ge 64/3$ on $\{B_1 > 0\}$).
   - Repaired theorem:
     `Papers.arxiv_2509_25472.integral_sq_condExp_ouCenteredPrice_sub_simpleDualMeasure_eq` in
     [`SimpleDualRepresentation.lean`](Papers/arxiv_2509_25472/SimpleDualRepresentation.lean).

2. **Missing factor $\tfrac{1}{2}$ when applying Eq. (3.3) at $\theta = \mu - S_0$ (Section 2,
   `arxiv.tex:485-490`)**:
   In the completion of the proof of Theorem 1.1, evaluating the $L^2[0, T]$ dual
   slice objective Eq. (3.1) at $\Phi_0 = 0$, $\theta = \mu - S_0$, and the minimizer $\hat{a}$
   gives $\tfrac{1}{2}\mathcal{V}(T)(\mu - S_0)^2$ by Eq. (3.3) (line 546), rather than
   $\mathcal{V}(T)(\mu - S_0)^2$. Including this factor $\tfrac{1}{2}$ yields the exponent
   $-\tfrac{1}{2}\mathcal{V}(T)(\mu - S_0)^2 - \tfrac{1}{2}\int_0^T \mathcal{V}(t)\,\mathrm{d}t$
   stated in Theorem 1.1 (Eq. (1.5), line 148).
   - Counterexamples: `Papers.arxiv_2509_25472.counterexample_line_489` (for all $\delta > 0$,
     $T > 0$, $\mu \neq S_0$) and `Papers.arxiv_2509_25472.counterexample_errata_2_3_4_concrete`.
   - Repaired theorems: `Papers.arxiv_2509_25472.dualSliceFunctional_zero_dualSliceMinimizer` in
     [`SliceVariational.lean`](Papers/arxiv_2509_25472/SliceVariational.lean) and
     `Papers.arxiv_2509_25472.expectedExpUtility_optimalFeedbackStrategy_zero` in
     [`PrimalOptimality.lean`](Papers/arxiv_2509_25472/PrimalOptimality.lean).

3. **Frictionless limit ($\delta \to \infty$) exponent $-\tfrac{1}{2}T^2$ vs. $-\tfrac{1}{4}T^2$
   (Section 1, `arxiv.tex:173-177`)**:
   Substituting $\mathcal{V}(t) \to t$ as $\delta \to \infty$ into Eq. (1.5) gives
   $-\tfrac{1}{2}T(\mu - S_0)^2 - \tfrac{1}{2}\int_0^T t\,\mathrm{d}t =
   -\tfrac{1}{2}T(\mu - S_0)^2 - \tfrac{1}{4}T^2$, so the limiting optimal expected utility is
   $-\exp\bigl(-\tfrac{1}{2}T(\mu - S_0)^2 - \tfrac{1}{4}T^2\bigr)$ rather than having
   $-\tfrac{1}{2}T^2$.
   - Counterexamples: `Papers.arxiv_2509_25472.counterexample_line_175` (for every filtered
     Brownian market model with continuous paths and $T > 0$, $\mu, S_0 \in \mathbb{R}$) and
     `Papers.arxiv_2509_25472.counterexample_errata_2_3_4_concrete`.
   - Repaired theorem:
     `Papers.arxiv_2509_25472.tendsto_expectedExpUtility_optimal_zero_atTop_depth` in
     [`ComparativeStatics.lean`](Papers/arxiv_2509_25472/ComparativeStatics.lean).

4. **Rescaled frictionless limit ($\hat{\delta} \to \infty$) in Remark 1.2 (Section 1,
   `arxiv.tex:248-253`)**:
   Combining $T = \kappa\hat{T}$ (line 235) and
   $\mu - S_0 = \tfrac{\sqrt{\kappa}}{\sigma}(\hat{\mu} - \hat{S}_0)$ (line 239) with item 3 yields
   $-\exp\bigl(-\tfrac{1}{2}\tfrac{\kappa^2\hat{T}}{\sigma^2}(\hat{\mu} - \hat{S}_0)^2 -
   \tfrac{1}{4}\kappa^2\hat{T}^2\bigr)$, whereas line 250 omits the factors $\tfrac{1}{2}$ and
   $\tfrac{1}{4}$ and writes $T$ instead of $\hat{T}$ in the first term. The qualitative
   monotonicity conclusions of Remark 1.2 (increasing in $\kappa$, decreasing in $\sigma$) remain
   valid for the corrected limiting value.
   - Counterexamples: `Papers.arxiv_2509_25472.counterexample_line_250_rescaled`,
     `Papers.arxiv_2509_25472.counterexample_line_250_physical`, and
     `Papers.arxiv_2509_25472.counterexample_errata_2_3_4_concrete`.
   - Repaired theorems:
     `Papers.arxiv_2509_25472.tendsto_rescaledExpectedExpUtility_atTop_depth`,
     `Papers.arxiv_2509_25472.strictMonoOn_rescaledFrictionlessValue_kappa`, and
     `Papers.arxiv_2509_25472.strictAntiOn_rescaledFrictionlessValue_sigma` in
     [`ComparativeStatics.lean`](Papers/arxiv_2509_25472/ComparativeStatics.lean).

---

## Section-to-Module Mapping

| Source section / result | Module(s) | Key declarations |
| :--- | :--- | :--- |
| §1 Setup: OU price Eq. (1.1), wealth Eq. (1.2), strategies $\mathcal{A}$, utility Eq. (1.3), $\alpha$-scaling | [`MarketModel.lean`](Papers/arxiv_2509_25472/MarketModel.lean) | `ouStockPrice`, `ouCenteredPrice`, `IsAdmissibleStrategy`, `portfolioWealth`, `selfFinancing_portfolioWealth`, `alpha_mul_portfolioWealth` |
| §1 Kernel $\mathcal{V}(t)$, $\dot{\mathcal{V}}(t)$, limits ($\delta \downarrow 0, \delta \to \infty, T \to \infty$), Eq. (1.6) | [`VariationalKernel.lean`](Papers/arxiv_2509_25472/VariationalKernel.lean) | `hedgingValueKernel`, `deriv_hedgingValueKernel`, `tendsto_hedgingValueKernel_atTop_left`, `tendsto_certaintyEquivalentRate_atTop`, `feedbackNumerCoeff`, `feedbackDenomCoeff` |
| §1–§2 Smooth Riccati matrix $(P_{11}, P_{12}, P_{22})$ & HJB ODEs | [`RiccatiHJB.lean`](Papers/arxiv_2509_25472/RiccatiHJB.lean) | `riccatiP11`, `riccatiP12`, `riccatiP22`, `riccatiQuadForm`, `riccati_ode_P11`, `riccati_ode_P12`, `riccati_ode_P22`, `deriv_riccatiQuadForm_hjb` |
| §3 Lemma 3.1 boundary-value harmonic problem | [`HarmonicSlice.lean`](Papers/arxiv_2509_25472/HarmonicSlice.lean) | `IsBoundaryAC`, `harmonicAction`, `harmonicMinimizer`, `harmonicMinValue` |
| §3 Lemma 3.2, Eqs. (3.1)–(3.3) | [`SliceVariational.lean`](Papers/arxiv_2509_25472/SliceVariational.lean) | `dualSliceFunctional`, `dualSliceMinimizer`, `dualSliceMinValue`, `integral_dualSliceMinimizer`, `dualSliceFunctional_zero_dualSliceMinimizer`, `csInf_dualSliceFunctional` |
| §2 Hitsuda–Girsanov measure $\hat{\mathbb{P}}$, Eq. (2.1), supremum moment bounds | [`HitsudaGirsanov.lean`](Papers/arxiv_2509_25472/HitsudaGirsanov.lean), [`ItoProcessCalculus.lean`](Papers/arxiv_2509_25472/ItoProcessCalculus.lean) | `refMeasure`, `ouRefBrownian`, `ouLogDensity`, `ouLogDensityPathwise`, `isFilteredPreBrownianReal_ouRefBrownian`, `exists_integrable_exp_mul_sup_sq_ouStockPrice` |
| §1–§2 Optimal feedback strategy Eq. (1.4), Riccati–Itô factorization, $\hat{\mathbb{Q}}$ moments | [`FeedbackStrategy.lean`](Papers/arxiv_2509_25472/FeedbackStrategy.lean), [`RiccatiFactorization.lean`](Papers/arxiv_2509_25472/RiccatiFactorization.lean), [`OptimalDualMeasure.lean`](Papers/arxiv_2509_25472/OptimalDualMeasure.lean) | `optimalFeedbackStrategy`, `optimalSharePosition`, `optimalCertaintyEquivalent`, `optimalFeedbackStrategy_eq_feedbackRate`, `exp_neg_portfolioWealth_optimal_ae_eq`, `optimalDualMeasure`, `optimalDualBrownian` |
| §2 Conditional-expectation form Eq. (2.3) & dual optimality Eq. (2.2) | [`FeedbackRepresentation.lean`](Papers/arxiv_2509_25472/FeedbackRepresentation.lean), [`DualOptimality.lean`](Papers/arxiv_2509_25472/DualOptimality.lean) | `optimalFeedbackStrategy_ae_eq_condExp_optimalDualMeasure`, `IsDualAdmissibleMeasure`, `dualObjective`, `dualObjective_optimalDualMeasure`, `eq_optimalDualMeasure_of_dualObjective_eq`, `sInf_dualObjective_eq_optimalCertaintyEquivalent` |
| §1–§2 Theorem 1.1, Eq. (1.5), uniqueness, general $\alpha > 0$, DP on $[t_0, T]$ | [`PrimalOptimality.lean`](Papers/arxiv_2509_25472/PrimalOptimality.lean), [`IntervalOptimality.lean`](Papers/arxiv_2509_25472/IntervalOptimality.lean) | `expectedExpUtility_optimalFeedbackStrategy_zero`, `expectedExpUtility_zero_le_optimalFeedbackStrategy`, `eq_optimalFeedbackStrategy_ae_of_continuous_of_expectedExpUtility_eq`, `optimalAlphaFeedbackStrategy`, `condExp_exp_neg_portfolioWealth_optimal_le_glued` |
| §1 Comparative statics, target $X_t$, Remark 1.2 $(\kappa, \sigma)$ rescaling & asymptotics | [`ComparativeStatics.lean`](Papers/arxiv_2509_25472/ComparativeStatics.lean) | `expectedExpUtility_optimal_zero_strictMono_horizon`, `tendsto_expectedExpUtility_optimal_zero_atTop_depth`, `tendsto_optimalSharePosition_atTop_depth`, `expectedExpUtility_rescaled_le_optimal`, `tendsto_rescaledExpectedExpUtility_atTop_depth` |
| §2 Lemma 2.1: simple measures Eqs. (2.4)–(2.10), repaired Eq. (2.8) | [`DualSimpleApprox.lean`](Papers/arxiv_2509_25472/DualSimpleApprox.lean), [`FiltrationTransfer.lean`](Papers/arxiv_2509_25472/FiltrationTransfer.lean), [`SimpleDualRepresentation.lean`](Papers/arxiv_2509_25472/SimpleDualRepresentation.lean) | `IsSimpleDualRate`, `simpleDualMeasure`, `filtration_le_nullAugment_simpleDualBrownian`, `integral_sq_condExp_ouCenteredPrice_sub_simpleDualMeasure_eq`, `dualObjective_simpleDualMeasure_eq`, `optimalCertaintyEquivalent_le_dualObjective_simpleDualMeasure` |
| §2 Lemma 2.1: bounded-drift bridge, Grönwall/Doob moments, simple-measure density | [`DualDensityBridge.lean`](Papers/arxiv_2509_25472/DualDensityBridge.lean), [`DominatedGronwall.lean`](Papers/arxiv_2509_25472/DominatedGronwall.lean), [`UniformDualMoments.lean`](Papers/arxiv_2509_25472/UniformDualMoments.lean), [`TruncatedDualConvergence.lean`](Papers/arxiv_2509_25472/TruncatedDualConvergence.lean), [`SimpleDualMoments.lean`](Papers/arxiv_2509_25472/SimpleDualMoments.lean), [`SimpleDualDensity.lean`](Papers/arxiv_2509_25472/SimpleDualDensity.lean) | `dualRefDrift`, `truncatedDualRefDrift`, `integral_sq_pathSupSq_brownian_le`, `tendsto_dualObjective_truncatedDual`, `sInf_dualObjective_simpleDualMeasure_eq_sInf_dualAdmissible` |
| Canonical Wiener-space non-vacuity witnesses & source-discrepancy counterexamples | [`WitnessesAndErrata.lean`](Papers/arxiv_2509_25472/WitnessesAndErrata.lean) | `exists_gluedWiener_theorem1_1_and_lemma2_1_witness`, `exists_gluedWiener_alpha_nonzero_init_witness`, `counterexample_eq_5_gluedWiener`, `counterexample_line_489`, `counterexample_line_175`, `counterexample_line_250_rescaled`, `counterexample_line_250_physical`, `counterexample_errata_2_3_4_concrete` |
