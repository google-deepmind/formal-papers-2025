# Valuation Measure of the Stock Market using Stochastic Volatility and Stock Earnings

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in Andrey Sarantsev, Angel Piotrowski, and Ian Anderson, *Valuation Measure of the Stock Market using Stochastic Volatility and Stock Earnings* (`arXiv:2508.06010v2`).

## Formalization Notes

During formalization of `simulator.tex` (`arXiv:2508.06010v2`), three mathematical discrepancies in intermediate derivations were identified and resolved:

1. **Initial earnings term in Equation (12) (Section 5.1, `simulator.tex:334-336`)**
   - **Compiled statement**:
     $$\ln W(t) - \ln \overline{E}(t) = Q(1) + \cdots + Q(t) - \overline{G}(1) - \cdots - \overline{G}(t) - \ln E(0).$$
   - **Note**: Since $W(t) = \exp(\sum_{s=1}^t Q(s))$ and $\overline{G}(s) = \ln \overline{E}(s) - \ln \overline{E}(s-1)$ telescopes to $\sum_{s=1}^t \overline{G}(s) = \ln \overline{E}(t) - \ln \overline{E}(0)$, the constant subtracted on the right-hand side is $-\ln \overline{E}(0)$ rather than $-\ln E(0)$ (which coincide only when $\overline{E}(0) = E(0)$, e.g. for $L = 1$ or constant initial earnings).
   - **Formal resolution**: Disproved for $L = 2, t = 1$ with $E(-1) = 1$, $E(0) = 3$, $E(1) = 3$, $Q(1) = 0$ in `Papers.arxiv_2508_06010.erratum_eq_w_e_counterexample` ([SimulatorAndErrata.lean](Papers/arxiv_2508_06010/SimulatorAndErrata.lean)). The exact telescoping identity with $-\ln \overline{E}(0)$ is proved in `Papers.arxiv_2508_06010.valuationMeasure_eq_sum_sub_sub_log_zero`.

2. **Spurious $1/L$ factor in Equation (36) (Section 6.5, `simulator.tex:740-743`)**
   - **Compiled statement**:
     $$|\overline{G}(t)| \le \frac{1}{L}\sum_{k=0}^{L-1} |G(t-k)|.$$
   - **Note**: Immediately after proving $-\sum_{i=1}^n |\ln(x_i/y_i)| \le \ln\frac{x_1 + \cdots + x_n}{y_1 + \cdots + y_n} \le \sum_{i=1}^n |\ln(x_i/y_i)|$ in Equation (35), the paper substitutes $n = L$, $x_k = E(t-k)$, and $y_k = E(t-k-1)$ (where the common factor $1/L$ in $\overline{E}(t)/\overline{E}(t-1)$ cancels before taking logarithms) and introduces an extraneous factor $1/L$ in Equation (36).
   - **Formal resolution**: Disproved for $L = 2, t = 0$ with $E(-2) = 1$, $E(-1) = 1$, $E(0) = e$ (where $|\overline{G}(0)| = \ln((e+1)/2) > \frac{1}{2} = \frac{1}{2}(|G(0)| + |G(-1)|)$) in `Papers.arxiv_2508_06010.erratum_eq_AS_counterexample` ([SimulatorAndErrata.lean](Papers/arxiv_2508_06010/SimulatorAndErrata.lean)). The valid bound $|\overline{G}(t)| \le \sum_{k=0}^{L-1} |G(t-k)|$ is proved in `Papers.arxiv_2508_06010.abs_avgEarningsGrowth_le_sum` ([LogMoment.lean](Papers/arxiv_2508_06010/LogMoment.lean)) and suffices unchanged for the logarithmic moment proof of Theorem 3.

3. **Multiplicative vs. exponential notation and omitted $G(t)$ equation in Section 5.3 (Equations (17)–(18), `simulator.tex:417-458`)**
   - **Compiled statement**: The display block Equation (18) (`simulator.tex:421-431`) lists the six equations for $\overline{E}(t), G(t), \overline{G}(t), H(t), H(t) - h$, and $\ln V(t)$ while omitting the structural equation $G(t) = g V(t) + c_G + V(t) Z_G(t)$ displayed immediately above in Equation (17) (`simulator.tex:417`). In the proof of Theorem 2 (`simulator.tex:457`), the paper writes $E(t)/E(t-L) = G(t)\cdot\ldots\cdot G(t-L+1)$ instead of $\exp(G(t) + \cdots + G(t-L+1))$ for $G(s) = \ln E(s) - \ln E(s-1)$.
   - **Formal resolution**: `Papers.arxiv_2508_06010.BubbleEarningsEquations` ([Defs.lean](Papers/arxiv_2508_06010/Defs.lean)) includes Equation (17) alongside Equation (18) so the system closes, and `Papers.arxiv_2508_06010.theorem_bubble_model_stationary` ([ModelsStability.lean](Papers/arxiv_2508_06010/ModelsStability.lean)) proves strict stationarity via the exact exponential telescoping identity $E(t-s)/E(t-L) = \exp(\sum_{j=s}^{L-1} G(t-j))$.

## Source & Attribution

- **Title**: *Valuation Measure of the Stock Market using Stochastic Volatility and Stock Earnings*
- **Author(s)**: Andrey Sarantsev, Angel Piotrowski, Ian Anderson
- **Copyright**: Copyright © 2025 Andrey Sarantsev, Angel Piotrowski, Ian Anderson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.06010 (`arXiv:2508.06010v2`); arXiv q-fin.RM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All definitions, algebraic identities, logarithmic moment bounds, and strict stationarity theorems in `simulator.tex` (`arXiv:2508.06010v2`) are formalized inside `namespace Papers.arxiv_2508_06010` and proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Model definitions & simulator formulas** (Sections 2.1, 3, 4.5, 5.1, 5.3, 6.4, 7.1–7.4): geometric/arithmetic return conversions, trailing $L$-year averaged earnings $\overline{E}(t)$, log earnings growth $G(t)$ and averaged growth $\overline{G}(t)$, cumulative geometric wealth $W(t)$, detrended valuation measure $H(t)$, sample autocorrelation and 5-lag $L_1$ statistics, modified Silverman bandwidth and multivariate product Gaussian kernel density estimator, portfolio glidepath interpolation, absorbed wealth evolution, and sub-annual contribution/withdrawal compounding.
- **OLS / AR(1) equivalence & KDE/simulator properties** (Sections 5.1, 7.2, 7.4): equivalence between the mean-reverting AR(1) dynamics of $H(t)$ and the OLS regression for $Q(t) - \overline{G}(t)$, positivity and unit-integral normalization of the multivariate product Gaussian KDE, and closed-form exponential compounding for sub-annual contributions.
- **Logarithmic moment calculus** (Section 6.5, Lemma 1): subadditivity and product bounds for $\varphi(x) = \max(\ln x, 0)$ via its concave majorant $\psi$, sharp bound on $|\overline{G}(t)|$, and finiteness of $\mathbb{E}[\max(\ln |F(0)|, 0)]$.
- **Strict stationarity of the three financial time-series models** (Theorems 1, 2, and 3): existence of strictly stationary solutions for the simplified model with stock duration (`theorem_simplified_model_stationary`), the combined S&P returns and earnings model (`theorem_bubble_model_stationary`), and the complete three-asset four-factor model (`theorem_main_model_stationary`), together with a nontrivial joint witness on the canonical two-sided i.i.d. 7-dimensional symmetric Rademacher (`±1`) sequence space (`exists_nontrivial_complete_model_stationary`).

Empirical data tables, statistical hypothesis tests on historical S&P 500 / bond / inflation series, Python simulation scripts, and figures in the preprint are empirical/computational and are not formalized as deductive theorems. Minor algebraic discrepancies identified during formalization are documented in `## Formalization Notes`.

## Module Map

| Module | Source correspondence | Key declarations |
|:--- |:--- |:--- |
| [Papers/arxiv_2508_06010.lean](Papers/arxiv_2508_06010/) | Full paper umbrella | Re-exports all modules below |
| [Defs.lean](Papers/arxiv_2508_06010/Defs.lean) | Sections 2.1, 3, 4.5, 5.1, 5.3, 6.4, 7.1–7.4 | `trailingAvgEarnings`, `earningsGrowth`, `avgEarningsGrowth`, `wealthProcess`, `valuationMeasure`, `sampleMean`, `sampleVar`, `empiricalACF`, `acfL1Norm`, `silvermanBandwidth`, `multivariateProductGaussianKDE`, `linearStockWeight`, `wealthStepWithRuin`, `frequentContributionValue`, `SimplifiedDurationEquations`, `BubbleEarningsEquations`, `CompleteAssetEquations` |
| [LogMoment.lean](Papers/arxiv_2508_06010/LogMoment.lean) | Section 6.5, Lemma 1, Equations (29)–(33), (35)–(41) | `phiLogPos`, `psiConcaveMajorant`, `psiConcaveMajorant_add_le`, `phiLogPos_mul_le`, `abs_avgEarningsGrowth_le_sum`, `lemma_sum_product`, `integrable_phiLogPos_avgEarningsGrowth` |
| [SimulatorAndErrata.lean](Papers/arxiv_2508_06010/SimulatorAndErrata.lean) | Sections 5.1, 6.5, 7.2, 7.4, Equations (12)–(16), (36), (42) | `bubbleArParamsOfOls`, `bubble_ar_iff_ols_regression`, `valuationMeasure_eq_sum_sub_sub_log_zero`, `integral_multivariateProductGaussianKDE_eq_one`, `frequentContributionValue_eq_closed_form`, `erratum_eq_AS_counterexample`, `erratum_eq_w_e_counterexample` |
| [StationaryAR.lean](Papers/arxiv_2508_06010/StationaryAR.lean) | Section 6.5, Lemma 2 (`simulator.tex:692-715`) | `IsStrictlyStationary`, `IsShiftEquivariant`, `isStrictlyStationary_of_measurePreserving`, `measurePreserving_path_of_iIndepFun`, `ar1CausalSeries`, `lemma_AR`, `exists_stationary_ar1_of_integrable_logPos` |
| [ModelsStability.lean](Papers/arxiv_2508_06010/ModelsStability.lean) | Theorems 1, 2, 3 (`simulator.tex:321-322`, `444-458`, `683-749`) | `earningsOfGrowth`, `avgGrowthOfGrowth`, `theorem_simplified_model_stationary`, `theorem_bubble_model_stationary`, `theorem_main_model_stationary`, `exists_nontrivial_complete_model_stationary` |
