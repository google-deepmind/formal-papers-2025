# Insights into Tail-Based and Order Statistics (`arXiv:2511.04784`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, finite-sample distributions, strong convergence laws, and asymptotic normality and ratio-distribution theorems in Hamidreza Maleki Almani, *"Insights into Tail-Based and Order Statistics"* (`arXiv:2511.04784`).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Hamidreza Maleki Almani, *Insights into Tail-Based and Order Statistics* (`arXiv:2511.04784`, `Ptail.tex`), together with the repaired Lean 4 theorems and machine-checked counterexamples under standard Lean axioms.

### 1. Joint CDF of Order Statistics Outside Strict Coordinate Monotonicity (Section 2, Theorem 2.5)

- **Source location**: `Ptail.tex`, Section 2, Theorem 2.5 (display (2.6), lines 299–308) and Proof 1 (display (2.8), lines 391–404).
- **Note**:
  1. Theorem 2.5 states that $F_{(r_1, \dots, r_k)}^n(x_1, \dots, x_k)$ equals the multinomial sum when $x_1 < x_2 < \cdots < x_k$ and equals $0$ otherwise. Because a joint cumulative distribution function is coordinatewise nondecreasing, it does not vanish when $x_1 < \cdots < x_k$ fails if all $x_i$ lie above the lower support of the law.
  2. In Proof 1, display (2.8) (line 396) replaces an arbitrary tuple $(y_1, \dots, y_k)$ by its ascending sort $(y_{(1)}^k, \dots, y_{(k)}^k)$. Because $X_{(r_1)}^n \le \cdots \le X_{(r_k)}^n$ holds pointwise, the event $\bigcap_{j=1}^k \{X_{(r_j)}^n \le y_j\}$ is instead equivalent to $\bigcap_{j=1}^k \{X_{(r_j)}^n \le y'_j\}$, where $y'_j = \min_{m \ge j} y_m$ is the running suffix minimum of $y$.
- **Counterexamples**:
  - `Papers.arxiv_2511_04784.exists_orderStatistic_jointCdf_ne_zero_of_not_strictMono` (`Papers/arxiv-2511.04784/JointOrderStatCdf.lean`): for $n = 2$, $k = 2$, $(r_1, r_2) = (1, 2)$, $(x_1, x_2) = (4/5, 1/2)$ (not strictly increasing), and two independent $\mathrm{Uniform}(0, 1)$ random variables, the joint cumulative probability is $1/4 \ne 0$.
  - `Papers.arxiv_2511_04784.exists_orderStatistic_jointCdf_ne_sort` (`Papers/arxiv-2511.04784/JointOrderStatCdf.lean`): in the same setting, the joint cumulative probability is $1/4$, whereas evaluating the multinomial formula at the ascending sort $(1/2, 4/5)$ gives $11/20 \ne 1/4$.
- **Formalization**: `Papers.arxiv_2511_04784.measureReal_forall_orderStatistic_le` and `Papers.arxiv_2511_04784.measureReal_forall_orderStatistic_le_eq_nestedSum` (`Papers/arxiv-2511.04784/JointOrderStatCdf.lean`) evaluate the multinomial and nested sums at `suffixMin x` for arbitrary $x \in \mathbb{R}^k$ and arbitrary Borel probability laws.

### 2. Finite-Sample Exact CDF of Quantile Contribution (Section 3, Proposition 3.1)

- **Source location**: `Ptail.tex`, Section 3, Proposition 3.1 (displays (3.1)–(3.3), lines 484–570).
- **Note**:
  1. Lines 503 and 555 deduce from the strong law of large numbers that there exists a deterministic $N_0 \ge 1$ such that $\sum_{i=1}^n X_i > 0$ (or $< 0$) almost surely for all $n \ge N_0$ whenever $\mathbb{E}[X] > 0$ (or $< 0$). Almost-sure convergence implies each sample path has a path-dependent threshold $N_0(\omega)$, not a uniform deterministic $N_0$ when the support extends to both signs.
  2. Lines 528–552 integrate $x_1$ over $[L(x_2, \dots, x_n), x_2)$ as $F(x_2) - F(L)$ without enforcing $L \le x_2$, omitting the upper clamp $\min(u_2, F(L))$ in displays (3.1) and (3.2).
  3. Display (3.3) (lines 508–510) splits $\sum_{i=1}^{\lceil np \rceil - 1} X_{(i)}^n$ into $X_{(1)}^n + \sum_{i=2}^{\lceil np \rceil - 1} X_{(i)}^n$, which requires $\lceil np \rceil \ge 2$ (equivalently $np > 1$).
- **Counterexamples**:
  - `Papers.arxiv_2511_04784.exists_prob_sum_lt_zero_gaussianReal` (`Papers/arxiv-2511.04784/ExactDistribution.lean`): for i.i.d. $\mathcal{N}(2, 1)$ variables ($\mathbb{E}[X] = 2 > 0$), $\mathbb{P}[\sum_{i=1}^n X_i < 0] > 0$ for every $n \ge 1$.
  - `Papers.arxiv_2511_04784.exists_unclamped_prop31_lt_zero_gaussianReal` and `Papers.arxiv_2511_04784.exists_unclamped_prop31_gt_one_gaussianReal` (`Papers/arxiv-2511.04784/ExactDistribution.lean`): without the $\min(u_2, \cdot)$ clamp, the displayed right-hand side of `(3.1)` is strictly negative for arbitrarily large $n$ on $\mathcal{N}(2, 1)$ with $p = 1/2$, $\lambda = 1/4$, and the right-hand side of `(3.2)` strictly exceeds $1$ for arbitrarily large $n$ on $\mathcal{N}(-2, 1)$ with $p = 3/4$, $\lambda = 1/2$.
  - `Papers.arxiv_2511_04784.exists_ceil_one_breaks_eq_3_3` (`Papers/arxiv-2511.04784/ExactDistribution.lean`): at $n = 2$, $p = 1/3$ ($\lceil np \rceil = 1$), $x = (1, 2)$, and $\lambda = 3/4$, $\Lambda_2(1/3) = 1 > 3/4$ even though $x_1 = 1 \ge ((1 - 3/4)/(3/4))(1 + 2) = 1$ (and $x_1 \ge L_{1, 3/4}(x_2) = 2/3$).
- **Formalization**: `Papers.arxiv_2511_04784.exactQuantileContribution_cdf_same_sign`, `exactQuantileContribution_cdf_opp_sign`, `exactQuantileContribution_cdf_signed`, `exactQuantileContribution_cdf_of_ae_nonneg`, and `exactQuantileContribution_cdf_of_ae_nonpos` (`Papers/arxiv-2511.04784/ExactDistribution.lean`) include $\lceil np \rceil \ge 2$ ($np > 1$), the $\min(u_2, \cdot)$ clamp in `exactQuantileContributionIntegral`, and explicit sample-sum sign conditioning (or a.e. nonnegativity/nonpositivity of the law).

### 3. Asymptotic Variance and Quantile-Plateau Uniqueness in Theorem 5.1 (Section 5)

- **Source location**: `Ptail.tex`, Section 5, Theorem 5.1 (display (5.2), lines 718–726).
- **Note**:
  1. Display `(5.2)` writes the limiting variance factor of $\sqrt{n}(U_n(p) - a_{q_p})$ as $(b^+_{q_p})^2 + (b^-_{q_p})^2 + 2 a^+_{q_p} a^-_{q_p} = \mathrm{Var}(X_1 \mathbf{1}_{\{X_1 \ge q_p\}})$. In the Bahadur linearization $U_n(p) - a_{q_p} = \frac{1}{n}\sum_{i=1}^n \bigl((X_i - q_p)\mathbf{1}_{\{X_i \ge q_p\}} - \mathbb{E}[(X_1 - q_p)\mathbf{1}_{\{X_1 \ge q_p\}}]\bigr) + o_P(n^{-1/2})$, random fluctuations of the sample quantile $Q_n(p)$ shift $X_i$ by $-q_p$ on $\{X_i \ge q_p\}$, giving asymptotic variance $\mathrm{Var}\bigl((X_1 - q_p)\mathbf{1}_{\{X_1 \ge q_p\}}\bigr) = \mathrm{Var}(X_1 \mathbf{1}_{\{X_1 \ge q_p\}}) + p(1 - p)q_p^2 - 2 p q_p a_{q_p}$ (`centeredTailVariance μ q_p`).
  2. Continuity of the CDF $F$ at $q_p$ alone permits flat quantile plateaus $[q_p, q_p^+]$ where $F(x) = p$ on an interval of positive length; on such a plateau, $\sqrt{n}(U_n(p) - a_{q_p})$ does not converge in distribution to any centered normal law $\mathcal{N}(0, v)$.
- **Counterexamples**:
  - `Papers.arxiv_2511_04784.exists_uniform_orderStatTailMean_variance_limit_ne_formula` (`Papers/arxiv-2511.04784/AsymptoticNumeratorCounterexamples.lean`): for $\mu = \mathrm{Uniform}(0, 1)$ at $p = 1/2$, $n \cdot \mathrm{Var}(U_n(1/2)) \to 5/192$, whereas $(b^+_{1/2})^2 + (b^-_{1/2})^2 + 2 a^+_{1/2} a^-_{1/2} = 29/192 \ne 5/192$, and $\sqrt{n}(U_n(1/2) - a_{1/2})$ does not converge in distribution to $\mathcal{N}(0, 29/192)$.
  - `Papers.arxiv_2511_04784.exists_continuousCdf_plateau_not_tendstoInDistribution_gaussian` (`Papers/arxiv-2511.04784/AsymptoticNumeratorCounterexamples.lean`): for `bimodalPlateauMeasure` (an equal-weight mixture of $\mathrm{Uniform}(0, 1)$ and $\mathrm{Uniform}(2, 3)$ with continuous CDF everywhere and plateau $[1, 2]$ at $p = 1/2$, $q_{1/2} = 1$, $a_1 = 5/4$), $\sqrt{n}(U_n(1/2) - 5/4)$ does not converge in distribution to $\mathcal{N}(0, v)$ for any $v \in \mathbb{R}_{\ge 0}$.
- **Formalization**: `Papers.arxiv_2511_04784.tendstoInDistribution_sqrt_mul_orderStatTailMean_sub` and `Papers.arxiv_2511_04784.tendsto_nat_mul_variance_orderStatTailMean` (`Papers/arxiv-2511.04784/AsymptoticNumerator.lean`) add right-uniqueness `∀ ε > 0, p < cdf μ (μ.quantile p + ε)` at $q_p$ and establish convergence to $\mathcal{N}(0, \mathrm{centeredTailVariance}\,\mu\,q_p)$.

### 4. Rescaled Asymptotic Covariance in Lemma 6.1 (Section 6)

- **Source location**: `Ptail.tex`, Section 6, Lemma 6.1 (display (6.3), lines 849–859).
- **Note**: Display `(6.3)` states $c_n(p) \approx a^{(2)}_{q_p} - \mu a_{q_p} = b^2_{q_p} - \tilde{a}_{q_p} a_{q_p}$. Accounting for the Bahadur quantile-fluctuation term $-q_p \mathbf{1}_{\{X_i \ge q_p\}}$ in $U_n(p)$ yields $\mathrm{Cov}\bigl((X_1 - q_p)\mathbf{1}_{\{X_1 \ge q_p\}}, X_1\bigr) = a^{(2)}_{q_p} - \mu a_{q_p} - q_p\bigl(a_{q_p} - (1 - p)\mu\bigr)$ (`centeredTailCov μ q_p`).
- **Counterexample**: `Papers.arxiv_2511_04784.exists_uniform_covariance_limit_ne_uncentered` (`Papers/arxiv-2511.04784/AsymptoticCovariance.lean`): for $\mu = \mathrm{Uniform}(0, 1)$ at $p = 1/2$, $n \cdot \mathrm{Cov}(U_n(1/2), Z_n) \to 1/24$, whereas $a^{(2)}_{1/2} - \mu a_{1/2} = 5/48 \ne 1/24$.
- **Formalization**: `Papers.arxiv_2511_04784.tendsto_nat_mul_covariance_orderStatTailMean_sampleMean` and `Papers.arxiv_2511_04784.tendsto_correlation_orderStatTailMean_sampleMean` (`Papers/arxiv-2511.04784/AsymptoticCovariance.lean`) prove convergence to `centeredTailCov μ q_p` and the corresponding correlation limit.

### 5. Additional Formalization Note: $|\Lambda_n(p)| \le 1$ Under Mixed-Sign Observations (Section 1)

- **Source location**: `Ptail.tex`, Section 1, line 197.
- **Note**: Line 197 states that $|\Lambda_n(p)| \le 1$ for all $p \in [0, 1]$ and $n \ge 1$. This holds whenever the observations have a uniform sign (`abs_quantileContribution_le_one_of_nonneg` and `abs_quantileContribution_le_one_of_nonpos` in `Papers/arxiv-2511.04784/Defs.lean`), as in the income, energy, and emissions applications discussed in Section 1, but can fail when observations take both positive and negative values (`exists_abs_quantileContribution_gt_one`: for $x = (-1, 2)$ and $p = 3/4$, $|\Lambda_2(3/4)| = 2 > 1$).

### 6. Log-Normal Variance Formula and Missing Hypotheses in Remark 6.5 (Section 6)

- **Source location**: `Ptail.tex`, Section 6, Remark 6.5 (display (6.12), lines 1120–1139).
- **Note**:
  1. Display (6.12) substitutes the uncentered variance formula $(b^+_{q_p})^2 + (b^-_{q_p})^2 + 2 a^+_{q_p} a^-_{q_p} = \mathrm{Var}(X_1 \mathbf{1}_{\{X_1 \ge q_p\}})$ from Theorem 5.1 and the uncentered covariance formula $b^2_{q_p} - \tilde{a}_{q_p} a_{q_p} = a^{(2)}_{q_p} - \mu a_{q_p}$ from Lemma 6.1 into the Katz logarithmic variance of Proposition 6.4 (display (6.8)), omitting the Bahadur quantile-fluctuation corrections captured by `centeredTailVariance μ q_p` and `centeredTailCov μ q_p`.
  2. Passing to the population parameters in Remark 6.5 also omits the regularity hypotheses inherited from Theorem 5.1 and Lemma 6.1 (square integrability `MemLp id 2 μ`, continuity of `cdf μ` at $q_p$, and right-uniqueness `∀ ε > 0, p < cdf μ (μ.quantile p + ε)`) as well as the ratio positivity assumption $0 < a_{q_p} / \mu$ needed for $\log(a_{q_p} / \mu) \in \mathbb{R}$ and the logarithmic delta method (Proposition 6.4 likewise assumes only $\mu \ne 0$).
- **Counterexample**: `Papers.arxiv_2511_04784.exists_uniform_remark_6_5_logVariance_ne_formula` (`Papers/arxiv-2511.04784/AsymptoticRatio.lean`): for $\mu = \mathrm{Uniform}(0, 1)$ at $p = 1/2$, all standing regularity hypotheses hold ($q_{1/2} = 1/2$, $\mu_X = 1/2$, $a_{1/2} = 3/8$, $a_{1/2}/\mu_X = 3/4 > 0$), and the true asymptotic logarithmic variance is `populationKatzLogVariance μ (1/2) = 2/27`, whereas substituting display `(6.12)`'s uncentered formulas ($29/192$ and $5/48$) into `katzLogVariance` gives $8/27 \ne 2/27$. Consequently, $\sqrt{n}(\log |\Lambda_n(1/2)| - \log(3/4))$ converges in distribution to $\mathcal{N}(0, 2/27)$ rather than $\mathcal{N}(0, 8/27)$, and $\exp(\sqrt{n}\log |\Lambda_n(1/2) / (3/4)|)$ converges in distribution to $\mathrm{LN}(0, 2/27)$ rather than $\mathrm{LN}(0, 8/27)$.
- **Formalization**: `Papers.arxiv_2511_04784.tendstoInDistribution_sqrt_mul_log_quantileContribution_sub`, `Papers.arxiv_2511_04784.tendstoInDistribution_sqrt_mul_log_quantileContribution_sub_logNormal`, and `Papers.arxiv_2511_04784.remark_6_5_logNormal_limit` (`Papers/arxiv-2511.04784/AsymptoticRatio.lean`) supply square integrability, continuity at $q_p$, right-uniqueness, and $0 < a_{q_p}/\mu$, establishing convergence toward $\mathcal{N}(0, \mathrm{populationKatzLogVariance}\,\mu\,p)$, $\mathrm{LN}(0, \mathrm{populationKatzLogVariance}\,\mu\,p)$, and the scaled limit $\mathrm{LN}(\log(a_{q_p}/\mu), \mathrm{populationKatzLogVariance}\,\mu\,p)$ via `map_mul_logNormalMeasure_eq_logNormalMeasure`.

## Source & Attribution

- **Title**: *Insights into Tail-Based and Order Statistics*
- **Author(s)**: Hamidreza Maleki Almani
- **Copyright**: Copyright © 2025 Hamidreza Maleki Almani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.04784 (`arXiv:2511.04784v1`); arXiv math.ST (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All Lean declarations in `Papers.arxiv_2511_04784` are proved completely (`0` `sorry`s) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- Sections 1–6 of `Ptail.tex` (Introduction through Asymptotic Distribution of Tail-Based Statistic) are formalized in full, including exact repairs and machine-checked counterexamples for the statement discrepancies documented in `## Formalization Notes` (Theorem 2.5, Proposition 3.1, Theorem 5.1, Lemma 6.1, and Remark 6.5).
- Section 7 (Simulation and Calibration, Figure 1, and Table 1) consists of empirical Monte Carlo simulations rather than mathematical theorems and is outside the mathematical theorem scope.

## Module Overview

- [`Papers/arxiv-2511.04784.lean`](Papers/arxiv_2511_04784/): Root umbrella module re-exporting all submodules below.
- [`Defs.lean`](Papers/arxiv_2511_04784/Defs.lean): Heavy-tailed, fat-tailed, long-tailed, and subexponential distribution classes and implications (Section 1); empirical quantile $Q_n(p) = X_{(\lceil np \rceil)}^n$, order-statistic and indicator tail means $U_n(p)$, sample quantile contribution $\Lambda_n(p)$ (displays (1.1)–(1.2), (2.1), (4.4)), sign-definite $|\Lambda_n(p)| \le 1$ bounds, and population tail moment parameters (`tailMoment`, `lowerTailMoment`, `tailSecondMoment`, `tailVariance`, `centeredTailVariance`, `centeredTailCov`).
- [`OrderStatistics.lean`](Papers/arxiv_2511_04784/OrderStatistics.lean): Marginal CDF and PDF of a single order statistic via the regularized incomplete beta function and binomial tail sum (Proposition 2.1, displays (2.2)–(2.3)), joint PDFs of strictly increasing subtuples and full sorted samples (Theorem 2.2, Corollary 2.3), and binomial-sum identities for the shifted incomplete beta integral (Lemma 2.4).
- [`JointOrderStatCdf.lean`](Papers/arxiv_2511_04784/JointOrderStatCdf.lean): Joint CDF of order statistics via multinomial counts and iterated nested summation (Theorem 2.5, Corollary 2.6), suffix-minimum extension `suffixMin` to arbitrary threshold tuples $x \in \mathbb{R}^k$, and unit-uniform counterexamples.
- [`ExactDistribution.lean`](Papers/arxiv_2511_04784/ExactDistribution.lean): Exact finite-sample CDF of $\Lambda_n(p)$ via the $(n - 1)$-fold order-simplex integral (Proposition 3.1), together with Gaussian and $\lceil np \rceil = 1$ counterexamples.
- [`StrongConvergence.lean`](Papers/arxiv_2511_04784/StrongConvergence.lean): Distribution-free plateau quantile convergence, almost-sure and in-measure convergence of $Q_n(p)$, $U_n(p)$, $V_n(p)$, and $\Lambda_n(p)$ toward $a_{q_p} / \mathbb{E}[X_1]$ (Lemma 4.1, Corollary 4.2, Theorem 4.3), and explicit Pareto asymptotics.
- [`AsymptoticNumerator.lean`](Papers/arxiv_2511_04784/AsymptoticNumerator.lean): Bahadur $L^2$ linearization, asymptotic normality of $\sqrt{n}(U_n(p) - a_{q_p})$, and rescaled variance limit `centeredTailVariance` (Theorem 5.1).
- [`AsymptoticNumeratorCounterexamples.lean`](Papers/arxiv_2511_04784/AsymptoticNumeratorCounterexamples.lean): Explicit $\mathrm{Uniform}(0, 1)$ variance counterexample and bimodal quantile-plateau CLT counterexample for Theorem 5.1.
- [`AsymptoticCovariance.lean`](Papers/arxiv_2511_04784/AsymptoticCovariance.lean): Rescaled asymptotic covariance $n \cdot \mathrm{Cov}(U_n(p), Z_n) \to \mathrm{centeredTailCov}\,\mu\,q_p$ and correlation convergence (Lemma 6.1), with a $\mathrm{Uniform}(0, 1)$ counterexample to the uncentered covariance formula.
- [`NormalRatioDensity.lean`](Papers/arxiv_2511_04784/NormalRatioDensity.lean): Geary–Hinkley decorrelation and exact Hinkley probability density functions for uncorrelated and correlated normal ratios (Lemma 6.2, Theorem 6.3).
- [`AsymptoticRatio.lean`](Papers/arxiv_2511_04784/AsymptoticRatio.lean): Bivariate central limit theorem for $(U_n(p), Z_n)$, Katz ratio and log-normal central limit theorems for $\Lambda_n(p)$ (Proposition 6.4, Remark 6.5, display (6.12)), scale-equivariance of `logNormalMeasure`, joint intended-domain verification on $\mathrm{Pareto}(1, 3)$ at $p = 1/2$, and an explicit $\mathrm{Uniform}(0, 1)$ counterexample to Remark 6.5 display (6.12).
