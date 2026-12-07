# Predictive Inference for Time Series: Why Is Split Conformal Effective Despite Temporal Dependence? (`arXiv:2510.02471v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rina Foygel Barber and Ashwin Pananjady, *"Predictive inference for time series: why is split conformal effective despite temporal dependence?"* (`arXiv:2510.02471v2`), carried out in `namespace Papers.arxiv_2510_02471`.

## Formalization Notes

The notes below record statement discrepancies identified during the Lean 4 formalization of Rina Foygel Barber and Ashwin Pananjady, *"Predictive inference for time series: why is split conformal effective despite temporal dependence?"* (`arXiv:2510.02471v2`, `main1.tex`).

### 1. Zero-Slack Infinite-Cardinality Display in Section 3.2 (`main1.tex`, lines 356–359)

#### Source Statement (`arXiv:2510.02471v2`)

Immediately following Theorem 2 (`main1.tex`, lines 347–354), which constructs a stationary time series $\mathbf{Z} \in \mathcal{Z}^{n+1}$ and score function $s : \mathcal{Z} \to \mathbb{R}$ achieving
$$\min_{\tau \in \{0, \dots, n\}} \left\{\frac{\tau}{n+1} + 2\beta(\tau)\right\} \le b$$
and
$$\mathbb{P}\{Y_{n+1} \in \widehat{C}_n(X_{n+1})\} \le \left(1 - \frac{b}{4}\right)(1 - \alpha) + \frac{n(n+1)}{2|\mathcal{Z}|},$$
Section 3.2 (`main1.tex` lines 356–359) states:

> In particular, if $|\mathcal{Z}| = \infty$ (i.e., at least one of the spaces $\mathcal{X}$ and $\mathcal{Y}$ has infinite cardinality), then we obtain the upper bound
> $$\mathbb{P}\{Y_{n+1} \in \widehat{C}_n(X_{n+1})\} \le (1 - \alpha) - \frac{1 - \alpha}{4} \cdot b \le (1 - \alpha) - \frac{1 - \alpha}{4} \cdot \min_{\tau \in \{0, \dots, n\}} \left\{\frac{\tau}{n+1} + 2\beta(\tau)\right\}.$$

#### Note

As stated for an arbitrary space $\mathcal{Z} = \mathcal{X} \times \mathcal{Y}$ with $|\mathcal{Z}| = \infty$, the zero-slack inequality does not hold when $\mathcal{Z}$ is countably infinite and $b = 0$:

- Take $\mathcal{X} = \mathbb{N}$ and $\mathcal{Y} = \mathrm{PUnit}$ (so $\mathcal{Z} = \mathbb{N} \times \mathrm{PUnit}$ is countably infinite, $|\mathcal{Z}| = \infty$), $n = 1$, $\alpha = 1/2$ (so $(1 - \alpha)(n + 1) = 1 \in \mathbb{Z}$), and $b = 0$.
- Let $\mathbf{Z} = (Z_0, Z_1)$ be any stationary time series on $\mathcal{Z}^2$ satisfying $\min_{\tau \in \{0, 1\}} \{\frac{\tau}{2} + 2\beta(\tau)\} \le 0$. Since $\beta(1) \ge 0$, the term for $\tau = 1$ is at least $1/2 > 0$, so the minimum must be achieved at $\tau = 0$, forcing $\beta(0) = 0$.
- By definition of $\beta(0)$ and stationarity, $Z_0$ and $Z_1$ are independent and identically distributed with some marginal probability measure $P$ on the countable discrete space $\mathcal{Z}$.
- For any score function $s_0 : \mathcal{Z} \to \mathbb{R}$,
  $$\mathbb{P}\{Y_2 \in \widehat{C}_1(X_2)\} = \mathbb{P}\{s_0(Z_1) \le s_0(Z_0)\} = \frac{1}{2} + \frac{1}{2} \sum_{z \in \mathcal{Z}} P(\{z\})^2 > \frac{1}{2} = (1 - \alpha) - \frac{1 - \alpha}{4} b,$$
  because $P$ is a probability measure on a countable discrete space ($\sum_{z \in \mathcal{Z}} P(\{z\}) = 1$), so at least one point $z \in \mathcal{Z}$ satisfies $P(\{z\}) > 0$.

By contrast, on uncountable spaces such as $\mathbb{R}$ equipped with a diffuse (atomless) probability measure, ties occur with probability zero and the zero-slack value $1/2$ can be achieved. Moreover, the proof of Theorem 2 in Appendix A.2 (`main1.tex`, lines 473–515) constructs a uniform random walk over $K$ distinct points of $\mathcal{Z}$, which achieves the upper bound up to $\frac{n(n+1)}{2K}$ rather than $0$ on discrete spaces.

#### Lean Counterexample and Amended Statement

- **Counterexample**: [`Papers.arxiv_2510_02471.infinite_space_zero_slack_counterexample`](Papers/arxiv_2510_02471/LowerBound.lean) proves that on $\mathcal{Z} = \mathbb{N} \times \mathrm{PUnit}$ with $n = 1$, $\alpha = 1/2$, and $b = 0$, every stationary time series $\mathbf{Z}$ satisfying $\min_{\tau \in \{0, 1\}} \{\frac{\tau}{2} + 2\beta(\tau)\} \le 0$ and every score function $s_0 : \mathbb{N} \times \mathrm{PUnit} \to \mathbb{R}$ yield coverage strictly exceeding $(1 - \alpha) - \frac{1 - \alpha}{4} b = 1/2$.
- **Formalized statement**: [`Papers.arxiv_2510_02471.pretrainedConformal_coverage_lowerBound_infinite`](Papers/arxiv_2510_02471/LowerBound.lean) formalizes the infinite-cardinality corollary of Theorem 2 with an arbitrary positive slack $\varepsilon > 0$ (obtained by applying the $K$-point construction with $K \ge 1$ chosen so that $\frac{n(n+1)}{2K} \le \varepsilon$): for every $\varepsilon > 0$, there exist a stationary time series $\mathbf{Z}$ and measurable score function $s_0$ with $\min_{\tau \in \{0, \dots, n\}} \{\frac{\tau}{n+1} + 2\beta(\tau)\} \le b$ and
  $$\mathbb{P}\{Y_{n+1} \in \widehat{C}_n(X_{n+1})\} \le (1 - \alpha) - \frac{1 - \alpha}{4} b + \varepsilon.$$

### 2. Domain-of-Definition Index Bounds for Split Conformal Switching (`main1.tex`, Proposition 3, Lemma 1, and Lemma 2)

#### Source Statements (`arXiv:2510.02471v2`)

In Section 3.4 and Appendix A.7, the paper states:
- **Proposition 3** (`main1.tex`, line 398) and **Lemma 1** (`main1.tex`, line 610): for $\tau_* \ge 0$, $L \le \tau \le n_1 - \tau_*$, and $1 \le k \le n_1 - L + 1 - \tau_*$, $\Psi_{k, \tau}(\mathbf{S}_{\mathrm{split}, \tau_*}) \le \dots$
- **Lemma 2** (`main1.tex`, line 614): for $\tau, \tau_* \ge 0$, $\tau + \tau_* \le n$, and $1 \le k \le n_1 + 1 - \tau_*$, $\mathrm{d}_{\mathrm{TV}}(\Delta^{\mathrm{split}, 0}_{k, \tau, \tau_*}(\mathbf{Z}), \Delta^{\mathrm{split}, 1}_{k, \tau, \tau_*}(\mathbf{Z})) \le \dots$

#### Note

- In **Proposition 3** and **Lemma 1**, the delayed score vector $\mathbf{S}_{\mathrm{split}, \tau_*} = (S_{n_0 + L + \tau_* + 1}, \dots, S_{n+1})$ has length $m = n_1 - L + 1 - \tau_*$. By Definition 1, the block-deletion operators $\Delta^0_{k, \tau}$ and $\Delta^1_{k, \tau}$ on a vector of length $m$ require $\tau \le m - 1 = n_1 - L - \tau_*$. When $L \ge 1$ and $n_1 - L - \tau_* < \tau \le n_1 - \tau_*$, $\tau$ exceeds the valid lag range of $\mathbf{S}_{\mathrm{split}, \tau_*}$. In `SplitConformal.lean`, [`switchCoeff_splitScoresTail_le_betaMixing`](Papers/arxiv_2510_02471/SplitConformal.lean) (Proposition 3) and [`switchCoeff_splitScoresTail_le`](Papers/arxiv_2510_02471/SplitConformal.lean) (Lemma 1) therefore enforce the exact domain-of-definition bound $\tau \le n_1 - L - \tau_*$ (which matches the range $\tau' + \tau_* \le n_1 - 2L$ used in Corollary 2 via $\tau = \tau' + L$).
- In **Lemma 2**, $\Delta^{\mathrm{split}, 0}_{k, \tau, \tau_*}(\mathbf{Z})$ and $\Delta^{\mathrm{split}, 1}_{k, \tau, \tau_*}(\mathbf{Z})$ apply $\Delta^j_{k, \tau}$ to the post-training suffix $(Z_{n_0 + \tau_* + 1}, \dots, Z_{n+1})$ of length $n_1 + 1 - \tau_*$, which requires $\tau < n_1 + 1 - \tau_*$, i.e., $\tau + \tau_* \le n_1$ rather than $\tau + \tau_* \le n$ (when $n_0 > 0$ and $n_1 < \tau + \tau_* \le n$, the post-training suffix has fewer than $\tau + 1$ entries). In `SplitConformal.lean`, [`splitDel_probTvDist_le`](Papers/arxiv_2510_02471/SplitConformal.lean) (Lemma 2) enforces $\tau + \tau_* \le n_1$, which suffices for Proposition 3 since $(\tau - L) + \tau_* \le n_1 - 2L \le n_1$.

## Source & Attribution

- **Title**: *Predictive inference for time series: why is split conformal effective despite temporal dependence?*
- **Author(s)**: Rina Foygel Barber, Ashwin Pananjady
- **Copyright**: Copyright © 2026 Rina Foygel Barber, Ashwin Pananjady (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.02471 (`arXiv:2510.02471v2`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: All formalizable definitions, propositions, theorems, corollaries, lemmas, and moving-average regression examples in `arXiv:2510.02471v2` (`main1.tex` through `\end{document}`) are formalized in `Papers/arxiv-2510.02471/`:
  - Empirical quantiles on `EReal` with boundary conventions at `b ≤ 0` and `b > 1`, order-statistic characterizations, leave-one-out calibration equivalences, and subvector deletion stability (`Quantile.lean`).
  - Block deletion operations $\mathbf{Z}^{(k, \tau, 0)}$ and $\mathbf{Z}^{(k, \tau, 1)}$, switch coefficients $\Psi_{k, \tau}$ and $\bar{\Psi}_\tau$, stationary time series and $\beta$-mixing coefficients $\beta(\tau)$, the $\Psi_{k, \tau}(\mathbf{Z}) \le 2\beta(\tau)$ inequality, and lag-$L$ score switch coefficient bounds (`SwitchCoeff.lean`).
  - Pretrained conformal prediction sets (memoryless and lag-$L$), coverage lower bounds via score switch coefficients, data switch coefficients, and $\beta$-mixing coefficients, exchangeable memoryless specialization, and the coverage upper bound against over-coverage under almost-sure score distinctness (`PretrainedConformal.lean`).
  - Split conformal prediction sets (lag-$L$), post-burn-in calibration score vectors $\mathbf{S}_{\mathrm{split}, \tau_*}$, split conformal coverage lower bounds via switch coefficients and $\beta$-mixing coefficients, and the coupling/deletion lemmas for trained score functions (`SplitConformal.lean`).
  - Matching lower bound for memoryless pretrained conformal coverage on finite and infinite data spaces, together with a Lean counterexample and repaired positive-slack statement for the infinite-cardinality display in Section 3.2 (`LowerBound.lean` and `## Formalization Notes`).
  - Analytical formalization of the moving-average regression process $\mathsf{MA}(t; \mathbf{1})$ with iid standard Gaussian innovations (Section 1.2, Eq. (3); illustrated empirically in Figure 1), including stationarity, vanishing of $\beta(\tau)$ for $\tau \ge t$, coverage lower and upper bounds, almost-sure score distinctness, and intended-domain witnesses for lag-$L$ iid and split conformal prediction (`Examples.lean`).

## Module Structure

- [Papers/arxiv-2510.02471.lean](Papers/arxiv_2510_02471/): Umbrella module re-exporting all six submodules below.
- [Quantile.lean](Papers/arxiv_2510_02471/Quantile.lean): Finite-sample empirical quantiles `finQuantile` on `EReal` and deletion stability inequalities.
- [SwitchCoeff.lean](Papers/arxiv_2510_02471/SwitchCoeff.lean): Total variation distance on probability measures, block deletions (`delZero`, `delOne`), switch coefficients (`switchCoeff`, `avgSwitchCoeff`), `IsStationaryTimeSeries`, `betaMixingCoeff`, and lag-$L$ score bounds.
- [PretrainedConformal.lean](Papers/arxiv_2510_02471/PretrainedConformal.lean): Pretrained conformal prediction sets (`pretrainedConformalSet`, `memorylessConformalSet`) and coverage lower and upper bounds.
- [SplitConformal.lean](Papers/arxiv_2510_02471/SplitConformal.lean): Split conformal prediction sets (`splitConformalSet`), post-burn-in scores (`splitScoresTail`), coupling lemmas, and coverage guarantees.
- [LowerBound.lean](Papers/arxiv_2510_02471/LowerBound.lean): Matching lower bound construction (`pretrainedConformal_coverage_lowerBound_of_emb`) and countably infinite zero-slack counterexample (`infinite_space_zero_slack_counterexample`).
- [Examples.lean](Papers/arxiv_2510_02471/Examples.lean): Moving-average regression process $\mathsf{MA}(t; \mathbf{1})$ (`marLaw`, `marProcess`) and joint intended-domain witnesses.

## Source Correspondence

| Source Reference (`main1.tex`) | Module | Lean Declaration(s) |
|:--- |:--- |:--- |
| Section 1.1, Eq. (1) & footnote 2 (lines 120–124) | `Quantile`, `PretrainedConformal` | `finQuantile`, `memorylessConformalSet` |
| Section 1.2, Eq. (3) (line 141) & Figure 1 | `Examples` | `maNoise`, `MARFactor`, `MARSpace`, `marLaw`, `marProcess`, `absResidualScore`, `isStationaryTimeSeries_marProcess`, `betaMixingCoeff_marProcess_eq_zero`, `marProcess_coverage_lower`, `marProcess_scores_ae_injective`, `marProcess_coverage_upper` |
| Section 1.3, Eqs. (3a)–(3b) (lines 158–161) | `PretrainedConformal` | `pretrainedConformalSet` |
| Section 1.3, Eqs. (4a)–(4b) (lines 165–168) | `SplitConformal` | `splitConformalSet`, `splitScores` |
| Section 2.1, Definition 1 (line 201) | `SwitchCoeff` | `delZeroIdx`, `delOneIdx`, `delZero`, `delOne` |
| Section 2.1, Definition 2 (line 249) | `SwitchCoeff` | `switchCoeff`, `avgSwitchCoeff` |
| Section 2.2, Proposition 1 (line 268) | `SwitchCoeff` | `IsStationaryTimeSeries`, `betaMixingCoeff`, `switchCoeff_le_two_mul_betaMixing` |
| Section 2.3, Proposition 2 (line 291) | `SwitchCoeff` | `lagHistory`, `lagScores`, `switchCoeff_lagScores_le`, `avgSwitchCoeff_lagScores_le` |
| Section 3.1, Theorem 1 (line 311) | `PretrainedConformal` | `pretrainedConformal_coverage_lower` |
| Section 3.1, Corollary 1 (line 322) | `PretrainedConformal` | `pretrainedConformal_coverage_lower_switchCoeff_Z`, `pretrainedConformal_coverage_lower_betaMixing` |
| Section 3.1, iid lag-$L$ & exchangeable remarks (lines 337–338) | `Examples`, `PretrainedConformal` | `pretrainedConformal_coverage_lower_of_betaMixing_zero`, `memorylessConformal_coverage_lower_exchangeable` |
| Section 3.2, Theorem 2 (line 347) | `LowerBound` | `pretrainedConformal_coverage_lowerBound_of_emb`, `pretrainedConformal_coverage_lowerBound_finite`, `pretrainedConformal_coverage_lowerBound_infinite` |
| Section 3.2, infinite-cardinality display (lines 356–359) | `LowerBound` | `infinite_space_zero_slack_counterexample` (see Formalization Notes) |
| Section 3.3, Theorem 3 (line 368) | `PretrainedConformal` | `pretrainedConformal_coverage_upper` |
| Section 3.4, Theorem 4 (line 383) | `SplitConformal` | `splitScoresTail`, `splitConformal_coverage_lower` |
| Section 3.4, Proposition 3 (line 398) | `SplitConformal` | `switchCoeff_splitScoresTail_le_betaMixing` (see Formalization Notes) |
| Section 3.4, Corollary 2 (line 403) | `SplitConformal` | `splitConformal_coverage_lower_betaMixing` |
| Appendix A.7, Lemma 1 (line 610) | `SplitConformal` | `switchCoeff_splitScoresTail_le` (see Formalization Notes) |
| Appendix A.7, Lemma 2 (line 614) | `SplitConformal` | `splitDel_probTvDist_le` (see Formalization Notes) |
