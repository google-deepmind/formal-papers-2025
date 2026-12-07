# Analysis of Discrete Stochastic Population Models with Normal Distribution

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Inflection-Point Ordering in the Proof of Theorem 2 (`nomal4-18.tex`, Section 3, line 247, `arXiv:2504.14296v1`)

- **Source location**: `nomal4-18.tex` (`arXiv:2504.14296v1`), Section 3, final sentence of the proof of Theorem 2 (line 247):
  > We can see that these points follow this order: $r_1 < r_- < r_i < r_2 < r_+ < r_3$.
- **Note**: The statement of Theorem 2 (`nomal4-18.tex`, lines 206–213) is valid as written and is formalized without additional hypotheses (`Papers.arxiv_2504_14296.exists_neg_and_two_pos_roots_growthCubic`, `Papers.arxiv_2504_14296.ncard_pos_roots_growthCubic_eq_two`, `Papers.arxiv_2504_14296.countP_pos_roots_growthCubicPoly_eq_two`), yielding three distinct real roots $r_1 < 0 < r_2 < r_+ < r_3$ with $r_1 < r_- < r_2$ and $r_- < r_i < r_+$. However, the relative order between the inflection point $r_i = \frac{v \alpha \mu}{3 a}$ and the smaller positive root $r_2 \in (0, r_+)$ is not fixed by the hypotheses $v > 0$, $\beta > 0$, $\alpha > 0$, $0 < \mu < 1$, $\Delta > 0$, and $p(r_+) < 0$ alone. Because $p$ is strictly decreasing on $[r_-, r_+]$ and $r_i \in (r_-, r_+)$, one has $r_i < r_2$ if and only if $p(r_i) > 0$.
- **Counterexample**: At the rational parameters
  $$v = \frac{3}{2}, \qquad \beta = \frac{1}{2}, \qquad \alpha = 2, \qquad \mu = \frac{1}{20},$$
  every hypothesis of Theorem 2 holds ($v > 1 > 0$, $\beta > 0$, $\alpha > 0$, $0 < \mu < 1$, $\Delta > 0$, and $p(r_+) < 0$), yet $p(r_i) < 0$ and therefore $0 < r_- < r_2 < r_i < r_+ < r_3$ (`Papers.arxiv_2504_14296.counterexample_inflection_order` in `Papers/arxiv_2504_14296/GrowthRateCubic.lean`).
- **Amended characterization**:
  - `Papers.arxiv_2504_14296.inflection_lt_root_iff_growthCubic_inflection_pos` proves the exact equivalence $r_i < r_2 \iff 0 < p(r_i)$ under the hypotheses of Theorem 2.
  - `Papers.arxiv_2504_14296.exists_two_feasible_roots_growthCubic` proves that in the variance-feasible regime $v > 1$ and $\frac{\alpha}{1 - \mu} < r_+$ (where both positive roots correspond to positive Gaussian variance $\sigma^2 = \mu - \mu^2 - \frac{\alpha \mu}{r} > 0$), the strict ordering $r_i < \frac{\alpha}{1 - \mu} < r_2 < r_+ < r_3$ holds unconditionally.

### 2. Positive Gaussian Variance Threshold for Admissible Stochastic Growth Rates (`nomal4-18.tex`, Sections 3–5, lines 272, 276–279, 368, `arXiv:2504.14296v1`)

- **Source location**: `nomal4-18.tex` (`arXiv:2504.14296v1`), Section 3 (line 272, Figure 1 parameters $\mu = 0.05$, $v = 1.5$, $\beta = 1.2$, $\alpha = 2.0$), Section 4 (lines 276–279), and Section 5 (line 368).
- **Note**: Theorem 2 characterizes when the cubic polynomial $p(r) = 0$ has two positive real roots $0 < r_2 < r_3$. For a positive root $r > 0$ of $p(r) = 0$ to realize the stochastic logistic model with a non-degenerate normal distribution $X_t \sim \mathcal{N}(\mu, \sigma^2)$ ($\sigma^2 > 0$), the eliminated variance identity $\sigma^2 = \mu - \mu^2 - \frac{\alpha \mu}{r}$ from Equation (7) (line 95) additionally requires $r > \frac{\alpha}{1 - \mu}$ (`Papers.arxiv_2504_14296.sub_sq_sub_div_pos`), and Cauchy–Schwarz for $\mathbb{E}[\epsilon_t] = 1$, $\mathbb{E}[\epsilon_t^2] = v$ requires $v \ge 1$.
- **Counterexample**: At the Figure 1 parameters $\mu = \frac{1}{20}$, $v = \frac{3}{2}$, $\beta = \frac{6}{5}$, $\alpha = 2$, both conditions of Theorem 2 hold ($\Delta > 0$ and $p(r_+) < 0$) so $p(r) = 0$ has two positive roots, yet $r_+ < \frac{\alpha}{1 - \mu} = \frac{40}{19}$ (`Papers.arxiv_2504_14296.growthCubic_benchmark_two_pos_roots`) and hence $p(r) > 0$ for all $r \ge \frac{\alpha}{1 - \mu}$ (`Papers.arxiv_2504_14296.feasible_roots_growthCubic_eq_empty_of_critPlus_le_div_one_sub`), so neither positive root yields $\sigma^2 > 0$.
- **Amended characterization**: Using the threshold evaluation $p\!\left(\frac{\alpha}{1 - \mu}\right) = \frac{(v - 1)\alpha^3 \mu^2}{1 - \mu}$ (`Papers.arxiv_2504_14296.growthCubic_eval_div_one_sub`), whenever $v > 1$, $\Delta > 0$, $p(r_+) < 0$, and $\frac{\alpha}{1 - \mu} < r_+$ (satisfied, e.g., at the Section 4.3 parameters $v = \frac{6}{5}$, $\alpha = \frac{1}{2}$, $\beta = 1$, $\mu = \frac{1}{10}$ in `Papers.arxiv_2504_14296.growthCubic_benchmark_two_feasible_roots`), both positive roots satisfy $\frac{\alpha}{1 - \mu} < r_2 < r_+ < r_3$ (`Papers.arxiv_2504_14296.exists_two_feasible_roots_growthCubic`) and each is realized by an explicit Gaussian state $X_t \sim \mathcal{N}(\mu, \sigma^2)$ ($\sigma^2 > 0$) and independent nonnegative perturbation $\epsilon_t$ on $\mathbb{R} \times \mathbb{R}$ (`Papers.arxiv_2504_14296.exists_two_stochasticLogisticStep_branches`).

## Source & Attribution

- **Title**: Analysis of Discrete Stochastic Population Models with Normal Distribution
- **Author**: Haiyan Wang (School of Mathematical and Natural Sciences, Arizona State University)
- **Copyright**: Copyright © 2025 Haiyan Wang, retained under the source license below.
- **Source**: https://arxiv.org/abs/2504.14296 (`arXiv:2504.14296v1`, 19 April 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical URL https://creativecommons.org/licenses/by/4.0/, legal code https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original preprint is licensed without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv-2504.14296/`, `Papers/arxiv-2504.14296.lean`, and `Papers/arxiv-2504.14296/README.md` constitute an AI-generated mathematical formalization adapted from `arXiv:2504.14296v1`. No endorsement by, or affiliation with, the original author or copyright holder is implied.

## Mathematical Scope

This directory formalizes `arXiv:2504.14296v1` in Lean 4 using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero external or custom axioms.

The preprint investigates the one-step discrete stochastic logistic difference equation

$$X_{t+1} = r X_t (1 - X_t) \epsilon_t$$

on a probability space $(\Omega, \mathcal{F}, P)$, where $X_t \sim \mathcal{N}(\mu, \sigma^2)$ ($0 < \mu < 1$, $\sigma^2 > 0$) models population size, $\epsilon_t$ is an independent nonnegative random perturbation with $\mathbb{E}[\epsilon_t] = 1$ and $\mathbb{E}[\epsilon_t^2] = v > 0$, and $r > 0$ is the uniform structural growth rate. Imposing one-step expectation and variance scaling

$$\mathbb{E}[X_{t+1}] = \alpha \mathbb{E}[X_t], \qquad \mathrm{Var}[X_{t+1}] = \beta \mathrm{Var}[X_t] \qquad (\alpha > 0, \; \beta > 0)$$

eliminates $\sigma^2$ via $\sigma^2 = \mu - \mu^2 - \alpha \mu / r$ and characterizes $r$ as a positive solution of the cubic polynomial equation

$$p(r) = v (-2 \mu^4 + 4 \mu^3 - 3 \mu^2 + \mu) r^3 - v \alpha \mu r^2 + \bigl[ 3 v \alpha^2 \mu^2 + \beta \mu (\mu - 1) - \alpha^2 \mu^2 \bigr] r + \beta \alpha \mu = 0.$$

Every mathematical definition, derivation step, theorem, appendix identity, and illustrative parameter regime in the compiled preprint is formalized:

1. **Gaussian raw and nonlinear logistic moments** (`GaussianMoments.lean`): explicit Gaussian density formula, affine standardization $X = \mu + \sigma Z$, binomial raw-moment expansion, vanishing odd moments and Gamma/factorial formulas $\mathbb{E}[Z^{2n}] = \frac{(2n)!}{2^n n!}$ for the standard normal law, the first four raw moments of $\mathcal{N}(\mu, \sigma^2)$, and the first two moments and $L^2$-integrability of $X(1 - X)$.
2. **Stochastic logistic step, Theorem 1, and constructive realization** (`StochasticLogisticModel.lean`): measure-theoretic definition of `stochasticLogisticStep`, expectation and second-moment factorization under `IndepFun`, elimination of $\sigma^2$, Theorem 1 (`cubic_eq_zero_of_stochasticLogisticStep` and `pos_and_cubic_eq_zero_of_stochasticLogisticStep`), and the converse constructive realization (`exists_stochasticLogisticStep_of_cubic_eq_zero`) on $\mathbb{R} \times \mathbb{R}$ for every root $r > \alpha / (1 - \mu)$ when $v \ge 1$.
3. **Cubic root structure, Theorem 2, feasibility, and parameter benchmarks** (`GrowthRateCubic.lean`): positivity of $g(\mu) = -2\mu^3 + 4\mu^2 - 3\mu + 1$ via $g'(\mu) = -6\mu^2 + 8\mu - 3 < 0$, critical points $r_\pm$, inflection point $r_i$, strict concavity/convexity and piecewise monotonicity of $p$, Theorem 2 (`exists_neg_and_two_pos_roots_growthCubic`, `ncard_pos_roots_growthCubic_eq_two`, `countP_pos_roots_growthCubicPoly_eq_two`), the complementary regime $p(r_+) > 0$ with zero positive roots, the variance-positivity threshold identity $p(\alpha / (1 - \mu)) = \frac{(v - 1)\alpha^3 \mu^2}{1 - \mu}$, two-branch feasibility (`exists_two_feasible_roots_growthCubic`), and rational parameter benchmarks matching Figures 1, 2, 4, and 5.
4. **End-to-end two-branch realization** (`Papers/arxiv-2504.14296.lean`): combines Theorem 2's feasible root criterion with the constructive probability-space realization to produce two distinct uniform structural growth rates $\alpha / (1 - \mu) < r_2 < r_+ < r_3$, each realized by an explicit Gaussian state and independent nonnegative perturbation (`exists_two_stochasticLogisticStep_branches`).

## Section-to-Module Mapping

| Source Section (`nomal4-18.tex`, `arXiv:2504.14296v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1: Introduction (Equation (1), ll. 38–46) | `Papers/arxiv_2504_14296/StochasticLogisticModel.lean` | `Papers.arxiv_2504_14296.stochasticLogisticStep`, `stochasticLogisticStep_apply` |
| Section 2: Mathematical formulation (Theorem 1, Equations (2)–(16), ll. 51–186) | `Papers/arxiv_2504_14296/StochasticLogisticModel.lean`, `Papers/arxiv_2504_14296/Umbrella.lean` | `Papers.arxiv_2504_14296.integral_stochasticLogisticStep`, `var_eq_of_expectation_cond`, `threshold_lt_of_expectation_cond`, `integral_sq_stochasticLogisticStep`, `parameter_relation_of_stochasticLogisticStep`, `cubic_eq_zero_of_stochasticLogisticStep`, `pos_and_cubic_eq_zero_of_stochasticLogisticStep`, `exists_stochasticLogisticStep_of_cubic_eq_zero`, `growthCubic_eq_zero_of_stochasticLogisticStep` |
| Section 3: Conditions for two positive solutions (Theorem 2, Equation (19), Figures 1–2, ll. 191–273) | `Papers/arxiv_2504_14296/GrowthRateCubic.lean` | `Papers.arxiv_2504_14296.growthCubicAux`, `growthCubicPoly`, `growthCubic`, `growthCubicDerivDisc`, `growthCubicCritMinus`, `growthCubicCritPlus`, `growthCubicInflection`, `exists_neg_and_two_pos_roots_growthCubic`, `ncard_pos_roots_growthCubic_eq_two`, `pos_roots_growthCubic_eq_empty_of_critPlus_pos`, `inflection_lt_root_iff_growthCubic_inflection_pos`, `counterexample_inflection_order`, `growthCubic_benchmark_two_pos_roots`, `growthCubic_benchmark_no_pos_roots` |
| Section 4: Biological Interpretation (Figures 3–5, ll. 274–362) | `Papers/arxiv_2504_14296/GrowthRateCubic.lean`, `Papers/arxiv_2504_14296/Umbrella.lean` | `Papers.arxiv_2504_14296.growthCubic_eval_div_one_sub`, `inflection_lt_div_one_sub`, `exists_two_feasible_roots_growthCubic`, `ncard_feasible_roots_growthCubic_eq_two`, `feasible_roots_growthCubic_eq_empty_of_critPlus_le_div_one_sub`, `growthCubic_benchmark_two_feasible_roots`, `exists_two_stochasticLogisticStep_branches` |
| Section 5: Discussion (ll. 363–374) | Narrative synthesis of Sections 2–4 | Covered by the declarations of Sections 2–4 above |
| Section 6: Appendix: Moments formula (Equation (28), ll. 377–456) | `Papers/arxiv_2504_14296/GaussianMoments.lean` | `Papers.arxiv_2504_14296.gaussianPDFReal_eq_exp_div_sqrt`, `integral_pow_gaussianReal_eq_sum_std`, `integral_pow_odd_stdGaussianReal`, `integral_pow_even_stdGaussianReal_eq_gamma`, `integral_pow_even_stdGaussianReal`, `integral_pow_one_gaussianReal`–`integral_pow_four_gaussianReal`, `HasLaw.integral_mul_one_sub_of_gaussianReal`, `HasLaw.integral_sq_mul_one_sub_of_gaussianReal` |
