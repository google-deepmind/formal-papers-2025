# Formalization of `arXiv:2503.06783`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**A new look on large deviations and concentration inequalities for the Ewens-Pitman model**  
Bernard Bercu, Stefano Favaro (`arXiv:2503.06783`, submitted 2025-03-09)

## Formalization Notes

This document records three boundary-case discrepancies identified in `main.tex` (*A new look on large deviations and concentration inequalities for the Ewens-Pitman model*, Bernard Bercu and Stefano Favaro, `arXiv:2503.06783`, `2025-03-09`), together with compiling counterexamples on the Chinese restaurant process trajectory space `EPΩ` and the uniform repairs formalized in Lean 4.

### 1. Radius of convergence $R^F(t)$ in Lemma 2.1 (equation (10), line 391)

- **Compiled source statement**: Lemma 2.1 (`main.tex`, lines 388–396) states that for $\alpha \in (0, 1)$, $\theta = 0$, and all $t \in \mathbb{R}$, the radius of convergence of $F(t, z) = \sum_{n=1}^\infty m_n(t) z^{n-1}$ is
  $$R^F(t) = 1 + \left|\frac{e^t - 1}{e^t}\right|^{1/\alpha},$$
  and that the closed-form formula (11) holds for all $|z| < R^F(t)$.
- **Discrepancy**: For every $t \ne 0$, the expression in (10) exceeds $1$. Under $\mathbb{P}_{\alpha,0}$ for any $\alpha \in (0, 1)$ and $t \in \mathbb{R}$, the coefficients satisfy $m_{n+1}(t) \ge (1 - \alpha) e^t / n$, so the power series diverges at every $z \in \mathbb{C}$ with $\|z\| \ge 1$. Moreover, the true radius of convergence is piecewise rather than obtained by flipping `+` to `-` globally in (10):
  - For $t > 0$, the closed-form expression in (11) (line 395) has a denominator zero at
    $$d(t) = 1 - \left(\frac{e^t - 1}{e^t}\right)^{1/\alpha} \in (e^{-t}, 1),$$
    and $m_n(t) \sim \alpha^{-1} d(t)^{-n}$, so the exact radius of convergence is $d(t)$.
  - For $t \le 0$, we have $m_n(t) \le 1$ for all $n \ge 1$ while $m_{n+1}(t) \ge (1 - \alpha) e^t / n$, so the exact radius of convergence is $1$ (governed by the branch point of $(1 - z)^\alpha$ at $z = 1$, whereas $1 - |(e^t - 1)/e^t|^{1/\alpha} = 1 - (e^{-t} - 1)^{1/\alpha} < 1$ for $t < 0$ and becomes negative for $t < -\log 2$).
- **Counterexamples & repair**:
  - `epMGFGeneratingFunction_not_summable_of_one_le_norm` and `erratum_lgf_radius_counterexample` ([`GeneratingFunction.lean`](Papers/arxiv_2503_06783/GeneratingFunction.lean)) prove that $n \mapsto m_{n+1}(t) z^n$ diverges whenever $1 \le \|z\|$, refuting (10) for every $t \ne 0$.
  - `epMGFClosedForm_singularity_denom_eq_zero` ([`GeneratingFunction.lean`](Papers/arxiv_2503_06783/GeneratingFunction.lean)) proves that the denominator $(e^t - 1) - e^t (1 - z_0)^\alpha$ of (11) vanishes at $z_0 = d(t) \in (0, 1)$ for $t > 0$.
  - `epMGFRadius` ([`GeneratingFunction.lean`](Papers/arxiv_2503_06783/GeneratingFunction.lean)) defines the exact piecewise radius ($d(t)$ for $t > 0$ and $1$ for $t \le 0$), and `epMGFGeneratingFunction_summable`, `epMGFGeneratingFunction_not_summable`, and `epMGFGeneratingFunction_summable_iff` ([`SharpExpansion.lean`](Papers/arxiv_2503_06783/SharpExpansion.lean)) establish that $n \mapsto m_{n+1}(t) z^n$ is summable if and only if $\|z\| < \mathrm{epMGFRadius}(\alpha, t)$.
  - `epReducedGF_eq_tsum`, `epMGFGeneratingFunction_eq_closedForm`, and `epMGFGeneratingFunction_pde` ([`GeneratingFunctionPDE.lean`](Papers/arxiv_2503_06783/GeneratingFunctionPDE.lean)) establish the reduced series (22)–(23) (for $t > 0$), the closed-form identity (11), and the first-order linear PDE (13) across the entire open disk $\|z\| < \mathrm{epMGFRadius}(\alpha, t)$.

### 2. Small-$K_n$ boundary in the MGF comparison bounds (equations (39) and (41), lines 670 and 690)

- **Compiled source statement**: In Section 3 (`main.tex`, lines 667–691), the proof notes that $\Gamma(\theta_\alpha + K_n) > \Gamma(K_n)$ for $\theta > 0$ holds when $K_n \ge 2$ and $\Gamma(K_n) > \Gamma(\theta_\alpha + K_n)$ for $-\alpha < \theta < 0$ holds when $K_n \ge 3$, and displays for all $t > 0$:
  $$c_n(\alpha, \theta)\,\mathbb{E}_{\alpha,0}[\exp(t K_n)] \le m_n(t) \le c_n(\alpha, \theta)\bigl(\lfloor \theta_\alpha \rfloor + n\bigr)^{\theta_\alpha}\,\mathbb{E}_{\alpha,0}[\exp(t K_n)] \qquad (\theta > 0),$$
  $$c_n(\alpha, \theta)\,n^{\theta_\alpha}\,\mathbb{E}_{\alpha,0}[\exp(t K_n)] \le m_n(t) \le c_n(\alpha, \theta)\,\mathbb{E}_{\alpha,0}[\exp(t K_n)] \qquad (-\alpha < \theta < 0).$$
- **Discrepancy**: Under the Ewens–Pitman model, $\mathbb{P}_{\alpha,\theta}(K_n = 1) > 0$ for every $n \ge 1$, and at $n = 1$ we have $K_1 = 1$ identically. On the event $\{K_n = 1\}$, the Gamma ratio in (6) equals $\Gamma(\theta_\alpha + 1) / \Gamma(1) = \Gamma(\theta_\alpha + 1)$, which is strictly less than $1$ when $0 < \theta < \alpha$ (since $1 < \theta_\alpha + 1 < 2$) and strictly greater than $1$ when $-\alpha < \theta < 0$ (since $0 < \theta_\alpha + 1 < 1$). Consequently, the unamended lower bound in (39) fails at $n = 1$ when $0 < \theta < \alpha$, and the unamended upper bound in (41) fails at $n = 1$ when $-\alpha < \theta < 0$.
- **Counterexamples & repair**:
  - `erratum_prmgfn0_lower_counterexample` ([`Concentration.lean`](Papers/arxiv_2503_06783/Concentration.lean)) proves $m_1(1) < c_1(\alpha, \theta)\,\mathbb{E}_{\alpha,0}[\exp(K_1)]$ at $\alpha = 1/2$, $\theta = 1/4$, $n = 1$, $t = 1$.
  - `erratum_prmgfn00_upper_counterexample` ([`Concentration.lean`](Papers/arxiv_2503_06783/Concentration.lean)) proves $c_1(\alpha, \theta)\,\mathbb{E}_{\alpha,0}[\exp(K_1)] < m_1(1)$ at $\alpha = 1/2$, $\theta = -1/4$, $n = 1$, $t = 1$.
  - `epMGF_bounds_of_theta_pos` and `epMGF_bounds_of_theta_neg` ([`LargeDeviations.lean`](Papers/arxiv_2503_06783/LargeDeviations.lean)) establish the uniform bounds valid for all $n \ge 1$ and $t \in \mathbb{R}$ by inserting $\min(1, \Gamma(\theta_\alpha + 1))$ in the lower bound for $\theta > 0$ and $\Gamma(\theta_\alpha + 1)$ in the upper bound for $-\alpha < \theta < 0$; since both factors are $n$-independent positive constants, the asymptotic limit (40) (`tendsto_scaled_log_epMGF`) is unchanged.

### 3. Concentration prefactor $P_n(\alpha, \theta)$ for $-\alpha < \theta < 0$ in Theorem 1.2 (equation (4), lines 325–331, 714)

- **Compiled source statement**: Theorem 1.2 (`main.tex`, lines 317–339) states that for $\alpha \in (0, 1)$, $\theta > -\alpha$, $x \in (0, 1)$, and all $n \ge 1$,
  $$\mathbb{P}_{\alpha,\theta}\!\left(\frac{K_n}{n} \ge x\right) \le \frac{P_n(\alpha, \theta) c_n(\alpha, \theta)}{\alpha} \exp\bigl(-n I_\alpha(x)\bigr),$$
  with $P_n(\alpha, \theta) = 1$ whenever $\theta \le 0$.
- **Discrepancy**: For $-\alpha < \theta < 0$, the MGF upper bound (41) requires the factor $\Gamma(\theta_\alpha + 1) > 1$ because $K_n \in \{1, 2\}$ occurs with positive probability. With $P_1(\alpha, \theta) = 1$, at $n = 1$, $\alpha = 1/2$, $\theta = -49/100$, and $x = 1/2$, the left-hand side equals $\mathbb{P}_{\alpha,\theta}(K_1 \ge 1/2) = 1$, whereas $c_1(\alpha, \theta) = \Gamma(1/50)^{-1} < 1/16$ and $I_{1/2}(1/2) > 0$, making the right-hand side strictly less than $1$.
- **Counterexample & repair**:
  - `erratum_tci_neg_theta_counterexample` ([`Concentration.lean`](Papers/arxiv_2503_06783/Concentration.lean)) proves the strict inequality
    $$\frac{1 \cdot c_1(1/2, -49/100)}{1/2} \exp\bigl(-I_{1/2}(1/2)\bigr) < \mathbb{P}_{1/2, -49/100}\!\left(\frac{K_1}{1} \ge \frac{1}{2}\right).$$
  - `epConcentrationPrefactor` and `ep_concentration_inequality` ([`Concentration.lean`](Papers/arxiv_2503_06783/Concentration.lean)) define $P_n(\alpha, \theta) = \Gamma(\theta_\alpha + 1)$ for $-\alpha < \theta < 0$ (retaining $P_n(\alpha, 0) = 1$ and $P_n(\alpha, \theta) = (\lfloor \theta_\alpha \rfloor + n)^{\theta_\alpha}$ for $\theta > 0$) and prove (4) for all $\alpha \in (0, 1)$, $\theta > -\alpha$, $x \in (0, 1)$, and $n \ge 1$.

## Source & Attribution

- **Title**: *A new look on large deviations and concentration inequalities for the Ewens-Pitman model*
- **Author(s)**: Bernard Bercu, Stefano Favaro
- **Copyright**: Copyright © 2025 Bernard Bercu, Stefano Favaro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.06783 (`arXiv:2503.06783v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers all definitions, constructions, lemmas, propositions, theorems, and proof arguments in `main.tex` (`arXiv:2503.06783`).

Three small-$K_n$ and radius-of-convergence statement discrepancies in the compiled preprint are documented with compiling counterexamples on the Chinese restaurant process trajectory space and repaired uniformly on their sharp domains in [Formalization Notes](#formalization-notes).

## Module Map

- [`Papers/arxiv_2503_06783.lean`](Papers/arxiv_2503_06783/): Umbrella module re-exporting all ten submodules in `namespace Papers.arxiv_2503_06783`.
- [`Model.lean`](Papers/arxiv_2503_06783/Model.lean): Projective Chinese restaurant process (`epMeasure`) constructed via Ionescu–Tulcea trajectory measures on finite partitions (`Finpartition (Finset.Icc 1 n)`), block counts $K_n$ (`numBlocks`) and $K_{r,n}$ (`blockSizeCount`), basic partition identities, and exact finite-partition probabilities.
- [`SamplingFormula.lean`](Papers/arxiv_2503_06783/SamplingFormula.lean): Induction on $n$ proving the Ewens–Pitman sampling formula (equation (1)) for the joint distribution of $(K_{1,n}, \ldots, K_{n,n})$ (`ep_sampling_formula_cancelled` for all $\theta > -\alpha$ including $\theta = 0$, and `ep_sampling_formula` for $\theta \ne 0$).
- [`Martingale.lean`](Papers/arxiv_2503_06783/Martingale.lean): Pitman's positive $\mathbb{P}_{\alpha,0}$-martingale $M_n(\alpha, \theta)$ (`epMartingale`), change-of-measure MGF factorization $m_n(t) = c_n(\alpha, \theta) I_n(t)$ (`epMGF_eq_epCn_mul_integral`), global differentiability of $m_n$, CRP differential-difference recurrences (`epMGF_succ_eq_theta_zero`, `epMGF_succ_eq`), and exact mean $\mathbb{E}_{\alpha,0}[K_n]$ (`integral_numBlocks_theta_zero`).
- [`RateFunction.lean`](Papers/arxiv_2503_06783/RateFunction.lean): Contraction factor $d(t)$ (`contractionFactor`), limiting scaled cumulant-generating function $L_\alpha(t)$ (`cumulantLimit`), derivative inversion $L'_\alpha(t_x) = x$ (`existsUnique_deriv_cumulantLimit_eq`), Legendre–Fenchel good rate function $I_\alpha(x)$ (`rateFn`, `ennrealRateFn`, `isGoodRateFunction_ennrealRateFn`), and the one-dimensional Gärtner–Ellis theorem on $[0, 1]$ (`hasLDP_of_cgf_tendsto_cumulantLimit`).
- [`MittagLefflerBranchCut.lean`](Papers/arxiv_2503_06783/MittagLefflerBranchCut.lean): Branch-cut spectral kernel $G_\alpha(x, y)$ (`mlBranchKernel`), positive-axis branch-cut integral representation of the one-parameter Mittag-Leffler function $E_\alpha(z) = \frac{1}{\alpha}\exp(z^{1/\alpha}) - \int_0^\infty G_\alpha(x, z)\,dx$ (`mittagLefflerOne_pos_eq_sub_integral`), and pointwise and half-line integral upper bounds (`mlBranchKernel_le`, `integral_mlBranchKernel_le`).
- [`GeneratingFunction.lean`](Papers/arxiv_2503_06783/GeneratingFunction.lean): Generating series $F(t, z) = \sum_{n=1}^\infty m_n(t) z^{n-1}$ (`epMGFGeneratingFunction`), exact piecewise radius of convergence (`epMGFRadius`), refutation of equation (10) (`erratum_lgf_radius_counterexample`), boundary conditions (`epMGFGeneratingFunction_zero_arg`, `epMGFGeneratingFunction_zero_param`), reduced generating function $\mathcal{F}(t, z)$ (`epReducedGF`), rising-factorial/Gamma series for $m_n(t)$ at $\theta = 0$ (`epMGF_theta_zero_series`) and general $\theta > -\alpha$ (`epMGF_series_theta`), and Prabhakar three-parameter Mittag-Leffler integral representation (`epMGF_eq_integral_prabhakar`).
- [`GeneratingFunctionPDE.lean`](Papers/arxiv_2503_06783/GeneratingFunctionPDE.lean): Power-series expansion of the reduced generating function (`epReducedGF_eq_tsum`), closed-form solution (`epMGFGeneratingFunction_eq_closedForm`, Lemma 2.1, equation (11)), and first-order linear PDE (`epMGFGeneratingFunction_pde`, equation (13)) across the full open disk $\|z\| < \mathrm{epMGFRadius}(\alpha, t)$.
- [`SharpExpansion.lean`](Papers/arxiv_2503_06783/SharpExpansion.lean): One-parameter Mittag-Leffler integral formula (`epMGF_theta_zero_eq_integral_mittagLefflerOne`), sharp expansion $m_n(t) = \frac{1}{\alpha} d(t)^{-n} - R_n(t)$ at $\theta = 0$ (`epMGF_theta_zero_eq_sub_rest`), remainder upper bound via Wendel's inequality (`epMGFRest_le`), two-sided non-asymptotic MGF bounds (`epMGF_theta_zero_lt_upper`, `epMGF_theta_zero_gt_lower`), and exact summability equivalence on $\|z\| < \mathrm{epMGFRadius}(\alpha, t)$ (`epMGFGeneratingFunction_summable`, `epMGFGeneratingFunction_not_summable`, `epMGFGeneratingFunction_summable_iff`).
- [`LargeDeviations.lean`](Papers/arxiv_2503_06783/LargeDeviations.lean): Growth rate $\lim_{n \to \infty} n^{-\alpha}\mathbb{E}_{\alpha,0}[K_n] = (\alpha \Gamma(\alpha))^{-1}$ (`tendsto_expected_numBlocks_theta_zero_div_rpow`), Jensen bound for $t \le 0$ (`jensen_log_epMGF_le`), Gamma-ratio MGF comparison bounds for $\theta > 0$ (`epMGF_bounds_of_theta_pos`) and $-\alpha < \theta < 0$ (`epMGF_bounds_of_theta_neg`), convergence $\lim_{n \to \infty} n^{-1} \log m_n(t) = L_\alpha(t)$ (`tendsto_scaled_log_epMGF`), and the Feng–Hoppe large deviation principle (`feng_hoppe_ldp`).
- [`Concentration.lean`](Papers/arxiv_2503_06783/Concentration.lean): Exponential Markov bound (`epMeasure_blockRatio_ge_le_exp_mul_epMGF`), concentration inequality at $\theta = 0$ (`epMeasure_blockRatio_ge_le_of_theta_zero`), general-$\theta$ concentration inequality (`ep_concentration_inequality`), and genuine-carrier counterexamples (`erratum_prmgfn0_lower_counterexample`, `erratum_prmgfn00_upper_counterexample`, `erratum_tci_neg_theta_counterexample`).

## Source-to-Lean Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Section 1, equation (1) (line 269) | `ep_sampling_formula_cancelled`, `ep_sampling_formula` |
| Section 1.1, Theorem 1.1, equations (2)–(3) (lines 288–307) | `cumulantLimit`, `rateFn`, `ennrealRateFn`, `isGoodRateFunction_ennrealRateFn`, `tendsto_scaled_log_epMGF`, `feng_hoppe_ldp` |
| Section 1.2, Theorem 1.2, equations (4)–(5) (lines 317–339) | `epConcentrationPrefactor`, `epCn`, `epConcentrationPrefactor_mul_epCn_zero`, `ep_concentration_inequality` |
| Section 2, equations (6)–(7) (lines 357–372) | `epAn`, `epMartingale`, `martingale_epMartingale`, `integral_epMartingale_eq_one`, `epMGF_eq_epCn_mul_integral` |
| Section 2.1, equation (12) (line 411) | `epMGF_succ_eq_theta_zero`, `epMGF_succ_eq` |
| Section 2.1, Lemma 2.1, equations (10)–(14) (lines 388–430) | `epMGFGeneratingFunction`, `epMGFClosedForm`, `epMGFRadius`, `epMGFGeneratingFunction_summable`, `epMGFGeneratingFunction_not_summable`, `epMGFGeneratingFunction_summable_iff`, `epMGFGeneratingFunction_not_summable_of_one_le_norm`, `erratum_lgf_radius_counterexample`, `epMGFClosedForm_singularity_denom_eq_zero`, `epMGFGeneratingFunction_eq_closedForm`, `epMGFGeneratingFunction_pde`, `epMGFGeneratingFunction_zero_arg`, `epMGFGeneratingFunction_zero_param` |
| Section 2.1, equations (8), (22)–(23) (lines 379, 486, 506) | `epReducedGF`, `epReducedGFCoeff`, `epReducedGF_eq_tsum`, `epMGF_theta_zero_series` |
| Section 2.1, Lemma 2.2, equations (24)–(30) (lines 525–570) | `mlBranchKernel`, `epMGFRest`, `epMGF_theta_zero_eq_integral_mittagLefflerOne`, `mittagLefflerOne_pos_eq_sub_integral`, `epMGF_theta_zero_eq_sub_rest` |
| Section 2.2, equations (31)–(32) (lines 578, 587) | `epMGF_series_theta`, `epMGF_eq_integral_prabhakar` |
| Section 3, equations (33)–(38) (lines 607–653) | `jensen_log_epMGF_le`, `tendsto_expected_numBlocks_theta_zero_div_rpow`, `mlBranchKernel_le`, `integral_mlBranchKernel_le`, `epMGFRest_le`, `epMGF_theta_zero_lt_upper`, `epMGF_theta_zero_gt_lower`, `tendsto_scaled_log_epMGF_theta_zero` |
| Section 3, equations (39)–(41) (lines 669–690) | `epMGF_bounds_of_theta_pos`, `tendsto_scaled_log_epCn`, `epMGF_bounds_of_theta_neg`, `tendsto_scaled_log_epMGF` |
| Section 4, equations (42)–(43) (lines 702–713) | `epMeasure_blockRatio_ge_le_exp_mul_epMGF`, `epMeasure_blockRatio_ge_le_of_theta_zero_of_pos`, `epMeasure_blockRatio_ge_le_of_theta_zero` |
