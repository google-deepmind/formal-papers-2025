# Moment Inequalities for Suprema of Gaussian Random Processes (`arXiv:2504.12478v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

* **Author:** Simona Diaconu
* **Title:** *Moment Inequalities for Suprema of Gaussian Random Processes*
* **arXiv:** [`arXiv:2504.12478v2`](https://arxiv.org/abs/2504.12478) (20 May 2025, `math.PR`)
* **Lean Namespace:** `Papers.arxiv_2504_12478`
* **Scope & Axioms:** Complete formalization of all definitions, lemmas, propositions, theorems, and corollaries of the paper, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following discrepancies appear in the compiled LaTeX source (`main.tex`, `arXiv:2504.12478v2`, 20 May 2025):

1. **Reversed cross-row inequality in Gordon's minimax inequality (Section 1, (Gor), line 68)**
   * **Compiled source statement:** Line 68 states that if $\mathbb{E}[X_{ut}^2] = \mathbb{E}[Y_{ut}^2]$, $\mathbb{E}[(X_{ut} - X_{us})^2] \le \mathbb{E}[(Y_{ut} - Y_{us})^2]$ for $t, s \in T$, and
     $$\mathbb{E}[(X_{ut} - X_{vs})^2] \le \mathbb{E}[(Y_{ut} - Y_{vs})^2] \quad \text{for } u \ne v,$$
     then $\mathbb{P}(\inf_{u \in U} \sup_{t \in T} X_{ut} \ge \tau) \le \mathbb{P}(\inf_{u \in U} \sup_{t \in T} Y_{ut} \ge \tau)$ for all $\tau \ge 0$.
   * **Discrepancy:** For distinct rows $u \ne v$, Gordon's minimax inequality requires the reverse inequality $\mathbb{E}[(X_{ut} - X_{vs})^2] \ge \mathbb{E}[(Y_{ut} - Y_{vs})^2]$. With the printed $\le$ direction, taking $U = \{0, 1\}$, $T = \{0\}$, $X_{0,0} = X_{1,0} = Z \sim N(0, 1)$, and $Y_{0,0}, Y_{1,0}$ i.i.d. $N(0, 1)$ satisfies $\mathbb{E}[X_{ut}^2] = \mathbb{E}[Y_{ut}^2] = 1$, same-row increments $0 \le 0$, and cross-row increments $0 \le 2$, yet at $\tau = 0$,
     $$\mathbb{P}(\min_u \max_t Y_{ut} \ge 0) = \frac{1}{4} < \frac{1}{2} = \mathbb{P}(\min_u \max_t X_{ut} \ge 0).$$
   * **Lean counterexample & amended statement:**
     * Counterexample: `Papers.arxiv_2504_12478.gordon_reversed_cross_row_counterexample` in `Papers/arxiv_2504_12478/Counterexamples.lean`.
     * Amended theorems: `Papers.arxiv_2504_12478.gordon_minimax_prob_le` and `Papers.arxiv_2504_12478.gordon_minimax_prob_lt` in `Papers/arxiv_2504_12478/ClassicalInequalities.lean`.

2. **Missing logarithm in Sudakov's minoration remark (Section 1, line 74)**
   * **Compiled source statement:** Line 74 states Sudakov's minoration lower bound for a centered Gaussian process $(X_t)_{t \in T}$ and $\epsilon > 0$ as
     $$\mathbb{E}\!\left[\sup_{t \in T} X_t\right] \ge c\epsilon \sqrt{\mathcal{N}(T, d, \epsilon)}.$$
   * **Discrepancy:** The covering number inside the square root requires a logarithm, i.e., $c\epsilon \sqrt{\log \mathcal{N}(T, d, \epsilon)}$. For $N$ i.i.d. standard Gaussian variables $X_0, \dots, X_{N-1} \sim N(0, 1)$ at $\epsilon = 1$, $\mathcal{N}(T, d, 1) = N$, while $\mathbb{E}[\max_{i < N} X_i]$ grows like $\sqrt{2 \log N} = o(\sqrt{N})$. Even for $N = 2$ with $c = 1, \epsilon = 1$,
     $$\mathbb{E}[\max(X_0, X_1)] = \frac{1}{2}\mathbb{E}[|X_0 - X_1|] \le \frac{\sqrt{2}}{2} < \sqrt{2} = c\epsilon\sqrt{2}.$$
   * **Lean counterexample & amended statement:**
     * Counterexample: `Papers.arxiv_2504_12478.sudakov_minoration_without_log_counterexample` in `Papers/arxiv_2504_12478/Counterexamples.lean`.
     * Amended theorem: `Papers.arxiv_2504_12478.sudakov_minoration_inequality` in `Papers/arxiv_2504_12478/ClassicalInequalities.lean`.

3. **Regularity condition for differentiating under the integral in Lemma 1 (Section 1, (GI), lines 85–93; Subsection 2.1, (2.5), lines 200–203)**
   * **Compiled source statement:** Lemma 1 (Section 1, (GI), lines 85–93) asserts that $\frac{d}{du}\mathbb{E}[f(Z(u))]$ can be evaluated by differentiating under the expectation on $(0, 1)$, and Subsection 2.1 ((2.5), lines 200–203) applies the mean value theorem on $[0, 1]$, assuming only that $f$ is twice differentiable with finite expectations $\mathbb{E}[f(Z(u))]$, $\mathbb{E}[\partial_i f(Z(u))]$, and $\mathbb{E}[\partial_{ij} f(Z(u))]$.
   * **Discrepancy:** Pointwise finiteness of expectations at each $u \in (0, 1)$ does not by itself justify exchanging $\frac{d}{du}$ and $\mathbb{E}$ without a locally uniform integrable domination bound on the partial derivatives of $f$ along $Z(u) = \sqrt{u}\,X + \sqrt{1-u}\,Y$ (nor does $\frac{d}{du}$ exist as a two-sided derivative at the endpoints $u \in \{0, 1\}$, where $\sqrt{u}$ and $\sqrt{1-u}$ have infinite slope and one-sided `derivWithin` on $[0, 1]$ is needed).
   * **Amended statement:** `Papers.arxiv_2504_12478.hasDerivAt_integral_gaussianInterp`, `Papers.arxiv_2504_12478.hasDerivWithinAt_integral_gaussianInterp_Icc`, and `Papers.arxiv_2504_12478.exists_mem_Ioo_integral_sub_eq_gaussianInterp` in `Papers/arxiv_2504_12478/GaussianInterpolation.lean` assume $f \in C^2(\mathbb{R}^d)$ together with polynomial growth of its second partial derivatives (which implies locally uniform integrable domination along $Z(u)$ and one-sided differentiability on $[0, 1]$), and `Papers.arxiv_2504_12478.exists_partialDeriv2_smoothMaxPow_growth` in `Papers/arxiv_2504_12478/SmoothMaxApprox.lean` verifies this polynomial growth condition for the smooth maximum approximations `smoothMaxPow`.

4. **Index typo in the covariance expansion in Subsection 2.1 (Part III, lines 264–274)**
   * **Compiled source statement:** In Subsection 2.1 (Part III, lines 264, 266, 268, 269, and 274), the intermediate sum writes $(\Delta_{ii} + \Delta_{ij}) \cdot |x_i|^{p-1} \cdot |x_j|^{p-1}$ in place of $(\Delta_{ii} + \Delta_{jj}) \cdot |x_i|^{p-1} \cdot |x_j|^{p-1}$ before factoring on line 270 as $|x_i|^{p-2} \cdot |x_j|^{p-2} \cdot (|x_i| - |x_j|) \cdot (\Delta_{ii}|x_j| - \Delta_{jj}|x_i|)$.
   * **Discrepancy:** The coefficient of $|x_i|^{p-1}|x_j|^{p-1}$ in lines 264–274 has a typographical subscript $\Delta_{ij}$ in place of $\Delta_{jj}$; the algebraic factorization on line 270 and the bound on lines 275–276 use the intended coefficient $\Delta_{ii} + \Delta_{jj}$ (arising from $2|\Delta_{ij}| \le \Delta_{ii} + \Delta_{jj}$ in (2.7)).
   * **Formalized identity:** `Papers.arxiv_2504_12478.moment_sup_abs_le_of_nondeg_indep` in `Papers/arxiv_2504_12478/SmoothMaxApprox.lean`.

## Source & Attribution

> Adapted (AI-generated Lean 4 formalization) from: Simona Diaconu, *"Moment Inequalities for Suprema of Gaussian Random Processes"*, `arXiv:2504.12478`, https://arxiv.org/abs/2504.12478.
> Original paper copyright © 2025 the author(s), licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.

## Overview of Formalized Results

The paper generalizes the Sudakov–Fernique comparison inequality to arbitrary real moments $m \ge 1$ of the absolute maximum $\max_{t \in T} |X_t|$ of centered Gaussian processes:

1. **Theorem 1 (Section 1, (1.1), & Subsection 2.1):** If $(X_t)_{t \in T}$ and $(Y_t)_{t \in T}$ are centered Gaussian processes satisfying
   $$2\,|\mathbb{E}[X_s X_t] - \mathbb{E}[Y_s Y_t]| \le \mathbb{E}[Y_s^2] - \mathbb{E}[X_s^2] + \mathbb{E}[Y_t^2] - \mathbb{E}[X_t^2] \quad \forall s, t \in T,$$
   then for every $m \ge 1$,
   $$\mathbb{E}\!\left[\left(\sup_{t \in T} |X_t|\right)^m\right] \le \mathbb{E}\!\left[\left(\sup_{t \in T} |Y_t|\right)^m\right].$$
   The proof proceeds via Gaussian interpolation $Z(u) = \sqrt{u}\,X + \sqrt{1-u}\,Y$ (Lemma 1, (GI), Section 1), smooth $\ell^p$ maximum approximations, interpolated correlation bounds (Lemma 2, Subsection 2.2), bivariate Gaussian moment estimates (Lemma 3, Subsection 2.2), and an isotropic perturbation limit $\varepsilon_n \to 0$ handling degenerate covariances (Subsection 2.1).

2. **Section 2:**
   * **Equation (2.1):** Reformulation of the increment domination $\mathbb{E}[(X_i - X_j)^2] \le \mathbb{E}[(Y_i - Y_j)^2]$ as $2(\Sigma^Y_{ij} - \Sigma^X_{ij}) \le \Sigma^Y_{ii} - \Sigma^X_{ii} + \Sigma^Y_{jj} - \Sigma^X_{jj}$.
   * **Corollary (Section 2):** Under $\mathbb{E}[(X_i - X_j)^2] \le \mathbb{E}[(Y_i - Y_j)^2]$ for all $i, j$ and $m \ge 1$,
     $$\mathbb{E}\!\left[\left(\max_i |X_i|\right)^m\right] \le 2^{m-1}\left(\sigma^m\,\mathbb{E}[|g|^m] + \mathbb{E}\!\left[\left(\max_i |Y_i|\right)^m\right]\right), \qquad \sigma = \max_i \sqrt{\mathbb{E}[X_i^2] + \mathbb{E}[Y_i^2]},\ g \sim N(0, 1).$$
   * **Remark (Section 2):** Lower bound $(\max_i \sqrt{\mathbb{E}[Y_i^2]})^m\,\mathbb{E}[|g|^m] \le \mathbb{E}[(\max_i |Y_i|)^m]$ and the simplified bound $\mathbb{E}[(\max_i |X_i|)^m] \le 2^{m-1}(2^{m/2} + 1)\,\mathbb{E}[(\max_i |Y_i|)^m]$ when $\max_i \mathbb{E}[X_i^2] \le \max_i \mathbb{E}[Y_i^2]$.

3. **Classical Comparison Inequalities (Section 1):** Formalization of Gordon's minimax inequality (Gor), Slepian's lemma (Sle), the Sudakov–Fernique inequality (Sud-Fer), and Sudakov's minoration inequality.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations (`Papers.arxiv_2504_12478`) |
| --- | --- | --- |
| Umbrella export | `Papers/arxiv_2504_12478.lean` | Re-exports all modules below |
| Section 1 ((Gor), (Sle), (Sud-Fer), Sudakov minoration) | `Papers/arxiv_2504_12478/ClassicalInequalities.lean` | `gordon_minimax_prob_le`, `gordon_minimax_prob_lt`, `slepian_prob_forall_le`, `slepian_prob_max_lt`, `slepian_prob_max_gt`, `sudakov_fernique_expectation_max_le`, `sudakov_minoration_inequality` |
| Section 1 (Theorem 1, (1.1)), Section 2 ((2.1), Corollary, Remark) | `Papers/arxiv_2504_12478/MomentInequalities.lean` | `moment_sup_abs_le_of_cov_le`, `moment_sup_abs_process_le_of_cov_le`, `sSup_finset_moment_sup_abs_le_of_cov_le`, `sq_sub_integral_le_iff_cov_le`, `moment_sup_abs_le_of_sq_sub_le`, `stdGaussian_abs_moment_mul_le_moment_sup_abs`, `moment_sup_abs_le_two_pow_mul_of_var_le` |
| Section 1, Lemma 1 ((GI), Stein's identity, (1.2)) | `Papers/arxiv_2504_12478/GaussianInterpolation.lean` | `integral_deriv_eq_integral_mul_of_hasLaw_stdNormal`, `exists_mem_Ioo_integral_sub_eq_gaussianInterp`, `tendsto_inv_mul_log_sum_exp`, `sum_partialDeriv1_log_sum_exp`, `tendsto_sum_abs_pow_rpow_div` |
| Subsection 2.2, Lemma 2 ((2.8)) | `Papers/arxiv_2504_12478/GaussianCorrelation.lean` | `corr`, `sq_cov_le_mul_variance`, `abs_corr_le_one`, `covariance_gaussianInterp_coords`, `variance_gaussianInterp_coord`, `abs_corr_gaussianInterp_le_max` |
| Subsection 2.2, Lemma 3 ((2.9)–(2.11)) | `Papers/arxiv_2504_12478/AuxiliaryLemmas.lean` | `bivariateMaxMinConst`, `bivariate_gaussian_max_min_bounds`, `exists_const_bivariate_gaussian_max_min_bounds`, `bivariate_gaussian_linear_stdGaussian_bounds` |
| Subsection 2.1, Proof of Theorem 1 ((2.2)–(2.7)) | `Papers/arxiv_2504_12478/SmoothMaxApprox.lean` | `smoothMaxPow`, `sup_abs_rpow_le_smoothMaxPow`, `smoothMaxPow_le_two_rpow_mul`, `partialDeriv1_smoothMaxPow`, `partialDeriv2_smoothMaxPow`, `exists_partialDeriv2_smoothMaxPow_growth`, `moment_sup_abs_le_of_nondeg_indep` |
| Non-vacuity witness & Formalization Notes counterexamples | `Papers/arxiv_2504_12478/Counterexamples.lean` | `theorem1_corollary_intended_domain_nonvacuous`, `gordon_reversed_cross_row_counterexample`, `sudakov_minoration_without_log_counterexample` |
