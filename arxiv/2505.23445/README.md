# The Strong, Weak and Benign Goodhart's Law (`arXiv:2505.23445v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Adrien Majka and El-Mahdi El-Mhamdi, *The Strong, Weak and Benign Goodhart's law. An independence-free and paradigm-agnostic formalisation* (`arXiv:2505.23445v2`).

## Source & Attribution

- **Title**: *The Strong, Weak and Benign Goodhart's law. An independence-free and paradigm-agnostic formalisation*
- **Author(s)**: Adrien Majka, El-Mahdi El-Mhamdi
- **Copyright**: Copyright © 2025 Adrien Majka, El-Mahdi El-Mhamdi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.23445 (`arXiv:2505.23445v2`); arXiv stat.ML (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Contents |
| :--- | :--- |
| [Definitions.lean](Papers/arxiv_2505_23445/Definitions.lean) | Section 3: support endpoints (`leftEndpoint`, `rightEndpoint`, `rightEndpointLeftFilter`), tail conditioning (`condMeasureAbove`, `condExpAbove`, `condVarAbove`, `condCovAbove`, `condCorrAbove`), and Table 1 Goodhart–Strathern predicates (`NoGoodhart`, `BenignGoodhart`, `WeakGoodhart`, `StrongGoodhart`). |
| [LightTailConditioning.lean](Papers/arxiv_2505_23445/LightTailConditioning.lean) | Right and two-sided light-tail predicates (`HasRightExpTailRate`, `HasLeftExpTailRate`, `IsRightLightTailed`, `IsLightTailedTwoSided`), negative-goal exponential tail decay bounds, and Appendix 6.8 Lemma 6.16. |
| [HeavyTailGoalLightNoise.lean](Papers/arxiv_2505_23445/HeavyTailGoalLightNoise.lean) | Section 4.2 & Appendix 6.8: extended-real conditional expectation `condExpAboveEReal`, slow-variation survival endpoints, Theorem 4.1 in `EReal` ($\gamma > 0$) and `ℝ` ($0 < \gamma < 1$), non-vacuity witness (`exists_thm_HTLT_witness`), and sharpness counterexamples (`s = 0` and $\gamma > 1$). |
| [GaussianTailAsymptotics.lean](Papers/arxiv_2505_23445/GaussianTailAsymptotics.lean) | General $N$-term Mills' ratio and Gaussian tail expansion (`millsRatioPoly`, `erfcScaledPoly`), repaired Appendix 6.1 Lemma 6.1, and reciprocal Mills' ratio asymptotics. |
| [BivariateGaussianIntegrals.lean](Papers/arxiv_2505_23445/BivariateGaussianIntegrals.lean) | Exact and asymptotic bivariate half-plane Gaussian moment integrals (Appendix 6.1 Lemmas 6.2–6.4: , , ), valid for arbitrary slope $\theta \in \mathbb{R}$. |
| [GaussianMoments.lean](Papers/arxiv_2505_23445/GaussianMoments.lean) | Canonical bivariate Gaussian carrier `multivariateGaussian 0 (covMatrix2 a b c)`, orthogonal decomposition, and closed-form truncated conditional moments, variances, covariances, and correlation on `{M > m}`. |
| [GaussianScenario.lean](Papers/arxiv_2505_23445/GaussianScenario.lean) | Section 4.3 & Appendix 6.2–6.3:  (items 1–5), Lemma 4.1, Lemma 6.5 (, items 7–9 + auxiliary covariance/variance asymptotics), Theorem 4.2, `benignGoodhart_bivariateGaussian`, covariance-slope monotonicity (`tab:summary`), and near-collinear quantile correlation (`fig:coefficient_correlation`). |
| [IteratedIBP.lean](Papers/arxiv_2505_23445/IteratedIBP.lean) | Iterated divide-and-differentiate operator `iterDivDeriv`, combinatorial coefficient `iterDivDerivCoeff` (Appendix 6.5 Lemma 6.6 ), and higher derivatives of `heavyPhase` (Lemma 6.7 ). |
| [HeavyTailIntegrals.lean](Papers/arxiv_2505_23445/HeavyTailIntegrals.lean) | Polynomial recurrence `heavyUnitPoly`, general Laplace-type integration-by-parts expansion (Appendix 6.5 Lemma 6.8 ), and specialized integral expansions (Lemmas 6.9–6.14 –, including four-term `lemma_EHT_5_four`). |
| [HeavyTailModel.lean](Papers/arxiv_2505_23445/HeavyTailModel.lean) | Coupled exponential-goal / heavy-tailed-discrepancy measure `heavyTailMeasure η b`, marginals (`expMeasure 1`, `paretoMeasure η (b - 1)`), Fubini reductions (`measureReal_heavyProxy_gt`, `setIntegral_heavyGoal_heavyProxy_gt`, `setIntegral_heavyNoise_heavyProxy_gt`), and non-integrability of `heavyNoise` for $1 < b \le 2$. |
| [HeavyTailScenario.lean](Papers/arxiv_2505_23445/HeavyTailScenario.lean) | Section 4.4 & Appendix 6.5–6.7: Lemma 6.15, reciprocal survival probability expansion, four-term and leading asymptotics for $\mathbb{E}[G \mid M > m]$ (Lemma 4.3 ), `StrongGoodhart` and `WeakGoodhart` classifications, shape-parameter decay rate comparison (`b₁ < b₂`), and four-term / leading asymptotics for $\mathbb{E}[\xi \mid M > m]$ (Lemma 4.2 , $b > 2$). |

## Source Correspondence

| Paper Reference (`arXiv:2505.23445v2`) | Lean Declarations (`Papers.arxiv_2505_23445`) |
| :--- | :--- |
| Section 3, Table 1 (, `model.tex:10-23`) | `leftEndpoint`, `rightEndpoint`, `rightEndpointLeftFilter`, `condMeasureAbove`, `condExpAbove`, `condVarAbove`, `condCovAbove`, `condCorrAbove`, `NoGoodhart`, `BenignGoodhart`, `WeakGoodhart`, `StrongGoodhart` |
| Section 4.2, Theorem 4.1 (, Figure 1 , `results.tex:50-112`, `appendix.tex:867-982`) | `condExpAboveEReal`, `isSlowlyVarying_of_tendsto_div_of_survival`, `rightEndpoint_map_of_heavyTail`, `rightEndpoint_map_add_of_heavyTail_lightTail`, `thm_HTLT_no_goodhart_ereal`, `integrableOn_heavyGoal_proxy_gt`, `thm_HTLT_no_goodhart`, `thm_HTLT_no_goodhart_of_isSlowlyVarying`, `exists_thm_HTLT_witness`, `not_thm_HTLT_of_s_eq_zero`, `not_integrableOn_heavyGoal_of_gamma_gt_one` |
| Section 4.3, Lemma 4.1 (, `results.tex:140-144`) | `lemma_esp_G_normal` |
| Section 4.3, Theorem 4.2 (, `results.tex:163-169`) | `thm_corr_normal`, `not_tendsto_condCorrAbove_zero_of_corr_eq_one` |
| Section 4.3 & Table 2, Benign Goodhart classification (`results.tex:14-19, 30-42, 139, 161`) | `benignGoodhart_bivariateGaussian` |
| Section 4.3, Figure 2 & Table 3 (, , `results.tex:18, 158, 191-218`) | `gaussGoalSlope`, `strictAntiOn_gaussGoalSlope`, `gaussGoalSlope_zero_lt`, `gaussGoalSlope_lt_zero`, `gaussCorrCoeff`, `hasDerivAt_gaussCorrCoeff_zero`, `deriv_gaussCorrCoeff_zero_pos`, `tendsto_condCorrAbove_one_nhdsLT_sqrt_mul`, `exists_condCorrAbove_near_one` |
| Section 4.4, Lemma 4.2 (, `results.tex:227-232`, `appendix.tex:751-788`) | `lemma_esp_noise_heavy`, `lemma_esp_noise_heavy_four_term`, `not_integrable_heavyNoise_condMeasureAbove_of_le_two`, `not_lemma_esp_noise_heavy_of_lt_two`, `not_unnormalized_heavyNoise_paper` |
| Section 4.4, Lemma 4.3 (, `results.tex:255-261`, `appendix.tex:711-747`) | `lemma_esp_goal_heavy`, `lemma_esp_goal_heavy_four_term`, `not_lemma_esp_goal_heavy_paper`, `not_lemma_esp_goal_heavy_fourth_coeff` |
| Section 4.4 & Table 2, Strong Goodhart & shape comparison (`results.tex:22-26, 30-42, 225, 271-275`) | `strongGoodhart_heavyTailMeasure`, `weakGoodhart_heavyTailMeasure`, `not_benignGoodhart_heavyTailMeasure`, `not_noGoodhart_heavyTailMeasure`, `condExpAbove_heavyGoal_div_tendsto_zero_of_lt`, `condExpAbove_heavyGoal_eventually_lt_of_lt` |
| Appendix 6.1, Lemma 6.1 (, `appendix.tex:8-15`) | `lemma_NN_1`, `not_lemma_NN_1_paper`, `integral_Ioi_exp_neg_sq_asymptotic` |
| Appendix 6.1, Lemma 6.2 (, `appendix.tex:17-36`) | `lemma_NN_2`, `lemma_NN_2_bivariate`, `not_lemma_NN_2_proof_rhs`, `not_lemma_NN_2_statement_specialized` |
| Appendix 6.1, Lemma 6.3 (, `appendix.tex:38-121`) | `lemma_NN_3_decomp`, `lemma_NN_3` |
| Appendix 6.1, Lemma 6.4 (, `appendix.tex:123-141`) | `lemma_NN_4` |
| Appendix 6.2,  (`appendix.tex:145-280`) | `lemma_NN_5_prob`, `lemma_NN_5_goal`, `lemma_NN_5_noise`, `lemma_NN_5_cross`, `lemma_NN_5_goal_sq`, `lemma_NN_5` |
| Appendix 6.2, Lemma 6.5 (, `appendix.tex:281-319`) | `lemma_NN_6_var_goal`, `lemma_NN_6_var_noise`, `lemma_NN_6_cov_goal_proxy`, `lemma_NN_6_cov_goal_noise`, `lemma_NN_6_var_proxy`, `lemma_NN_6` |
| Appendix 6.5, Lemma 6.6 (, `appendix.tex:402-484`) | `iterDivDeriv`, `iterDivDerivCoeff`, `lemma_EHT_1`, `not_lemma_EHT_1_paper` |
| Appendix 6.5, Lemma 6.7 (, `appendix.tex:487-534`) | `heavyPhase`, `lemma_EHT_2`, `not_lemma_EHT_2_paper` |
| Appendix 6.5, Lemma 6.8 (, `appendix.tex:536-608`) | `heavyUnitPoly`, `lemma_EHT_3`, `lemma_EHT_3_poly`, `not_lemma_EHT_3_without_alternating_sign` |
| Appendix 6.5, Lemmas 6.9–6.14 (–, `appendix.tex:612-668`) | `lemma_EHT_4`, `not_lemma_EHT_4_paper`, `lemma_EHT_5`, `lemma_EHT_5_four`, `lemma_EHT_6`, `lemma_EHT_7`, `lemma_EHT_8`, `lemma_EHT_9` |
| Appendix 6.5, Lemma 6.15 (, `appendix.tex:670-707`, `734-743`) | `lemma_EHT_10`, `lemma_EHT_10_equiv`, `inv_heavyProxy_prob_asymptotic` |
| Appendix 6.8, Lemma 6.16 (, `appendix.tex:795-865`, `results.tex:62-65`) | `HasRightExpTailRate`, `HasLeftExpTailRate`, `IsRightLightTailed`, `IsLightTailedTwoSided`, `condDistrib_rightTail_ae_eq_condExp`, `lemma_HTLT_conditional_converge_as_condExp_nat`, `lemma_HTLT_conditional_converge_as_rate`, `lemma_HTLT_conditional_converge_as` |

## Formalization Notes

This note records mathematical discrepancies identified in the compiled LaTeX source of Adrien Majka and El-Mahdi El-Mhamdi, *The Strong, Weak and Benign Goodhart's law. An independence-free and paradigm-agnostic formalisation* (`arXiv:2505.23445v2`), together with compiling counterexamples and repaired statements in `Papers.arxiv_2505_23445`.

1. **Positivity $s > 0$ and finite-mean regime $0 < \gamma < 1$ in Theorem 4.1 (`results.tex:50-56`, `appendix.tex:867-875`, , `arXiv:2505.23445v2`)**
   - **Printed existential quantifier `s \in \mathbb{R}` (`results.tex:52`, `appendix.tex:869`)**: States $\exists s \in \mathbb{R}$ such that $\mathbb{P}(\xi > t)/e^{-st} \to 0$ and $\mathbb{P}(\xi < t)/e^{-s|t|} \to 0$, which admits $s = 0$ (satisfied trivially by every real random variable $\xi$), whereas the proof (`results.tex:62`, `appendix.tex:805, 819, 933`) requires $s > 0$.
   - **Printed tail index $\gamma$ (`results.tex:52-55`, `appendix.tex:869-873`)**: Does not restrict $\gamma \in (0, 1)$, so for $\gamma > 1$ (infinite mean $\mathbb{E}[G_+] = \infty$), $G$ fails to be Bochner integrable on $\{M > m\}$.
   - **Counterexamples**: [`not_thm_HTLT_of_s_eq_zero`](Papers/arxiv_2505_23445/HeavyTailGoalLightNoise.lean) shows that at $s = 0$ (with $G \sim \mathrm{Pareto}(1, 2)$, $\gamma = 1/2$, $\xi = E - G$ for $E \sim \mathrm{Exp}(1)$ independent of $G$), all printed tail conditions hold while $\mathbb{E}[G \mid G + \xi > m] = 2$ for all $m \ge 0$; [`not_integrableOn_heavyGoal_of_gamma_gt_one`](Papers/arxiv_2505_23445/HeavyTailGoalLightNoise.lean) shows at $\gamma = 2 > 1$ that $G$ is not integrable on $\{m < G + \xi\}$ so Bochner `condExpAbove = 0` while `condExpAboveEReal = ⊤`.
   - **Repair**: [`thm_HTLT_no_goodhart_ereal`](Papers/arxiv_2505_23445/HeavyTailGoalLightNoise.lean) establishes Theorem 4.1 in `EReal` (`condExpAboveEReal`) for all $\gamma > 0$ and $s > 0$, while [`thm_HTLT_no_goodhart`](Papers/arxiv_2505_23445/HeavyTailGoalLightNoise.lean) and [`thm_HTLT_no_goodhart_of_isSlowlyVarying`](Papers/arxiv_2505_23445/HeavyTailGoalLightNoise.lean) establish the Bochner `ℝ`-valued theorem and `¬ WeakGoodhart ∧ ¬ StrongGoodhart` for $0 < \gamma < 1$ and $s > 0$.

2. **Gaussian tail three-term coefficients (`appendix.tex:8-10`, , Lemma 6.1, `arXiv:2505.23445v2`)**
   - **Printed claim**: The expansion for $\int_m^\infty e^{-x^2}\,\mathrm{d}x$ displays bracket $1 - \frac{1}{m^2} + \frac{1}{2m^4} + o(m^{-5})$, omitting the $2^{-n}$ factors and the double-factorial numerator $3!! = 3$ from the general asymptotic series cited in `appendix.tex:13` at $N = 3$ (`appendix.tex:14` also writes $N = 2$).
   - **Counterexample**: [`not_lemma_NN_1_paper`](Papers/arxiv_2505_23445/GaussianTailAsymptotics.lean) proves that the printed expansion fails to match $\int_m^\infty e^{-x^2}\,\mathrm{d}x$ up to $o(e^{-m^2} m^{-6})$.
   - **Repair**: [`lemma_NN_1`](Papers/arxiv_2505_23445/GaussianTailAsymptotics.lean) proves the sharp bracket $1 - \frac{1}{2m^2} + \frac{3}{4m^4} + o(m^{-5})$, specialized from [`integral_Ioi_exp_neg_sq_asymptotic`](Papers/arxiv_2505_23445/GaussianTailAsymptotics.lean).

3. **Bivariate Gaussian cross-moment integral statement and intermediate proof algebra (`appendix.tex:17-36`, , Lemma 6.2, `arXiv:2505.23445v2`)**
   - **Printed statement (`appendix.tex:18-19`)**: The left-hand side is written as the unscaled integral $\int_{\mathbb{R}} e^{-x^2/(2\sigma_1)} \int_{t \ge m - x\theta} t x e^{-t^2/(2\sigma_2)}\,\mathrm{d}t\,\mathrm{d}x$ for general $\theta, \sigma_1, \sigma_2 > 0$, whereas the right-hand side is printed specialized to $(a, b, c)$ and pre-multiplied by $2c/b$.
   - **Printed proof (`appendix.tex:28-34`)**: Combines $\frac{1}{\sigma_1} + \frac{\theta^2}{\sigma_2}$ as $\frac{\sigma_2 + \theta^2}{\sigma_2 \sigma_1}$ (missing a factor $\sigma_1$ on $\theta^2$), flips the sign inside the quadratic exponent on `appendix.tex:30`, and omits a factor $\theta$ on `appendix.tex:34`.
   - **Counterexamples**: [`not_lemma_NN_2_statement_specialized`](Papers/arxiv_2505_23445/BivariateGaussianIntegrals.lean) shows the specialized right-hand side differs from the unscaled integral even under the intended substitution $\sigma_1 = b$, $\sigma_2 = (ab - c^2)/b$, $\theta = 1 + c/b$ (at $a = 4, b = 1, c = 1, m = 1$), and [`not_lemma_NN_2_proof_rhs`](Papers/arxiv_2505_23445/BivariateGaussianIntegrals.lean) refutes the final expression on `appendix.tex:34` (at $\theta = 2, \sigma_1 = 1, \sigma_2 = 1, m = 1$).
   - **Repair**: [`lemma_NN_2`](Papers/arxiv_2505_23445/BivariateGaussianIntegrals.lean) establishes the closed-form identity for all $\sigma_1, \sigma_2 > 0$ and $\theta \in \mathbb{R}$, and [`lemma_NN_2_bivariate`](Papers/arxiv_2505_23445/BivariateGaussianIntegrals.lean) verifies the $2(c/b)$-scaled bivariate form used in `appendix.tex:271`.

4. **Non-degeneracy hypothesis $|c| < \sqrt{ab}$ in Theorem 4.2 (`results.tex:163-169`, , `arXiv:2505.23445v2`)**
   - **Printed claim**: `results.tex:165` states that $\mathrm{Corr}(G, M \mid M > m) \to 0$ as $m \to \infty$ *"no matter the correlation between the discrepancy $\xi$ and the goal $G$"*, omitting the non-degeneracy hypothesis $|c| < \sqrt{ab}$ present in Appendix `appendix.tex:158` (and required for the denominator factor $\sqrt{ab - c^2}$ to be nonzero).
   - **Counterexample**: [`not_tendsto_condCorrAbove_zero_of_corr_eq_one`](Papers/arxiv_2505_23445/GaussianScenario.lean) proves that at exact unit correlation $c = \sqrt{ab}$ ($a, b > 0$), $\mathrm{Corr}(G, M \mid M > m) = 1$ identically for all $m \in \mathbb{R}$ and therefore does not tend to $0$.
   - **Repair**: [`thm_corr_normal`](Papers/arxiv_2505_23445/GaussianScenario.lean) establishes the asymptotic formula and limit $0$ for all $a, b > 0$ and $|c| < \sqrt{ab}$ (including the zero-covariance-sum case $a + c = 0$).

5. **Index limits and binomial weights in the iterated divide-and-differentiate expansion (`appendix.tex:402-484`, , Lemma 6.6, `arXiv:2505.23445v2`)**
   - **Printed claim**: The inner sum in `appendix.tex:405-407` enforces $0 < n_1 < \dots < n_k < n$ (which is empty at $n = 1$) and omits the binomial coefficients distributing numerator derivatives of $P$ across derivatives of $Q$.
   - **Counterexample**: [`not_lemma_EHT_1_paper`](Papers/arxiv_2505_23445/IteratedIBP.lean) checks $P(x) = 1$, $Q(x) = x$, $n = 1$ at $x = 3/2 \in (1, 2)$, where $f_Q^1(P)(3/2) = -4/9 \neq 0$.
   - **Repair**: [`lemma_EHT_1`](Papers/arxiv_2505_23445/IteratedIBP.lean) proves the identity for all $n \in \mathbb{N}$ using [`iterDivDerivCoeff`](Papers/arxiv_2505_23445/IteratedIBP.lean).

6. **Positive-part exponent truncation in heavy-tail phase derivatives (`appendix.tex:487-534`, , Lemma 6.7, `arXiv:2505.23445v2`)**
   - **Printed claim**: `appendix.tex:490` writes positive-part truncations $(b - i)_+$ and $(b - n - 1)_+$ in the formula for $Q^{(n)}(g)$ when $b > 2$.
   - **Counterexample**: [`not_lemma_EHT_2_paper`](Papers/arxiv_2505_23445/IteratedIBP.lean) shows that for non-integer $b = 5/2 > 2$, $\eta = 1$, $m = 2$, $g = 0 < m$, and $n = 2$ ($b \neq n$), $Q^{(2)}(0) = 6 \cdot 2^{-1/2} \neq 6$.
   - **Repair**: [`lemma_EHT_2`](Papers/arxiv_2505_23445/IteratedIBP.lean) establishes the exact formula without positive-part truncation for every $\eta > 0$, $b \in \mathbb{R}$, $n \ge 1$, and $g < m$.

7. **Omitted alternating sign $(-1)^n$ in Laplace expansion (`appendix.tex:536-540`, , Lemma 6.8, `arXiv:2505.23445v2`)**
   - **Printed claim**: The displayed boundary sum in `appendix.tex:539` omits the alternating sign $(-1)^n$ (the same omission appears in $S$ at `appendix.tex:560` and $I_1$ at `results.tex:241`, whereas step 1 in `appendix.tex:557-558` carries the minus sign and `appendix.tex:560` carries $(-1)^{N+1}$ on the remainder integral).
   - **Counterexample**: [`not_lemma_EHT_3_without_alternating_sign`](Papers/arxiv_2505_23445/HeavyTailIntegrals.lean) proves that at $\eta = 1, b = 2, l = 0, s = 0, N = 1$, dropping $(-1)^n$ produces a $-4 / m^3$ discrepancy against the $o(1/m^3)$ bound.
   - **Repair**: [`lemma_EHT_3`](Papers/arxiv_2505_23445/HeavyTailIntegrals.lean) and [`lemma_EHT_3_poly`](Papers/arxiv_2505_23445/HeavyTailIntegrals.lean) restore $(-1)^n$ and prove the sharp remainder $o(1 / m^{(N+1)b - l + s - 1})$ for all $\eta > 0$ and $b > 1$.

8. **Second-term denominator exponent in the zeroth heavy-tail integral (`appendix.tex:612-617`, , Lemma 6.9, `arXiv:2505.23445v2`)**
   - **Printed claim**: `appendix.tex:614` prints $m^{1 - 2b}$ in the denominator of the second term instead of $m^{2b - 1}$.
   - **Counterexample**: [`not_lemma_EHT_4_paper`](Papers/arxiv_2505_23445/HeavyTailIntegrals.lean) proves the printed expansion fails for all $\eta > 0$ and $b > 1$ because $m^{2b - 1}$ diverges as $m \to \infty$.
   - **Repair**: [`lemma_EHT_4`](Papers/arxiv_2505_23445/HeavyTailIntegrals.lean) proves the four-term expansion with denominator $m^{2b - 1}$.

9. **Second-term exponent and fourth-term coefficient in $\mathbb{E}[G \mid M > m]$ (`appendix.tex:711-716`, , Lemma 4.3, `arXiv:2505.23445v2`)**
   - **Printed claim**: The four-term expansion on `appendix.tex:713-714` inherits the $m^{1 - 2b}$ denominator typo in its second term and prints $-2(b - 1)(3b - 2)(27b - 23) \eta^{4b - 4} / m^{4b - 1}$ as its fourth term (truncating Lemma 6.10  at $N = 3$ and omitting its fourth-term contribution $20(b - 1)(5b - 4)(5b - 3)$). The main-text leading asymptotic $\mathbb{E}[G \mid M > m] \sim (\eta / m)^{b - 1}$ in `results.tex:259` holds verbatim for all $\eta > 0, b > 1$.
   - **Counterexamples**: [`not_lemma_esp_goal_heavy_paper`](Papers/arxiv_2505_23445/HeavyTailScenario.lean) refutes the printed formula for all $\eta > 0, b > 1$, and [`not_lemma_esp_goal_heavy_fourth_coeff`](Papers/arxiv_2505_23445/HeavyTailScenario.lean) shows that even after replacing $m^{1 - 2b}$ by $m^{2b - 1}$, the printed fourth-term coefficient still fails for all $\eta > 0, b > 1$.
   - **Repair**: [`lemma_esp_goal_heavy_four_term`](Papers/arxiv_2505_23445/HeavyTailScenario.lean) proves the sharp four-term expansion with second-term denominator $m^{2b - 1}$ and fourth-term coefficient $2(b - 1)(169b^2 - 227b + 74)$ via [`lemma_EHT_5_four`](Papers/arxiv_2505_23445/HeavyTailIntegrals.lean), yielding [`lemma_esp_goal_heavy`](Papers/arxiv_2505_23445/HeavyTailScenario.lean).

10. **Shape-parameter condition $b > 2$ and unnormalized intermediate display for $\mathbb{E}[\xi \mid M > m]$ (`results.tex:227-232`, `appendix.tex:751-788`, , Lemma 4.2, `arXiv:2505.23445v2`)**
    - **Missing threshold $b > 2$**: `results.tex:227-232` and `appendix.tex:751-756` state $\mathbb{E}[\xi \mid M > m] \sim m(b - 1)/(b - 2)$ under the heavy-tailed model regime $b \in (1, \infty)$ (`appendix.tex:392`) without stating the integrability threshold $b > 2$ required on `appendix.tex:777`. For $1 < b \le 2$, $\xi$ is not integrable on $\{M > m\}$ (`not_integrable_heavyNoise_condMeasureAbove_of_le_two` in [HeavyTailModel.lean](Papers/arxiv_2505_23445/HeavyTailModel.lean), with Lean corollary `not_lemma_esp_noise_heavy_of_lt_two` for $1 < b < 2$, where $m(b - 1)/(b - 2) < 0$ despite $\xi > \eta > 0$).
    - **Unnormalized intermediate display (`appendix.tex:785`)**: Displays $\alpha \mathbb{E}[\xi \mid G + \xi > m]$ without the leading term $\frac{(b - 1)\eta^{b - 1}}{(b - 2)m^{b - 2}}$, the factor $(b - 1)$ on $A_5$, or the $A_6$ contribution (`not_unnormalized_heavyNoise_paper` in [HeavyTailScenario.lean](Papers/arxiv_2505_23445/HeavyTailScenario.lean)), though the normalized four-term expansion on `appendix.tex:753` is exact for $b > 2$.
    - **Repair**: [`lemma_esp_noise_heavy_four_term`](Papers/arxiv_2505_23445/HeavyTailScenario.lean) and [`lemma_esp_noise_heavy`](Papers/arxiv_2505_23445/HeavyTailScenario.lean) prove both the four-term expansion and leading asymptotic for all $\eta > 0$ and $b > 2$.
