# A Note on Mixed Poisson Distributions (`arXiv:2502.08274v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Markus Kuba, *A note on mixed Poisson distributions* (`arXiv:2502.08274v1`, `MomSeqLimit.tex`).

Every declaration and theorem in this formalization is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no custom axioms.

## Formalization Notes

Formalization notes for Markus Kuba, *A note on mixed Poisson distributions* (`arXiv:2502.08274v1`, `MomSeqLimit.tex`). None of these local proof-display or notation discrepancies invalidate Lemma 1, Theorem 1, Theorem 2, or the multivariate limit theorems, all of which are proved in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Quadratic expansion in the proof of Theorem 1 (`MomSeqLimit.tex:264-265`)**
   - *Source text*: In the proof of Theorem 1, lines 264–265 write
     $$\mathbb{E}\big((Y/\rho - X)^2\big) = \frac{1}{\rho^2}\mathbb{E}(Y^2) - 2\rho\,\mathbb{E}(XY) + \mathbb{E}(X^2) = \frac{1}{\rho^2}(\rho^2\mu_2 + \rho\mu_1) + \mu_2 - 2\rho\,\mathbb{E}(XY).$$
   - *Formalization note*: The middle term should be $-\frac{2}{\rho}\mathbb{E}(XY)$ rather than $-2\rho\,\mathbb{E}(XY)$ (since $\mathbb{E}(XY) = \rho\mu_2$, substituting $-\frac{2}{\rho}\mathbb{E}(XY) = -2\mu_2$ yields $\mathbb{E}(W^2) = \mu_1 / \rho$).
   - *Counterexample*: `Papers.arxiv_2502_08274.errata_the1_centered_sq_formula_ne` (`Theorem1.lean`) takes $X \equiv 1$, $\rho = 2$, and $Y \sim \mathrm{Po}(2)$, where $\mathbb{E}[(Y/2 - 1)^2] = 1/2$ whereas $\frac{1}{4}\mathbb{E}[Y^2] - 4\mathbb{E}[XY] + \mathbb{E}[X^2] = -11/2$.

2. **Exponential Taylor sign in the proof of Theorem 1 (`MomSeqLimit.tex:297, 301`)**
   - *Source text*: Line 297 writes
     $$e^{t/\sqrt{\rho}} - 1 = \frac{t}{\sqrt{\rho}} - \frac{t^2}{2\rho} + \mathcal{O}(\rho^{-3/2}),$$
     propagating $-\frac{t^2 \cdot X}{2}$ inside the exponent on line 301.
   - *Formalization note*: The second-order Taylor term of $e^{t/\sqrt{\rho}} - 1$ is $+\frac{t^2}{2\rho}$, yielding $+\frac{t^2 X}{2}$ in the exponent as printed on line 302.
   - *Counterexample*: `Papers.arxiv_2502_08274.errata_the1_exp_taylor_sign_ne` (`Theorem1.lean`) verifies at $t = 1$ that $e - 1 \neq 1 - 1/2$ and $\rho\big(e^{1/\sqrt{\rho}} - 1 - (1/\sqrt{\rho} - 1/(2\rho))\big) \to 1 \neq 0$ as $\rho \to \infty$.

3. **Omitted scale parameter $\rho$ in conditional central-moment notation (`MomSeqLimit.tex:342-348, 368`)**
   - *Source text*: In the proof of Theorem 2, lines 344, 346, 348, and 368 write $m_k(X)$ and $m_s(X)$ in place of $m_k(\rho X)$ and $m_s(\rho X)$ (writing e.g. $m_1(X) = 0$ and $m_2(X) = \rho X$ on line 346, and $m_s = \mathbb{E}(m_s(X))$ on line 368). (Additionally, line 340 prints $s = s/2$ for the degree $s/2$ when $s$ is even, and lines 355 and 363 write $\mu_s(x)$ and $\mu_s$ instead of $m_s(x)$ and $m_s$.)
   - *Formalization note*: The recurrence and expectations hold for $m_s(\rho X) = \mathbb{E}[(Y - \rho X)^s \mid X]$ (`condExp_sub_mul_pow_of_hasCondDistrib`, `integral_sub_mul_pow_eq_sum_stirlingSecondAssoc2`).
   - *Counterexample*: `Papers.arxiv_2502_08274.errata_the2_notation_rho_omission_ne` (`Theorem2.lean`) exhibits $X \equiv 1$, $\rho = 2$, where $m_2(2) = 2 \neq 1 = m_2(1)$, $m_4(2) = 14 \neq 4 = m_4(1)$, and substituting $m_k(1)$ in place of $m_k(2)$ into the recurrence yields $8 \neq 14$.

4. **Omitted off-diagonal condition $j \neq k$ in multivariate covariance (`MomSeqLimit.tex:389-392`)**
   - *Source text*: Lines 389–392 state $\mathbb{E}(W_j W_k \mid \mathbf{X}) = 0$ and $\mathbb{E}(W_j W_k) = 0$ for $W_j = Y_j - \rho_j X_j$ without specifying $j \neq k$.
   - *Formalization note*: The vanishing holds for $j \neq k$ (`condExp_mul_sub_eq_zero_of_ne`, `integral_mul_sub_eq_zero_of_ne`), whereas on the diagonal $j = k$ the conditional and unconditional variances equal $\rho_j X_j$ and $\rho_j \mathbb{E}[X_j]$ (`condExp_sq_sub_eq`, `integral_sq_sub_eq`).
   - *Counterexample*: `Papers.arxiv_2502_08274.errata_mv_cov_diagonal_counterexample` (`MultivariateDefs.lean`) at $m = 1$, $\rho = (1)$, $X \equiv (1)$ gives $\mathbb{E}[(Y_0 - \rho_0 X_0)^2] = 1 \neq 0$.

5. **Cross-term index typo $X_j X_j$ in covariance expansion (`MomSeqLimit.tex:389-390`)**
   - *Source text*: Lines 389–390 print $+\rho_j \rho_k X_j X_j$ and $2\rho_j\rho_k X_j X_j - 2\rho_j\rho_k X_j X_j$.
   - *Formalization note*: The cross product is $\rho_j \rho_k X_j X_k$.
   - *Counterexample*: `Papers.arxiv_2502_08274.errata_mv_cov_cross_term_counterexample` (`MultivariateDefs.lean`) at $m = 2$, $j = 0$, $k = 1$, $X \equiv (1, 2)$, $\rho = (1, 1)$ verifies $\rho_0 \rho_1 X_0 X_0 = 1 \neq 2 = \rho_0 \rho_1 X_0 X_1$.

6. **Multivariate Taylor expansion and MGF exponent (`MomSeqLimit.tex:406, 411`)**
   - *Source text*: Line 406 prints $e^{t_k/\rho_k} - 1 = \frac{t_k}{\rho_k} - \frac{t_k^2}{2\rho_k} + \mathcal{O}(\rho_k^{-3/2})$, and line 411 prints $\mathbb{E}\big(\exp\big(\sum_{k=1}^m -\frac{t_k^2}{2}\big)\big)(1 + o(1))$. (Additionally, lines 395–408 print $\rho_k$ in place of $\sqrt{\rho_k}$ and reuse $\mathbf{W}$ for $(Y_k/\rho_k - X_k)$, and line 414 prints $\mathrm{diag}(X_1, \dots, X_k)$ instead of $\mathrm{diag}(X_1, \dots, X_m)$.)
   - *Formalization note*: With the scaling $\sqrt{\rho_k}(Y_k/\rho_k - X_k)$, the expansion is $e^{t_k/\sqrt{\rho_k}} - 1 = \frac{t_k}{\sqrt{\rho_k}} + \frac{t_k^2}{2\rho_k} + \mathcal{O}(\rho_k^{-3/2})$ and the limiting MGF is $\mathbb{E}\big[\exp\big(\sum_{k=1}^m \frac{1}{2} X_k t_k^2\big)\big]$ (`tendsto_mgf_mv_sqrt_mul_div_sub`, `mgf_multivariateNormalDiagMixture_map`).
   - *Counterexample*: `Papers.arxiv_2502_08274.errata_mv_exp_taylor_and_mgf_ne` (`MultivariateLimits.lean`) verifies at $t_k = 1$ that $\rho(e^{1/\rho} - 1 - (1/\rho - 1/(2\rho))) \to 1/2 \neq 0$, and at $m = 1$, $X \equiv (1)$, $t = (2)$ that the limiting MGF equals $e^2 \neq e^{-2}$.

## Source & Attribution

- **Title**: *A note on mixed Poisson distributions*
- **Author(s)**: Markus Kuba
- **Copyright**: Copyright © 2025 Markus Kuba (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.08274 (`arXiv:2502.08274v1`, submitted `2025-02-12`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Overview

The formalization covers all mathematical content in the compiled source `MomSeqLimit.tex` (`lines 1–437` up to `\end{document}`):

- **Mixed Poisson distributions & moment identities** (Section 1, Definition 1): Markov kernel `poissonRateKernel`, marginal law `mixedPoissonRealLaw`, expectation and Lebesgue–Stieltjes CDF PMF characterizations, `X = 1` specialization to `poissonMeasure`, conditional distribution `Y | X ~ Po(ρ X)`, falling-factorial moments, Stirling raw moments, and universal simultaneous Cox-process coupling (`exists_cox_hasCondDistrib_family`).
- **Factorial-moment limit laws** (Section 2, Lemma 1 / `\label{MOMSEQMainLemma}`): Carleman determinacy preservation for mixed Poisson distributions (`satisfiesCarlemanSeries_mixedPoissonRealLaw_of_carleman`), convergence in moments and distribution for `X_n / λ_n → X` when `λ_n → ∞` (`mainLemma_div_tendsto_of_littleO`), `X_n → MPo(ρ X)` when `λ_n → ρ ∈ (0, ∞)` (`mainLemma_tendsto_mixedPoisson_of_littleO`), and `Y / ρ → X` when `ρ → ∞` (`mainLemma_mixedPoisson_div_tendsto`).
- **Scaling limits, probability convergence, and mixed-Poisson CLT** (Section 2, Theorem 1 / `\label{the1}` and Remarks 1–3):
  - `Y_ρ / ρ → X` in all integer moments (`theorem1_div_moments`) and in distribution (`theorem1_div_tendstoInDistribution`) under moment determinacy of `X`.
  - Chebyshev bound (`theorem1_chebyshev_bound`) and convergence in probability (`theorem1_div_tendstoInMeasure`) assuming only `X ∈ L¹(P)`.
  - Central limit theorem `√ρ * (Y_ρ / ρ - X) → N(0, X)` (`normalVarianceMixture`) proved unconditionally via characteristic functions and Lévy's continuity theorem (`tendsto_charFun_sqrt_mul_div_sub`, `tendstoInDistribution_sqrt_mul_div_sub`), alongside the paper's MGF proof (`mgf_sqrt_mul_div_sub`, `tendsto_mgf_sqrt_mul_div_sub`) under an explicit local exponential-moment integrability hypothesis `∃ δ > 0, Integrable (fun ω ↦ exp ((t^2 / 2 + δ) * X ω)) P`.
  - Remarks 1–3: classical Poisson CLT at `X ≡ 1` (`remark1_poisson_clt`), failure of independent-copy centering `X*` (`integral_mul_natCast_of_indepFun_identDistrib`, `integral_div_sub_indep_sq`), and atom-at-zero lower bounds/identities (`probReal_eq_zero_le_of_hasCondDistrib_poissonRateKernel`, `normalVarianceMixture_map_real_singleton_zero`).
- **Centered moments and moment convergence** (Section 2, Theorem 2 / `\label{the2}`): Poisson central moments via Touchard polynomials, recurrence `\label{recCentPoisson}`, Privault's $2$-associated Stirling formula, strict-gap binomial chains, conditional central moments, `m_s = ∑_{k=0}^s ρ^k E[X^k] S_2(s, k)`, convergence of all moments of `√ρ * (Y_ρ / ρ - X)` to those of `N(0, X)`, `X ≡ 1` specialization, and a continuous unbounded `Exp(1)` non-vacuity witness (`nonvacuity_theorem2`).
- **Multivariate mixed Poisson limits** (Section 2, Definition 2 / `\label{MOMSEQdef2}` and lines 385–415): joint PMF and CDF/set-integral characterizations, simultaneous multivariate Cox coupling (`exists_mv_cox_hasCondDistrib_family`), off-diagonal covariance vanishing (`condExp_mul_sub_eq_zero_of_ne`, `integral_mul_sub_eq_zero_of_ne`), diagonal variance (`condExp_sq_sub_eq`, `integral_sq_sub_eq`), multivariate Chebyshev bound, convergence in probability/distribution/joint moments, multivariate CLT on `EuclideanSpace ℝ (Fin m)` toward `multivariateNormalDiagMixture`, multivariate MGF convergence under exponential moments, partial-subset limit (`partialMvMixLaw`, `tendstoInDistribution_partial_mv_mixedPoisson`), and an `m = 2` non-vacuity witness (`nonvacuity_multivariateLimits`).

## Module Map

| File | Scope | Key Declarations (`Papers.arxiv_2502_08274.*`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2502_08274.lean` | Umbrella export | Public re-export of all 9 modules |
| `PoissonCentralMoments.lean` | Combinatorics & $m_s(x)$ | `stirlingSecondAssoc2_eq_card_finpartition`, `strictGapChains`, `stirlingSecondAssoc2_eq_sum_strictGapChains`, `touchardPoly`, `poissonCentralMoment_eq_mul_sum_choose`, `poissonCentralMoment_eq_sum_stirlingSecondAssoc2` |
| `MixedPoissonDefs.lean` | Definition 1 & moments | `poissonRateKernel`, `mixedPoissonRealLaw`, `hasLaw_mixedPoissonRealLaw_iff_probReal_eq`, `hasLaw_mixedPoissonRealLaw_iff_probReal_eq_setIntegral_cdf`, `factorialMoment_natCast_of_hasLaw_mixedPoissonRealLaw`, `integral_pow_natCast_of_hasLaw_mixedPoissonRealLaw` |
| `MixedPoissonCoupling.lean` | Couplings, Remark 2 & Cox | `integral_mul_natCast_of_hasCondDistrib_poissonRateKernel`, `integral_div_sub_sq_of_hasCondDistrib_poissonRateKernel`, `integral_mul_natCast_of_indepFun_identDistrib`, `integral_div_sub_indep_sq`, `exists_cox_hasCondDistrib_family` |
| `NormalVarianceMixture.lean` | $\mathcal{N}(0, X)$ & Remark 3 | `normalVarianceMixture`, `charFun_normalVarianceMixture`, `mgf_normalVarianceMixture`, `integral_pow_two_mul_normalVarianceMixture`, `probReal_eq_zero_le_of_hasCondDistrib_poissonRateKernel`, `normalVarianceMixture_map_real_singleton_zero` |
| `MultivariateDefs.lean` | Definition 2 & covariance | `multivariatePoissonRateKernel`, `multivariateMixedPoissonLaw`, `exists_mv_cox_hasCondDistrib_family`, `multivariateNormalDiagMixture`, `condExp_mul_sub_eq_zero_of_ne`, `integral_sq_sub_eq`, `errata_mv_cov_diagonal_counterexample`, `errata_mv_cov_cross_term_counterexample` |
| `MainLemma.lean` | Carleman & Lemma 1 | `satisfiesCarlemanSeries_mixedPoissonRealLaw_of_carleman`, `mainLemma_div_tendsto_of_littleO`, `mainLemma_tendsto_mixedPoisson_of_littleO`, `mainLemma_mixedPoisson_div_tendsto` |
| `Theorem1.lean` | Theorem 1 & Remark 1 | `theorem1_div_moments`, `theorem1_div_tendstoInDistribution`, `theorem1_chebyshev_bound`, `theorem1_div_tendstoInMeasure`, `tendstoInDistribution_sqrt_mul_div_sub`, `theorem1`, `tendsto_mgf_sqrt_mul_div_sub`, `remark1_poisson_clt`, `nonvacuity_theorem1`, `errata_the1_centered_sq_formula_ne`, `errata_the1_exp_taylor_sign_ne` |
| `Theorem2.lean` | Theorem 2 | `condExp_sub_mul_pow_of_hasCondDistrib`, `integral_sub_mul_pow_eq_sum_stirlingSecondAssoc2`, `tendsto_integral_sqrt_mul_div_sub_two_mul`, `tendsto_integral_sqrt_mul_div_sub_two_mul_add_one`, `theorem2`, `theorem2_poisson_deg_one`, `nonvacuity_theorem2`, `errata_the2_notation_rho_omission_ne` |
| `MultivariateLimits.lean` | Multivariate Section 2 | `mv_div_tendstoInMeasure`, `mv_div_tendstoInDistribution`, `mv_div_tendsto_joint_moments`, `mv_tendstoInDistribution_sqrt_mul_div_sub`, `tendsto_mgf_mv_sqrt_mul_div_sub`, `tendstoInDistribution_partial_mv_mixedPoisson`, `nonvacuity_multivariateLimits`, `errata_mv_exp_taylor_and_mgf_ne` |
