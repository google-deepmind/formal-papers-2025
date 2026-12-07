# Distributions based on Stable Mixtures and Gamma-Stable Convolutions (`arXiv:2507.06665v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nomvelo Karabo Sibisi, *"Distributions based on Stable Mixtures and Gamma-Stable Convolutions"*, `arXiv:2507.06665` (`v1`, 2025-07-09). All declarations reside strictly inside `namespace Papers.arxiv_2507_06665` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without extra axioms.

## Formalization Notes

The notes below record formalization notes and domain-convention clarifications identified while formalizing Nomvelo Karabo Sibisi, *"Distributions based on Stable Mixtures and Gamma-Stable Convolutions"*, `arXiv:2507.06665v1` (2025-07-09).

### 1. Moment-Growth and Regime Conditions for Pollard's Mixture Series

- **Compiled locations (`arXiv:2507.06665v1`)**: Section 1 (Eq. (3)), Section 3 Corollary 1 (Eq. (25)), Section 6 Proposition 4(3) (Eq. (41)), and Section 7 Proposition 6(3).
- **Note**:
  1. In Corollary 1 (Eq. (25); introduced in Section 1, Eq. (3)), the mixture density $h_\alpha(t \mid z) = \int_0^\infty f_\alpha(t \mid z u)\,dF(u)$ is equated with the termwise series
     $$-\frac{1}{\pi} \sum_{k=1}^{\infty} \frac{(-z)^k}{k!} \sin(\pi \alpha k)\,\frac{\Gamma(\alpha k + 1)}{t^{\alpha k + 1}}\,\mu_k$$
     under the sole hypothesis that $F$ possesses finite moments $\{\mu_k\}_{k \ge 0}$ of all orders. Without a growth bound on $\{\mu_k\}$, Fubini's theorem does not apply and the series need not converge. For the standard exponential distribution $F = \mathrm{Gamma}(1, 1)$ ($\mu_k = k!$) and $\alpha = 1/2$, the odd-index terms have magnitude $\pi^{-1}(z / t^{3/2})(z^2 / t)^n \Gamma(n + 3/2)$, so the partial sums fail to converge for every $z > 0$ and $t > 0$.
  2. In Proposition 4(3) (Eq. (41)) and Proposition 6(3), the same moment series with index $\sigma \in (0, 1)$ and Mittag-Leffler moments $\mu_k = \frac{\Gamma(b)\Gamma(c+k)}{\Gamma(c)\Gamma(\alpha k + b)}$ is stated for all $0 < \sigma < 1$, $0 < \alpha < 1$, $z > 0$, and $t > 0$. By Gamma-ratio asymptotics, the series converges unconditionally for all $z, t > 0$ when $0 < \sigma < \alpha < 1$ and on the open regime $0 < z < t^\alpha$ when $\sigma = \alpha$, whereas for $\sigma > \alpha$ or $\sigma = \alpha$ with $t^\alpha \le z$ the partial sums can diverge.
- **Formalized counterexamples and repairs**:
  - **Counterexamples**:
    - `not_tendsto_partialSums_pollardMixtureSeriesTerm_gammaMeasure_one_one` (`Papers/arxiv_2507_06665/StableMixtures.lean`): proves that for $F = \mathrm{Gamma}(1, 1)$ and $\alpha = 1/2$, the partial sums of Eq. (25) do not converge for any $z > 0$ and $t > 0$.
    - `not_tendsto_partialSums_pollardMixtureSeriesTerm_gammaRatioMoment_half_of_le` and `not_tendsto_partialSums_pollardMixtureSeriesTerm_gammaRatioMoment_quarter_half` (`Papers/arxiv_2507_06665/MixtureSeries.lean`): prove divergence of the Mittag-Leffler Pollard series at $\sigma = \alpha = 1/2$ ($b = c = 1$, i.e., $\mathrm{ML}(1/2, 0)$) for all $0 < t \le z^2$, and at $(\alpha, \sigma) = (1/4, 1/2)$ ($b = c = 1$) for all $z > 0$ and $t > 0$.
  - **Repairs**:
    - `hasSum_stableMixturePDFReal_pollard_nat_add_one` and `hasSum_stableMixturePDFReal_pollard_nat_add_one_of_bounded` (`Papers/arxiv_2507_06665/StableMixtures.lean`) establish the series under unsigned majorant summability and unconditionally for bounded-support positive mixing measures.
    - `hasSum_mlMixturePDFReal_pollard_of_lt` / `hasSum_mlMixturePDFReal_pollard_of_eq` (`Papers/arxiv_2507_06665/LampertiLaws.lean`) and `hasSum_mlFourMixturePDFReal_pollard_of_lt` / `hasSum_mlFourMixturePDFReal_pollard_of_eq` (`Papers/arxiv_2507_06665/GeneralisedMittagLeffler.lean`) establish the Mittag-Leffler moment series in the subcritical regime $0 < \sigma < \alpha < 1$ (for all $z, t > 0$) and the critical regime $\sigma = \alpha$ (for $0 < z < t^\alpha$).
    - `stableMixturePDFReal_eq_im_div_cpow_of_gammaRatioMoment` (`Papers/arxiv_2507_06665/MixtureSeries.lean`) and `mlFourMixturePDFReal_one_sub_eq_im_div_cpow` (`Papers/arxiv_2507_06665/GeneralisedMittagLeffler.lean`) prove the closed-form complex-power density identity globally for all $z > 0$ and $t > 0$ via analytic continuation across the boundary $t^\alpha = z$.

### 2. Typographical and Domain-Convention Notes

- **Integrand variable in Eq. (23) (Section 2.5)**: The intermediate integral is printed as $\frac{1}{\Gamma(1 - \alpha)} \int_0^u (u - v)^{-\alpha} f_\alpha(u \mid z)\,dv$, writing $f_\alpha(u \mid z)$ inside the $dv$-integral instead of the convolution integrand $f_\alpha(v \mid z)$ from Eq. (21). `integral_sub_rpow_neg_mul_posStablePDFReal` and `powerStableConv_one_sub_eq` (`Papers/arxiv_2507_06665/GammaStableConv.lean`) formalize the intended convolution integrand $f_\alpha(v \mid z)$.
- **Convergence bound in Appendix A (Laplace transform of the three-parameter Mittag-Leffler function)**: The termwise binomial expansion for $\int_0^\infty e^{-s x} x^{\beta - 1} E^\gamma_{\alpha, \beta}(-\lambda x^\alpha)\,dx$ requires $s > 0$ and $\lambda < s^\alpha$ at general $\alpha > 0$; both hypotheses are stated explicitly in `integral_exp_neg_mul_rpow_prabhakar_neg` (`Papers/arxiv_2507_06665/StablePollard.lean`).
- **Ambient parameter domains**:
  - In Eq. (17) (Section 2.4), the continuous density formula $p_\alpha(t) = f_\alpha(t^{-1/\alpha}) t^{-1/\alpha - 1} / \alpha$ applies to $0 < \alpha < 1$ (`MittagLefflerLaws.lean`).
  - In Eq. (49) (Section 7), the boundary reduction $p_{\alpha, \theta}(t \mid \beta, \beta / \alpha) = p_{\alpha, \beta + \theta}(t)$ holds on the ambient parameter domain $\beta + \theta > 0$ where $\Gamma(\beta + \theta)$ is finite and nonzero (`GeneralisedMittagLeffler.lean`).

## Source & Attribution

- **Title**: *Distributions based on Stable Mixtures and Gamma-Stable Convolutions*
- **Author(s)**: Nomvelo Karabo Sibisi
- **Copyright**: Copyright © 2025 Nomvelo Karabo Sibisi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.06665 (`arXiv:2507.06665v1`, submitted 2025-07-09); arXiv `math.PR` (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Scope**: Formalizes the mathematical definitions, integral representations, Laplace transforms, infinite-series expansions, distributional product/ratio identities, Markov-chain stationarity, and special-case reductions across Sections 1–7 and Appendix A of `arXiv:2507.06665v1`.
- **Axioms**: Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Where the source paper's unrestricted moment-series expansion requires moment-growth or parameter-regime hypotheses for convergence, the sharp convergence regimes are proved unconditionally and explicit counterexamples are formalized for the divergent regimes (see `## Formalization Notes`).
- **Canonical carriers**: Built directly on `Mathlib` and `TauCeti` probability measures and densities (`ProbabilityTheory.gammaMeasure`, `ProbabilityTheory.betaMeasure`, `ProbabilityTheory.HasLaw`, `ProbabilityTheory.IndepFun`, `MeasureTheory.Measure.conv`, `Mathlib.Analysis.Analytic.Basic`) and `PaperLib` special functions, subordinators, fractional integrals, Laplace uniqueness, and conditional density kernels (`Real.mittagLefflerOne`, `Real.prabhakar`, `Complex.prabhakar`, `ProbabilityTheory.stableSubMeasure`, `ProbabilityTheory.stableSubDensity`, `MeasureTheory.riemannLiouvilleIntegral`, `ProbabilityTheory.condDensityKernel`).

## Module Map

- [`Papers/arxiv_2507_06665.lean`](Papers/arxiv_2507_06665/Umbrella.lean): Root umbrella module re-exporting all nine formalization modules inside `namespace Papers.arxiv_2507_06665`.
- [`GammaBetaPrelim.lean`](Papers/arxiv_2507_06665/GammaBetaPrelim.lean): Gamma power kernels, shifted power kernels, and Beta product-of-random-variables density identities (Sections 2.1–2.2).
- [`StablePollard.lean`](Papers/arxiv_2507_06665/StablePollard.lean): Prabhakar series and Laplace transform identities (Appendix A) and one-sided $\alpha$-stable densities, Laplace transforms, scale relations, Pollard integral and series representations, and the $\alpha = 1/2$ Lévy specialization (Section 2.3).
- [`StableMixtures.lean`](Papers/arxiv_2507_06665/StableMixtures.lean): Positive stable scale mixtures $h_\alpha(t \mid z) = \int_{(0, \infty)} f_\alpha(t \mid z u)\,dF(u)$, the product law $S_{\alpha; z} U^{1/\alpha}$ and Laplace transform (Section 1 & Section 3 Theorem 1), Pollard moment-series convergence under majorant summability or bounded mixing support (Corollary 1), and an exponential-mixing divergence counterexample.
- [`GammaStableConv.lean`](Papers/arxiv_2507_06665/GammaStableConv.lean): Gamma-stable (power-stable) convolutions $\{\rho_\nu \star f_\alpha(\cdot \mid z)\}(u)$, identification with left-sided Riemann–Liouville fractional integrals, Laplace derivative identity at $\nu = 1 - \alpha$, and the three scale-kernel representations (Section 1.2, Section 2.5, and Section 3 Theorem 2).
- [`MixtureSeries.lean`](Papers/arxiv_2507_06665/MixtureSeries.lean): Real-analyticity on $(0, \infty)$ of positive stable scale mixtures, Gamma-ratio Pollard moment-series trichotomy (subcritical convergence, critical convergence for $z < t^\alpha$, and supercritical/boundary divergence counterexamples), and closed-form complex-power and rational Lamperti formulas.
- [`LinnikLaws.lean`](Papers/arxiv_2507_06665/LinnikLaws.lean): Generalised positive Linnik distributions as Gamma-scale stable mixtures (Section 4 Proposition 1 and Remark 1) and power-Linnik convolutions with three-parameter Prabhakar Laplace transforms (Lemma 1 and Remark 2).
- [`MittagLefflerLaws.lean`](Papers/arxiv_2507_06665/MittagLefflerLaws.lean): One- and two-parameter Mittag-Leffler laws $\mathrm{ML}(\alpha)$ and $\mathrm{ML}(\alpha, \theta)$, inverse-power stable law $S_{\alpha; 1}^{-\alpha}$, convolution densities and moments (Section 2.4 and Section 5 Proposition 2), the $\theta \mapsto \theta + 1$ Beta-product recursion (Proposition 3), and the time-homogeneous Mittag-Leffler Markov chain (Section 5.1 Lemma 2).
- [`LampertiLaws.lean`](Papers/arxiv_2507_06665/LampertiLaws.lean): Mittag-Leffler scale mixtures $H_{\alpha, \theta; \sigma}(z)$ (Section 6 Proposition 4), James's polynomially-tilted stable laws $S_{\alpha, \theta} \overset{d}{=} M_{\alpha, \theta}^{-1/\alpha}$ and ratio laws $S_{\alpha; z} / S_{\alpha, \theta}$, rational Lamperti, warped Beta-Lamperti, and scale-marginal laws (Section 6.1), and Bondesson's Thorin density and Stieltjes transform (Remark 3).
- [`GeneralisedMittagLeffler.lean`](Papers/arxiv_2507_06665/GeneralisedMittagLeffler.lean): Four-parameter Mittag-Leffler distributions $\mathrm{ML}(\alpha, \theta \mid \beta, \gamma)$, raw moments, boundary reductions, Beta-product decompositions (Section 7 Proposition 5 and Remark 4), scale-mixture laws (Proposition 6 and Remark 5), and generalized Lamperti-type densities at $\beta + \theta = 1$ (Section 7.1 Proposition 7).
- `## Formalization Notes`: Formalization notes and domain-convention notes identified during formalization.
