# Identification of the Residual Term in Multiplicative Self-Decomposition Using Fox $H$-Functions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Mohamed Erraoui and José Luís da Silva, *Identification of the residual term in multiplicative
self-decomposition using Fox $H$-functions* (`arXiv:2507.23467v2`).

## Source & Attribution

- **Title**: *Identification of the residual term in multiplicative self-decomposition using Fox $H$-functions*
- **Author(s)**: Mohamed Erraoui, José Luís da Silva
- **Copyright**: Copyright © 2025–2026 Mohamed Erraoui, José Luís da Silva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.23467 (`arXiv:2507.23467v2`, compiled from `Decomposition-exp-distribution-v8.tex`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Section-to-Module Map

| Paper Section (`arXiv:2507.23467v2`) | Lean Module | Key Declarations (`Papers.arxiv_2507_23467.*`) |
| :--- | :--- | :--- |
| Section 1 (Introduction; additive & multiplicative self-decomposability) | `Papers/arxiv-2507.23467/Defs.lean` | `ProbabilityTheory.IsSelfDecomposable`, `IsSelfDecomposable`, `IsMulSelfDecomposableLaw`, `IsMulSelfDecomposable`, `identDistrib_rpow_mul_iff_map_eq_mconv`, `isMulSelfDecomposableLaw_iff_isSelfDecomposable_map_log`, `isMulSelfDecomposable_iff_isSelfDecomposable_log` |
| Section 2 (Mellin transform, strip of analyticity, convolution, Mellin equivalence, Assumption `(H)`) | `Papers/arxiv-2507.23467/Defs.lean` | `realMellinConv`, `mellin_ofReal_realMellinConv`, `rpowPDFReal`, `mellin_ofReal_rpowPDFReal`, `IsMellinStripIntegrable`, `isMellinStripIntegrable_and_analyticOnNhd_of_isBigO`, `isMulSelfDecomposableLaw_iff_forall_exists_mellin_eq_div`, `mellin_eq_of_selfDecomp_strip` |
| Section 2 (Mainardi $M$-Wright density, special values, stable subordinator, subordination, Remark 2.1) | `Papers/arxiv-2507.23467/Mainardi.lean` | `mainardiPDFReal`, `mainardiMeasure`, `mainardi_one_half`, `mainardi_one_third`, `mainardiMeasure_one_half_eq_foldedNormalMeasure`, `mainardi_eq_mWright`, `map_rpow_neg_stableSubMeasure_eq_mainardiMeasure`, `integral_rpow_mul_mainardiPDFReal`, `integral_exp_neg_mul_mainardiPDFReal`, `mainardi_subordination`, `tendsto_mainardi_zero_limit`, `tendsto_mainardiMeasure_zero_weak`, `tendsto_mainardiProbabilityMeasure_zero` |
| Section 2 (Theorem 2.2, Remark 2.3, Proposition 2.4) | `Papers/arxiv-2507.23467/Exponential.lean` | `map_rpow_expMeasure_one_eq_weibullMeasure`, `expMeasure_selfDecomp_step`, `expMeasure_selfDecomp_step_weibull`, `identDistrib_exp_rpow_mul_mainardi`, `integral_exp_neg_mul_mittagLeffler_rpow_of_pos_le_one`, `integral_exp_neg_mul_mittagLeffler_zero_of_lt_one`, `not_summable_mittagLeffler_zero_of_one_le`, `hasLaw_expMeasure_one_of_selfDecomp`, `nonvacuity_hasLaw_expMeasure_one_of_selfDecomp` |
| Section 3 (Proposition 3.1, Theorem 3.2, Proposition 3.3) | `Papers/arxiv-2507.23467/GammaGaussian.lean` | `gammaResidualPDFReal`, `gammaResidualMeasure`, `gammaResidualPDFReal_pos`, `mellin_gammaResidualPDFReal`, `gammaMeasure_selfDecomp_step`, `identDistrib_gamma_rpow_mul_residual`, `hasLaw_gammaMeasure_of_selfDecomp`, `nonvacuity_hasLaw_gammaMeasure_of_selfDecomp` |
| Section 4 (Theorem 4.1, Proposition 4.2) | `Papers/arxiv-2507.23467/GammaGaussian.lean` | `map_abs_gaussianReal_eq_foldedNormalMeasure`, `map_sq_div_two_gaussianReal_eq_gammaMeasure`, `gaussianResidualPDFReal`, `map_gammaResidualMeasure_eq_gaussianResidualMeasure`, `absGaussian_selfDecomp_step`, `foldedNormalMeasure_zero_one_selfDecomp_step`, `identDistrib_abs_gaussian_rpow_mul`, `hasLaw_gaussianReal_of_symmetric_selfDecomp`, `hasLaw_gaussianReal_of_identDistrib_neg_selfDecomp`, `nonvacuity_hasLaw_gaussianReal_of_symmetric_selfDecomp` |
| Section 5 (Theorem 5.1, Proposition 5.2, special cases) | `Papers/arxiv-2507.23467/GeneralizedGamma.lean` | `genGammaPDFReal`, `genGammaMeasure` (`TauCeti.Probability.generalizedGammaMeasure`), `genGammaMeasure_weibull`, `genGammaMeasure_chi`, `genGammaMeasure_chiSquared`, `genGammaMeasure_rayleigh`, `ggResidualPDFReal`, `ggResidualMeasure`, `ggResidualPDFReal_eq_wright`, `generalizedGammaMeasure_selfDecomp_step`, `identDistrib_generalizedGammaMeasure_rpow_mul`, `hasLaw_generalizedGammaMeasure_of_selfDecomp`, `nonvacuity_hasLaw_genGammaMeasure_of_selfDecomp` |
| Section 6 (Discussion; Mellin inversion criterion) & errata counterexamples | `Papers/arxiv-2507.23467/GeneralizedGamma.lean` | `mellinInv_of_analyticOn_strip_quadratic_decay`, `integral_subordination_erratum_double`, `mainardi_subordination_erratum_counterexample`, `gg_foxH_wright_erratum_counterexample` |

## Formalization Notes

This file records mathematical discrepancies identified in the compiled LaTeX source
(`Decomposition-exp-distribution-v8.tex`, `arXiv:2507.23467v2`) during formalization. All three
discrepancies are minor, repairable typographical issues that do not affect the main
self-decomposition or characterization theorems of the paper.

### 1. Sign of the Jacobian Exponent in the Mainardi $M$-Wright Subordination Formula

- **Source location**: Section 2, `Decomposition-exp-distribution-v8.tex`,
  line 214 (`arXiv:2507.23467v2`).
- **Source statement**: For $0 < \alpha, \beta < 1$ and $x > 0$,
  $$M_{\alpha\beta}(x) = \int_0^\infty s^\alpha M_\alpha\!\left(\frac{x}{s^\alpha}\right) M_\beta(s)\,\mathrm{d}s.$$
- **Discrepancy**: The Jacobian factor from the multiplicative product $Y_\beta^\alpha Y_\alpha$
  is $s^{-\alpha}$, not $s^{+\alpha}$. Integrating the right-hand side as printed with respect to
  $x \in (0, \infty)$ gives
  $$\int_0^\infty \int_0^\infty s^\alpha M_\alpha\!\left(\frac{x}{s^\alpha}\right) M_\beta(s)\,\mathrm{d}s\,\mathrm{d}x
    = \int_0^\infty s^{2\alpha} M_\beta(s)\,\mathrm{d}s
    = \frac{\Gamma(2\alpha + 1)}{\Gamma(2\alpha\beta + 1)} > 1,$$
  whereas $\int_0^\infty M_{\alpha\beta}(x)\,\mathrm{d}x = 1$. In particular, at $\alpha = \beta = 1/2$,
  the printed right-hand side integrates over $(0, \infty)$ to $2 / \sqrt{\pi} \neq 1$.
- **Lean counterexample**: `Papers.arxiv_2507_23467.mainardi_subordination_erratum_counterexample`
  (and `Papers.arxiv_2507_23467.integral_subordination_erratum_double`) in
  `Papers/arxiv-2507.23467/GeneralizedGamma.lean`.
- **Repaired statement**: With the inverse Jacobian factor $s^{-\alpha}$,
  $$M_{\alpha\beta}(x) = \int_0^\infty s^{-\alpha} M_\alpha\!\left(\frac{x}{s^\alpha}\right) M_\beta(s)\,\mathrm{d}s \qquad (0 < \alpha, \beta < 1,\ x > 0),$$
  proved in `Papers.arxiv_2507_23467.mainardi_subordination` in
  `Papers/arxiv-2507.23467/Mainardi.lean`.

### 2. Boundary Series Divergence at $\beta = 0, t \ge 1$ in the Section 2 Laplace–Mittag-Leffler Remark

- **Source location**: Section 2, Remark 2.3 following Theorem 2.2,
  `Decomposition-exp-distribution-v8.tex`, lines 275–283 (`arXiv:2507.23467v2`).
- **Source statement**:
  $$\int_0^\infty \mathrm{e}^{-x} E_\beta(-x^\beta t)\,\mathrm{d}x = \frac{1}{1 + t}, \qquad \beta \ge 0,\ t \ge 0,$$
  where $E_\beta(-s) = \sum_{n=0}^\infty \frac{(-s)^n}{\Gamma(\beta n + 1)}$ is defined by the
  power series in Equation (7) (line 228).
- **Discrepancy**: At $\beta = 0$, $x^0 = 1$ and $\Gamma(0 \cdot n + 1) = 1$, so the defining
  Mittag-Leffler series reduces to the geometric series $\sum_{n=0}^\infty (-t)^n$, which diverges
  for every $t \ge 1$ (including $t = 1$).
- **Lean counterexample**: `Papers.arxiv_2507_23467.not_summable_mittagLeffler_zero_of_one_le`
  and `Papers.arxiv_2507_23467.not_summable_mittagLeffler_zero_at_one` in
  `Papers/arxiv-2507.23467/Exponential.lean`.
- **Repaired statement**: Under the power-series definition of $E_\beta$, the integral identity
  holds for all $0 < \beta \le 1$, $t \ge 0$ and for $\beta = 0$, $0 \le t < 1$, proved in
  `Papers.arxiv_2507_23467.integral_exp_neg_mul_mittagLeffler_rpow_of_pos_le_one` and
  `Papers.arxiv_2507_23467.integral_exp_neg_mul_mittagLeffler_zero_of_lt_one` in
  `Papers/arxiv-2507.23467/Exponential.lean`.

### 3. Missing Factor $b$ in the Generalized Gamma Fox $H$-to-Wright Series Expansion

- **Source location**: Section 5 (Generalized gamma distribution),
  `Decomposition-exp-distribution-v8.tex`, lines 527–529 (`arXiv:2507.23467v2`).
- **Source statement**: For $b > 0$, $a > -1$, $0 < \alpha < 1$, and $z > 0$,
  $$H_{1,1}^{1,0}\!\left(z\,\middle|\,\genfrac{}{}{0pt}{}{((a+1-\alpha)/b,\alpha/b)}{(a/b,1/b)}\right)
    = z^a \sum_{l=0}^\infty \frac{(-z^b)^l}{l!\,\Gamma(-l\alpha + (a+1)(1-\alpha)/b)}
    = z^a W_{-\alpha,(a+1)(1-\alpha)/b}(-z^b).$$
- **Discrepancy**: The simple poles of $\Gamma\bigl(\frac{a}{b} + \frac{1}{b} s\bigr)$ at
  $s_l = -(a + b l)$ have residue $b \cdot \frac{(-1)^l}{l!}$, not $\frac{(-1)^l}{l!}$. Omitting
  the factor $b$ scales the series by $1 / b$ whenever $b \neq 1$. In particular, at
  $a = 0, b = 2, \alpha = 1/2, z = 1$, the Fox $H$-function equals $2\,W_{-1/2, 1/4}(-1) > 0$,
  which is strictly different from $1^0 W_{-1/2, 1/4}(-1)$. Since $b > 0$, this omission does not
  affect nonnegativity or Theorem 5.1, which uses the properly normalized Fox
  $H$-function directly.
- **Lean counterexample**: `Papers.arxiv_2507_23467.gg_foxH_wright_erratum_counterexample` in
  `Papers/arxiv-2507.23467/GeneralizedGamma.lean`.
- **Repaired statement**: Including the residue Jacobian factor $b$,
  $$H_{1,1}^{1,0}\!\left(z\,\middle|\,\genfrac{}{}{0pt}{}{((a+1-\alpha)/b,\alpha/b)}{(a/b,1/b)}\right)
    = b\,z^a W_{-\alpha,(a+1)(1-\alpha)/b}(-z^b) \qquad (z > 0),$$
  used in `Papers.arxiv_2507_23467.ggResidualPDFReal_eq_wright` in
  `Papers/arxiv-2507.23467/GeneralizedGamma.lean` (via `Real.foxH1110_inv_lower`).
