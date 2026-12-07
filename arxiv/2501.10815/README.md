# Formalization of *An Interpretable Measure for Quantifying Predictive Dependence between Continuous Random Variables -- Extended Version* (`arXiv:2501.10815v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source inspected: `main.tex` (`arXiv:2501.10815v1`).

### 1. Small-Noise Direction of Asymmetry in the Quadratic-Gaussian Illustration (Section 4, Property P4)

- **Compiled location**: `main.tex`, line 282 (Section 4, "Properties of $\alpha$", **P4**).
- **Source statement**: Property **P4** states that PREDEP is asymmetric and illustrates this using
  $X \sim \mathcal{U}(-1, 1)$ and $(Y \mid X = x) = x^2 + \epsilon$ with
  $\epsilon \sim \mathcal{N}(0, \sigma^2)$ and $\sigma \approx 0$, reporting
  $\alpha_{Y \mid X} = 0.913 > 0.696 = \alpha_{X \mid Y}$.
- **Formalization note**: The core statement of **P4** — that continuous PREDEP is asymmetric
  ($\alpha_{Y \mid X} \ne \alpha_{X \mid Y}$) — holds, as does the absolute conditional-rate
  intuition $S_{X \mid Y}(\sigma) < S_{Y \mid X}(\sigma)$ for small $\sigma > 0$. However, for the
  exact population density $f_\sigma(x, y) = \frac{1}{2} \mathbf{1}_{(-1, 1)}(x) \,
  \phi_{x^2, \sigma^2}(y)$ (`Papers.arxiv_2501_10815.quadraticGaussianPDF`), the stationary point
  of $x \mapsto x^2$ at $x = 0$ induces a $1 / (2 \sqrt{y})$ singularity in the noiseless law of
  $X^2$ near $y = 0$, causing the unconditional quadratic Rényi integral $S_Y(\sigma)$ to grow at
  least logarithmically ($\ge c_1^2 \log(1 / (2 \sigma))$) as $\sigma \to 0^+$ while $S_X = 1 / 2$
  remains constant. Since $S_{Y \mid X}(\sigma) = (2 \sigma \sqrt{\pi})^{-1}$ and
  $S_{X \mid Y}(\sigma) \ge c_0 / \sigma$, the normalized population PREDEP scores satisfy the
  reverse strict inequality
  $$\alpha_{Y \mid X}(f_\sigma) < \alpha_{X \mid Y}(f_\sigma)$$
  for all sufficiently small $\sigma > 0$ (whereas in finite-sample estimation via Algorithm 1,
  standard kernel bandwidth rules oversmooth the bimodal conditional law of $X \mid Y = y$ near
  $\pm \sqrt{y}$, lowering the empirical estimate of $\alpha_{X \mid Y}$).
- **Counterexample and repair (`Papers/arxiv_2501_10815/AsymmetryExample.lean`)**:
  - `Papers.arxiv_2501_10815.hasBivariatePDF_quadraticGaussian` and
    `Papers.arxiv_2501_10815.isProbabilityMeasure_quadraticGaussianMeasure`: instantiate the
    exact continuous joint distribution $X \sim \mathcal{U}(-1, 1)$,
    $Y \mid X = x \sim \mathcal{N}(x^2, \sigma^2)$ on $\mathbb{R}^2$ for all $\sigma > 0$.
  - `Papers.arxiv_2501_10815.predep_lt_predepSwap_quadraticGaussianPDF_of_lt`,
    `Papers.arxiv_2501_10815.eventually_predep_lt_predepSwap_quadraticGaussianPDF`, and
    `Papers.arxiv_2501_10815.predep_lt_predepSwap_quadraticGaussianWitness`: prove under all
    standing assumptions that $\alpha_{Y \mid X}(f_\sigma) < \alpha_{X \mid Y}(f_\sigma)$ (and in
    particular $\alpha_{Y \mid X}(f_\sigma) \ne \alpha_{X \mid Y}(f_\sigma)$) for every
    $0 < \sigma <$ `quadraticGaussianThreshold`, including at the explicit positive parameter
    `quadraticGaussianWitness`.
  - `Papers.arxiv_2501_10815.predepSwap_lt_predep_twoToOneBlockPDF` and
    `Papers.arxiv_2501_10815.predep_ne_predepSwap_twoToOneBlockPDF`: prove strict forward
    asymmetry $\alpha_{X \mid Y} = 4 / 9 < 1 / 2 = \alpha_{Y \mid X}$ on a genuine two-to-one
    continuous bivariate probability density (`twoToOneBlockPDF`) without a stationary-point
    marginal singularity.

## Source & Attribution

- **Title**: *An Interpretable Measure for Quantifying Predictive Dependence between Continuous Random Variables -- Extended Version*
- **Author(s)**: Renato Assunção, Flávio Figueiredo, Francisco N. Tinoco Júnior, Léo M. de Sá-Freire, Fábio Silva
- **Copyright**: Copyright © 2025 Renato Assunção, Flávio Figueiredo, Francisco N. Tinoco Júnior, Léo M. de Sá-Freire, Fábio Silva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.10815 (`arXiv:2501.10815v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every mathematical definition, derivation, property, estimator construction, and analytical or
copula distribution in compiled `arXiv:2501.10815v1` (`main.tex`) is
formalized inside `namespace Papers.arxiv_2501_10815` and verified under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproved
conjecture or preprint hypotheses:

- **Formalized mathematical content**:
  1. Discrete contingency-table foundations of Goodman–Kruskal $\tau_b$ (Section 3 and Appendix A),
     including $[0, 1]$ bounds, statistical independence ($\tau_b = 0$) and deterministic column
     concentration ($\tau_b = 1$) characterizations, maximization of unconditional assignment error
     $A$ by uniform row marginals, scale invariance under positive multiples $M > 0$ contrasted
     with linear scaling of Pearson's $\chi^2$, and the asymmetric $3 \times 5$ Table 2 witness
     ($\tau_b(Y \mid X) = 1$, $\tau_b(X \mid Y) = 1 / 2$).
  2. Regular grid discretization rates $A(\Delta_y)$ and $B(\Delta_y, \Delta_x)$, Cauchy–Schwarz
     domination bounds, and zero-mesh convergence $A(\Delta_y) \to S_Y$,
     $B(\Delta_y, \Delta_x) \to S_{Y \mid X}$, and grid PREDEP convergence to $\alpha_{Y \mid X}$
     (Section 3, Equations (3.1)–(3.3)).
  3. Continuous marginal and conditional prediction rates $S_Y = \int f_Y(y)^2\,dy =
     \mathbb{E}[f_Y(Y)]$ and $S_{Y \mid X} = \int (\int f_{Y \mid X}(y \mid x)^2\,dy) f_X(x)\,dx =
     \mathbb{E}[f_{Y \mid X}(Y \mid X)]$ and PREDEP $\alpha_{Y \mid X} = (S_{Y \mid X} - S_Y) /
     S_{Y \mid X}$ in both real $L^2$ (`predep`) and extended-real `ℝ≥0∞` (`predepENN`) forms.
  4. Properties **P1** ($0 < S_Y \le S_{Y \mid X}$ and $\alpha_{Y \mid X} \in [0, 1]$, via both
     Tonelli/Cauchy–Schwarz in `ℝ≥0∞` and the Appendix C squared-difference integral identity),
     **P2** ($\alpha_{Y \mid X} = 0 \iff X \perp Y$, including the Appendix C quotient-integral
     formula), **P3** ($S_Y = \exp(-H_2(f_Y))$ in terms of quadratic Rényi differential entropy,
     plus the density $f(x) = 3 x^{-4}$ on $[1, \infty)$ with $H_2(f) = -\log(9 / 7) \in
     (-0.252, -0.251) < 0$), and **P4** (directional asymmetry $\alpha_{Y \mid X} \ne
     \alpha_{X \mid Y}$; see also `## Formalization Notes` regarding the small-$\sigma$ ordering on the
     quadratic-Gaussian distribution of Section 4).
  5. Analytical bivariate Gaussian and planar annulus models (Section 4 and Appendix C, Figure 2):
     $\alpha_{Y \mid X} = \alpha_{X \mid Y} = 1 - \sqrt{1 - \rho^2}$ and
     $I(X, Y) = -\frac{1}{2} \log(1 - \rho^2) = -\log(1 - \alpha)$ for `multivariateGaussian`, and
     $\rho(X, Y) = 0$ alongside $\neg (X \perp Y)$ and $0 < \alpha_{Y \mid X} = \alpha_{X \mid Y}
     < 1$ on the uniform planar annulus $\{r_1^2 \le x^2 + y^2 \le r_2^2\}$ (including both
     $(r_1, r_2) = (\sqrt{3 / 4}, 1)$ and $(3 / 4, 1)$).
  6. Independent-difference convolution density $f_W(w) = \int f_Y(y - w) f_Y(y)\,dy$ for
     $W = Y_1 - Y_2$ satisfying $f_W(0) = S_Y$, the binned bootstrap Parzen–Rosenblatt KDE
     estimator of Section 5 and Appendix B (Algorithm 1), and asymptotic unbiasedness of the
     marginal KDE rate estimator as bandwidth $h \to 0^+$.
  7. Bivariate Clayton copula density ($\theta > 0$, Appendix D), probability-measure realization of
     `ProbabilityTheory.Copula.clayton`, divergence of the conditional quadratic Rényi integral
     $S_{V \mid U}^{\mathrm{ext}} = \top$ and saturation $\alpha_{V \mid U}^{\mathrm{ext}} = 1$ for
     all $\theta > 0$, contrasted with $\alpha = 0$ at the $\theta = 0$ independence copula limit.
- **Empirical / non-theorem boundary**: Empirical benchmark plots, Monte Carlo noise curves,
  hierarchical-clustering heuristics, and numerical comparisons on synthetic benchmarks and the
  96,980-pair World Health Organization indicator dataset (Section 6 and Appendix E) are empirical
  studies rather than mathematical theorems and are not formalized.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2501_10815.lean` | Top-level umbrella re-exporting all formalization modules |
| `Papers/arxiv_2501_10815/Defs.lean` | Marginal densities, real and `ℝ≥0∞` prediction rates and PREDEP, and Algorithm 1 empirical bootstrap KDE estimator |
| `Papers/arxiv_2501_10815/GoodmanKruskal.lean` | Contingency tables, Goodman–Kruskal $\tau_b \in [0, 1]$, extremal and independence characterizations, scale invariance vs. $\chi^2$, and Table 2 asymmetry witness |
| `Papers/arxiv_2501_10815/PropertiesP1.lean` | Expectation and conditional-expectation representations of $S_Y$ and $S_{Y \mid X}$, squared-difference decomposition, and Property P1 |
| `Papers/arxiv_2501_10815/PropertiesP2P3.lean` | Property P2 ($\alpha = 0 \iff X \perp Y$) and Property P3 (quadratic Rényi differential entropy and $3 x^{-4}$ negative-entropy example) |
| `Papers/arxiv_2501_10815/GridMarginalAndConvolution.lean` | Regular grid bins, $A(\Delta_y) \to S_Y$, convolution density $f_W(0) = S_Y$ for $W = Y_1 - Y_2$, and KDE asymptotic unbiasedness |
| `Papers/arxiv_2501_10815/GridConditionalBounds.lean` | Grid cell/column probabilities and Cauchy–Schwarz domination bounds $B(\Delta_y, \Delta_x) \le S_{Y \mid X}$ |
| `Papers/arxiv_2501_10815/GridConditionalLimit.lean` | Zero-mesh convergence $B(\Delta_y, \Delta_x) \to S_{Y \mid X}$ and grid PREDEP convergence to $\alpha_{Y \mid X}$ |
| `Papers/arxiv_2501_10815/BivariateGaussian.lean` | Bivariate Gaussian densities, $\alpha = 1 - \sqrt{1 - \rho^2}$, `multivariateGaussian` bridge, Pearson correlation, and mutual information identity |
| `Papers/arxiv_2501_10815/AnnulusExample.lean` | Uniform planar annulus distribution: $\rho(X, Y) = 0$, non-independence, exact $S_{Y \mid X}$, and $0 < \alpha_{Y \mid X} = \alpha_{X \mid Y} < 1$ |
| `Papers/arxiv_2501_10815/AsymmetryExample.lean` | Property P4 asymmetry on a closed-form two-to-one continuous block density ($\alpha_{Y \mid X} > \alpha_{X \mid Y}$) and small-$\sigma$ analysis of the quadratic-Gaussian model |
| `Papers/arxiv_2501_10815/ClaytonCopula.lean` | Clayton copula density ($\theta > 0$), `Copula.clayton` realization, $\alpha^{\mathrm{ext}} = 1$ saturation, and $\theta = 0$ independence contrast |
