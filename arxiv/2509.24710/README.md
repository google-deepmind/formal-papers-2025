# MAD: Manifold Attracted Diffusion (`arXiv:2509.24710v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory and inference algorithm in:

> Dennis Elbrächter, Giovanni S. Alberti, and Matteo Santacesaria,
> *"MAD: Manifold Attracted Diffusion"*,
> `arXiv:2509.24710v3` (Forty-third International Conference on Machine Learning, 2026).

All formalized definitions, lemmas, algorithmic derivations, and appendix results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *MAD: Manifold Attracted Diffusion*
- **Author(s)**: Dennis Elbrächter, Giovanni S. Alberti, Matteo Santacesaria
- **Copyright**: Copyright © 2026 Dennis Elbrächter, Giovanni S. Alberti, Matteo Santacesaria (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.24710 (`arXiv:2509.24710v3`); Forty-third International Conference on Machine Learning, 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Exponent sign in the small-time asymptotic condition for `m(t)` (`sec:implementation`, remark following `eq:correction_factor`, `arxiv-v2.tex`, `arXiv:2509.24710v3`)**: Following Equation (7) (`eq:correction_factor`), which defines $m(t_i) = (1 + \gamma(t_i) - b\gamma(t_i)/t_i^2)^{-1}$, the remark states that $\lim_{t \to 0} m(t) = 1$ as long as $\gamma(t_i) \in o(t_i^{-2})$. Because $\gamma(t)$ is divided by $t^2$ in $b\gamma(t)/t^2$, convergence of $m(t) \to 1$ as $t \to 0^+$ requires $\gamma(t) \in o(t^2)$ (exponent $+2$, corresponding to $p > 2$ under the schedule $a\gamma^{2/p} + b\gamma = t^2$ with $a, b > 0$), whereas any positive schedule $\gamma(t) \to 0$ automatically lies in $o(t^{-2})$ without ensuring $m(t) \to 1$. In `Papers/arxiv-2509.24710/Inference.lean`, we formalize explicit counterexamples (`tendsto_correctionFactor_two_counterexample`, `not_tendsto_correctionFactor_one_solveScheduleGamma_p_eq_one`, and the threshold sharpness witness `tendsto_correctionFactor_p_eq_two_counterexample` at $p = 2$) together with the sharp repair (`tendsto_correctionFactor_one_of_isLittleO_sq` under $\gamma(t) \in o(t^2)$ and `tendsto_correctionFactor_solveScheduleGamma_one_of_two_lt` for $p > 2$).

## Scope

- **Included**: Every mathematical definition, lemma, derivation, algorithm specification, and
  appendix proposition in `arXiv:2509.24710v3`:
  - Section 2 (`sec:background`): isotropic Gaussian kernels $g_\gamma$, positive $C^1$ densities
    $P(\mathbb{R}^d)$, continuity of the score operator $S \colon P(\mathbb{R}^d) \to C(\mathbb{R}^d, \mathbb{R}^d)$
    (`IsPositiveDensity.continuous_score`), denoiser $D(x,\sigma) = \sigma^2 S(p)(x) + x$,
    Gaussian-convolved densities $p_\sigma = p_0 * g_{\sigma^2} \in P(\mathbb{R}^d)$
    (`isPositiveDensity_measureGaussianConv`), the forward noising law $X_\sigma = X_0 + \mathcal{N}(0, \sigma^2 \mathbb{I})$,
    and the probability flow ODE.
  - Section 3 (`sec:concept`): regularized extended score $H_\gamma \colon M(\mathbb{R}^d) \to C(\mathbb{R}^d, \mathbb{R}^d)$
    (`continuous_regularizedExtendedScore`), domain $\widetilde{M}(\mathbb{R}^d)$ and limit operator
    $H_0$, unconditional consistency $H_0 p = S p$ on $P(\mathbb{R}^d)$ (Lemma 3.2, proved via
    smooth bump localization and Gaussian tail decay without extra boundedness assumptions),
    exact evaluation $H_\gamma \delta_\mu(x) = H_0 \delta_\mu(x) = -(x - \mu)$, $H_0 \delta_0 = S g_1$,
    weak convergence $g_\gamma \to \delta_0$ and discontinuity of any score extension at $\delta_0$
    in both arbitrary and weak topologies, and the Voronoi decomposition of $H_0 p$ for finite
    convex Dirac mixtures (Lemma 3.3, proved in both the piecewise form for distinct centers with
    $c_i > 0$ matching `lem:Dirac_mix` in `arxiv-v2.tex` and an injectivity-free unified form, together with
    Lebesgue nullity of Voronoi boundaries $\partial W_i$).
  - Section 4 (`sec:implementation`): convolution semigroup identity
    $S(p_{\sigma(t)} * g_\gamma) = S(p_{\sqrt{\sigma(t)^2 + \gamma}})$, standard and modified
    probability flow ODE Euler steps, reduction to standard Euler for $(a, b, m) = (1, 0, (1+\gamma)^{-1})$,
    the EDM schedule equation $a\gamma^{2/p} + b\gamma = t^2$ and unique positive root $\gamma(t)$,
    geometric contraction for Dirac delta trajectories under both standard and modified inference
    rules, derivation of the correction factor $m(t_i) = (1 + \gamma(t_i) - b\gamma(t_i)/t_i^2)^{-1}$
    and its small-time limit $\lim_{t \to 0^+} m(t) = 1$ (see `## Formalization Notes`), and the
    measurable finite-difference inference algorithm (Algorithm 1, `alg:main`).
  - Appendix A.1 (`sec:product`): product-measure factorization
    $H_0^{d_1 + d_2}(p_1 \otimes p_2)(x_1, x_2) = (H_0^{d_1} p_1(x_1), H_0^{d_2} p_2(x_2))$
    (Lemma A.1), rotation and translation equivariance of $S$, $H_\gamma$, and $H_0$,
    degenerate distributions supported on lower-dimensional affine subspaces
    $H_0^d(p_1 \otimes \delta_{d_2})(x_1, x_2) = (S^{d_1} p_1(x_1), -x_2)$, and the unconditional
    degenerate multivariate Gaussian score equivalence with
    $\mathcal{N}((\mu_1, 0), \operatorname{diag}(\Sigma_1, \mathbb{I}_{d_2}))$ on canonical
    `ProbabilityTheory.multivariateGaussian` and `TauCeti.Probability.multivariateGaussianPDFReal`.
- **Excluded**: Section 5 (`sec:numerics`) and Appendix A.3 (`sub:additionalnumerics`) report
  empirical image-generation and denoising experiments (2D Gaussian mixtures, FFHQ, AFHQv2,
  ImageNet, and EMPIAR-11618 Cryo-EM datasets) without mathematical theorem statements.

## Module Structure

- `Papers/arxiv-2509.24710.lean`: Root export module importing all submodules below.
- `Papers/arxiv-2509.24710/ExtendedScore.lean`: Probability flow ODE background, positive `C¹`
  densities $P(\mathbb{R}^d)$, continuous score $S$, denoiser $D$, regularized and limiting extended
  score operators $H_\gamma$ and $H_0$, topological discontinuity, and single Dirac delta results.
- `Papers/arxiv-2509.24710/GaussianConv.lean`: Isotropic Gaussian density $g_\gamma$ and weighted
  density $h_\gamma$ normalization, scaling identities, weak convergence $g_\gamma \to \delta_0$,
  and weak-topology score-extension discontinuity.
- `Papers/arxiv-2509.24710/GaussianConvCalculus.lean`: Spatial and variance parametric
  differentiation of $p * g_\gamma$, $P(\mathbb{R}^d)$ membership of $p * g_\gamma$, and spatial
  continuity of $H_\gamma(p)$.
- `Papers/arxiv-2509.24710/GaussianSemigroup.lean`: Gaussian convolution semigroup
  $S(p_\sigma * g_\gamma) = S(p_{\sqrt{\sigma^2 + \gamma}})$, canonical multivariate Gaussian
  density links, and the forward noising law $X_\sigma = X_0 + \mathcal{N}(0, \sigma^2 \mathbb{I})$.
- `Papers/arxiv-2509.24710/GaussianTail.lean`: Exponential tail decay bounds for off-ball Gaussian
  convolutions and their variance derivatives.
- `Papers/arxiv-2509.24710/DensityExtension.lean`: Smooth bump cutoff localization and unconditional
  proof of Lemma 3.2 ($H_0 p = S p$ for all $p \in P(\mathbb{R}^d)$).
- `Papers/arxiv-2509.24710/VoronoiRegion.lean`: Finite Dirac mixtures, canonical `Metric.voronoiCell`
  regions $W_i$, piecewise weights $z_i$, and Lebesgue nullity of $\partial W_i$.
- `Papers/arxiv-2509.24710/DiracMixture.lean`: Proof of Lemma 3.3 ($H_0(\sum_i c_i \delta_{\mu_i})$)
  in both unified and piecewise Voronoi forms, plus non-injective and two-center witnesses.
- `Papers/arxiv-2509.24710/Schedule.lean`: Standard and modified Euler steps, EDM schedule
  reduction $a\gamma^{2/p} + b\gamma = t^2$, unique root $\gamma(t)$, and chain-rule simplification.
- `Papers/arxiv-2509.24710/Inference.lean`: Dirac trajectory geometric contraction, correction
  factor $m(t_i)$ derivation, small-time asymptotics ($\gamma(t) \in o(t^2)$ vs. $o(t^{-2})$),
  and $p > 2$ threshold sharpness witnesses.
- `Papers/arxiv-2509.24710/Algorithm.lean`: Finite-difference score derivative, `madAlgorithmStep`,
  `madInferenceLoop`, measurability, and output probability law `madInferenceLaw` (Algorithm 1).
- `Papers/arxiv-2509.24710/ProductMeasure.lean`: Coordinate splitting, product-measure factorization
  of $H_0$ (Lemma A.1), and rotation/translation equivariance of $S$, $H_\gamma$, and $H_0$.
- `Papers/arxiv-2509.24710/DegenerateGaussian.lean`: Affine-subspace degenerate distributions
  $p_1 \otimes \delta_{d_2}$ and unconditional degenerate multivariate Gaussian score identities.
