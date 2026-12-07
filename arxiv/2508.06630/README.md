# Generating Voronoi Cells with a Given Size Distribution (`arXiv:2508.06630v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, probability density and moment formulas,
continuous and discrete nonlinear log-least-squares optimization problems, numerical collocation
configurations, and planar Euclidean Voronoi and subdomain mixing constructions from Georg Stadler
and Gonzalo G. De Diego, *"A note on generating Voronoi cells with a given size distribution"*
(`arXiv:2508.06630v1`, submitted 2025-08-08).

## Source & Attribution

- **Title**: *A note on generating Voronoi cells with a given size distribution*
- **Author(s)**: Georg Stadler, Gonzalo G. De Diego
- **Copyright**: Copyright © 2025 Georg Stadler, Gonzalo G. De Diego (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.06630 (`arXiv:2508.06630v1`, formalized version `arXiv:2508.06630v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live in `namespace Papers.arxiv_2508_06630` and are proved in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Analytical and geometric content formalized**:
  - Section 1: Two-parameter Gamma model $f(y) = \frac{b^a}{\Gamma(a)} y^{a-1} \exp(-b y)$ and its
    $s$-scaled density $f_s(y) = \frac{b^a}{s\Gamma(a)} (y/s)^{a-1} \exp(-b y / s)$, formalized directly
    via Mathlib's `ProbabilityTheory.gammaPDFReal`, `ProbabilityTheory.gammaMeasure`, and
    `TauCeti.Probability`, unit probability normalization on $(0, \infty)$, exact expectations $a / b$
    and $(a / b) s$ (with iff characterizations of $\mathcal{E}[f] = 1$ and $\mathcal{E}[f_s] = s$
    via $a = b$), mode bound, pushforward measure identity, and exact planar Euclidean Voronoi
    cell-area conservation (`MeasureTheory.voronoiCellIn`) showing that $N$ distinct sites in a
    measurable planar domain $\Omega \subseteq \mathbb{R}^2$ of area $s N$ have exact mean cell
    area $s$.
  - Section 2: Target power-law densities $f^{\mathrm{tar}}(y) = C y^{-m}$ and their logarithmic
    representation $\log f^{\mathrm{tar}}(y) = \log C - m \log y$, area-fraction vectors on
    `Convexity.StdSimplex ℝ (Fin K)`, the scale-weighted Voronoi cell-count mixture
    $f(\alpha; y) = \sum_{i=1}^K (\alpha_i / s_i) f_{s_i}(y)$ (strict positivity on $(0, \infty)$,
    total cell-count density $\sum_i \alpha_i / s_i$, total area moment $a / b$, normalized PDF),
    the continuous $L^2$ logarithmic objective on compact intervals $[y_{\min}, y_{\max}] \subseteq (0, \infty)$
    (`ContinuousLeastSquares`), and the discrete weighted nonlinear least-squares problem over
    $A \ge 0$ and $\alpha \in \Delta^{K-1}$ (`LeastSquares`), together with closed-form optimal
    intercepts, exact orthogonal quadratic decompositions in $A$, log-concavity on the simplex,
    dominated-convergence continuity, and Weierstrass global minimizer existence.
  - Section 3: Exact dyadic scale vectors, collocation target vectors, unit quadrature weights, and
    rational reported area-fraction vectors for the four-scale and five-scale examples, existence of
    continuous and discrete global least-squares minimizers for the Section 3 configurations,
    zero-extension equivalence (`extendAlphaZero`) when the finest scale weight vanishes ($\alpha_5 = 0$),
    and monotone improvement of the optimal objective when extending the scale vector.
  - Section 4: Planar Euclidean Voronoi cells in `EuclideanSpace ℝ (Fin 2)` via
    `MeasureTheory.voronoiCellIn` and `Metric.voronoiCell` (half-space characterization, convexity on
    convex domains, Lebesgue-null perpendicular bisectors, finite additivity), measurable
    $K$-subdomain area-fraction partitions (simplex necessity, explicit rectangular strip
    construction on `Metric.planarRect`, derivation of `voronoiMixtureDensity` from subdomain
    expected point counts), equal-area $M$-subdomain grid assignments, invariance under arbitrary
    spatial shuffling permutations, and an explicit $20 \times 20 = 400$-subdomain grid realization
    of the Example 1 area-fraction vector $(0.48, 0.10, 0.145, 0.275)$ with exact cell counts
    $(192, 40, 58, 110)$.
- **Numerical illustrations outside deductive scope**:
  - Empirical two-parameter curve-fitting to $10^6$–$10^7$-point Poisson–Voronoi simulations cited
    from Ferenc and Néda (2007), iterative finite-difference `fmincon` trajectories used in MATLAB
    to obtain rounded numerical approximations, and the plotted Monte Carlo histograms in
    Figures 1–3 are empirical/numerical illustrations rather than deductive theorems.

## Module Structure

| Module | Source Coverage | Summary |
| :--- | :--- | :--- |
| `Papers/arxiv_2508_06630/Defs.lean` | Sections 1–3 | Shared definitions, unfolding equations, numerical problem data on `Convexity.StdSimplex`, and continuous/discrete log-least-squares objectives and optimal intercepts. |
| `Papers/arxiv_2508_06630/ScaledGamma.lean` | Sections 1–3 | Unit and $s$-scaled Gamma Voronoi densities, Mathlib `ProbabilityTheory.gammaPDFReal` and `TauCeti.Probability` measure bridge, exact expectations and parameter characterizations, target power-law log identities, simplex area-fraction mixtures, and Section 3 parameter properties. |
| `Papers/arxiv_2508_06630/ContinuousLeastSquares.lean` | Sections 2–3 (continuous objective) | Compact-interval integrability, orthogonal quadratic decomposition around `continuousUnconstrainedIntercept`, constrained intercept characterization, dominated-convergence continuity on `Convexity.StdSimplex`, Weierstrass global minimizer existence, and Example 1 continuous existence. |
| `Papers/arxiv_2508_06630/LeastSquares.lean` | Sections 2–3 | Discrete weighted log-least-squares objective, log-concavity on `Convexity.StdSimplex`, closed-form constrained and unconstrained intercepts, quadratic decomposition, Weierstrass global minimizer existence, and Section 3 example and scale-extension theorems. |
| `Papers/arxiv_2508_06630/VoronoiRealization.lean` | Section 1 & Section 4 | Planar Euclidean Voronoi cells via `MeasureTheory.voronoiCellIn` and `Metric.voronoiCell`, bisector measure-zero proofs, mean Voronoi cell area laws, area-fraction subdomain partitions on `Metric.planarRect`, shuffling-invariant equal-area grid mixing, and the $20 \times 20 = 400$-cell Example 1 realization. |
| `Papers/arxiv_2508_06630.lean` | Full paper | Top-level umbrella re-exporting all modules. |

## Formalization Notes

Two minor parameter-condition discrepancies observed in `arXiv:2508.06630v1`
(`voronoi-size.tex`) are formalized with exact analytical formulas,
sharp `iff` characterizations, and compiling counterexamples in `Papers.arxiv_2508_06630.ScaledGamma`:

1. **Exact expectation of the two-parameter Gamma model**:
   - **Compiled source location (`arXiv:2508.06630v1`)**: `voronoi-size.tex`, Section 1, Equation (1)
     (`\label{eq:distribution}`, lines 86–91), Equation (2) (`\label{eq:s-distribution}`, lines 101–104),
     and Section 3 (line 155).
   - **Observation**: Section 1 states that the expectation of $f(y) = \frac{b^a}{\Gamma(a)} y^{a-1} \exp(-by)$
     is $\mathcal{E}[f] = 1$ (line 91) and that the expectation of $f_s$ is $\mathcal{E}[f_s] = s$ (line 104),
     alongside typical empirical fit parameters $a = 3.61$ and $b = 3.57$. For general $a, b > 0$,
     the exact first moments on $(0, \infty)$ are $\int_0^\infty y f(y)\,\mathrm{d}y = a / b$ and
     $\int_0^\infty y f_s(y)\,\mathrm{d}y = (a / b) s$, which equal $1$ and $s$ if and only if $a = b$;
     at $a = 3.61$ and $b = 3.57$, one has $\mathcal{E}[f] = 361 / 357 \neq 1$. (By contrast, for any
     finite set of $N$ distinct generator points in a measurable planar domain $\Omega \subseteq \mathbb{R}^2$
     of area $s N$, the exact arithmetic mean of the Euclidean Voronoi cell areas equals $s$; see
     `Papers.arxiv_2508_06630.mean_volumeReal_voronoiCellIn_of_scale` in `VoronoiRealization.lean`.)
   - **Lean declarations (`ScaledGamma.lean`)**:
     `Papers.arxiv_2508_06630.expectation_gammaPDFReal_Ioi`,
     `Papers.arxiv_2508_06630.expectation_gammaPDFReal_Ioi_eq_one_iff`,
     `Papers.arxiv_2508_06630.expectation_gammaPDFReal_Ioi_self`,
     `Papers.arxiv_2508_06630.expectation_gammaPDFReal_typical`,
     `Papers.arxiv_2508_06630.expectation_gammaPDFReal_typical_ne_one`,
     `Papers.arxiv_2508_06630.expectation_scaledVoronoiGammaPDF`,
     `Papers.arxiv_2508_06630.expectation_scaledVoronoiGammaPDF_eq_scale_iff`,
     `Papers.arxiv_2508_06630.expectation_scaledVoronoiGammaPDF_self`, and
     `Papers.arxiv_2508_06630.expectation_scaledVoronoiGammaPDF_typical_ne_scale`.

2. **Sign condition on the logarithmic intercept $A := \log(C)$**:
   - **Compiled source location (`arXiv:2508.06630v1`)**: `voronoi-size.tex`, Section 2, Equation (3)
     (`\label{eq:f^tar}`, lines 115–118) and Equation (5) (`\label{eq:log(f^tar)}`, lines 130–132).
   - **Observation**: Equation (3) assumes $C > 0$ and $m > 0$ in $f^{\mathrm{tar}}(y) = C y^{-m}$,
     and Equation (5) writes $\log(f^{\mathrm{tar}}(y)) = A - m \log(y)$ with $A := \log(C) > 0$.
     While the logarithmic identity holds for all $C > 0$ and $y > 0$, $\log(C) > 0$ holds if and
     only if $C > 1$ (and $\log(C) \ge 0$ if and only if $C \ge 1$), witnessed negatively at $C = 1 / 2$
     and $m = 7 / 4$. Both the nonnegatively constrained formulation ($A \ge 0$, matching Equation (7)
     verbatim via `IsGlobalLeastSquaresMinimizer` and `optimalIntercept`) and the unconstrained
     formulation ($A \in \mathbb{R}$, via `IsUnconstrainedLeastSquaresMinimizer` and `unconstrainedIntercept`)
     are formalized.
   - **Lean declarations (`ScaledGamma.lean`, `LeastSquares.lean`, `ContinuousLeastSquares.lean`)**:
     `Papers.arxiv_2508_06630.log_targetPowerLaw`,
     `Papers.arxiv_2508_06630.log_const_pos_iff`,
     `Papers.arxiv_2508_06630.log_const_nonneg_iff`, and
     `Papers.arxiv_2508_06630.counterexample_targetPowerLaw_log_const_not_pos`.
