# Time-Varying Optimization for Streaming Data Via Temporal Weighting

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Muhammad Faraz Ul Abrar, Nicolò Michelusi, and Erik G. Larsson**, *Time-Varying Optimization for Streaming Data Via Temporal Weighting*, [`arXiv:2510.13052v1`](https://arxiv.org/abs/2510.13052).

## Overview

This formalization covers all definitions, assumptions, lemmas, propositions, and remarks in `main.tex` (`arXiv:2510.13052v1`) on canonical `EuclideanSpace ℝ (Fin d)` carriers under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **System Model & Standing Assumptions (Section 2, Section 3, Appendix Lemma 2)**: Temporal weight schedules $a_i(t) \in [0, 1]$ with $\sum_{i=1}^t a_i(t) = 1$, weighted streaming objective $F_t(\mathbf{w}) = \sum_{i=1}^t a_i(t) f_i(\mathbf{w})$, $E$-step inner gradient descent updates $\mathbf{w}_{t+1} = \mathbf{w}_{t,E}$, $L$-smoothness and $\mu$-strong convexity (Assumption 1), uniformly bounded sample minimizers $\|\mathbf{w}^*_t\| \le C$ (Assumption 2), tracking error $\mathrm{TE}(t) = \|\mathbf{w}_t - \overline{\mathbf{w}}^*_t\|$, asymptotic tracking error $\mathrm{ATE} = \limsup_{t \to \infty} \mathrm{TE}(t)$, and the global minimizer norm bound $\|\overline{\mathbf{w}}^*_t\|^2 \le (L / \mu) C^2$ (Lemma 2).
- **General Tracking Error Recurrence (Section 3)**: Per-round contraction $\alpha = (1 - \eta\mu)^E$, one-step and unrolled tracking error bounds, and the strong-convexity minimizer drift bound $\|\overline{\mathbf{w}}^*_{i+1} - \overline{\mathbf{w}}^*_i\| \le \frac{1}{\mu}\|\nabla F_{i+1}(\overline{\mathbf{w}}^*_i)\|$.
- **Uniform Weights (Section 3.1, Proposition 1, Remark 1)**: Uniform weights $a_i(t) = 1/t$, $\mathcal{O}(1/t)$ minimizer drift, harmonic-geometric series bound $S(t) \le A / t$ for $t \ge t_0 = \lceil 2\alpha / (1 - \alpha) \rceil$ (Proposition 1), $\mathcal{O}(1/t)$ tracking error decay (`trackingError_uniform_isBigO`), matching $\Theta(1/t)$ series lower and upper bounds (`uniformSeries_ge`, `uniformSeries_isTheta`), and vanishing asymptotic tracking error $\mathrm{ATE} = 0$ (Remark 1).
- **Discounted Weights (Section 3.2, Proposition 2, Remarks 2–3, Proposition 3)**: Normalized geometric weights $a_i(t) = \frac{1 - \gamma}{1 - \gamma^t} \gamma^{t-i}$, finite-time series bound and exact limit $\lim_{t \to \infty} S(t) = \frac{(1-\gamma)\alpha}{1-\alpha}$ (Proposition 2), non-vanishing asymptotic tracking error bound $\mathrm{ATE}_\gamma \le C' \frac{(1-\gamma)\alpha}{1-\alpha}$ (Remark 2), $\gamma \to 1$ convergence to uniform weights (`tendsto_discountedWeights_one`) and vanishing $\mathrm{ATE}_\gamma \to 0$ limit (`tendsto_asymptoticTrackingError_discounted_one`, Remark 3), and the inner gradient iteration complexity $E \ge \ln(\epsilon / (C'(1-\gamma) + \epsilon)) / \ln(1 - \eta\mu)$ (`asymptoticTrackingError_discounted_le_of_iter_ge`, `minDiscountIter`) scaling as $\mathcal{O}(\ln(1/\epsilon))$ (`minDiscountIter_isBigO_log_inv`, Proposition 3).
- **Scalar Quadratic Benchmark (Section 4)**: Exact verification of Assumptions 1–2, closed-form sample and weighted global minimizers, clamped random walk bounds, and non-vacuous joint parameter admissibility on the numerical simulation setup ($\mu = 0.1$, $C_{\max} = 100$, $\gamma = 0.7$, $\eta \in \{2, 2.85\}$, $E = 10$). Empirical Monte Carlo simulation plots (Figures 1–3) are outside the scope of theorem formalization.

## Module Map

| Module | Source correspondence | Key declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2510_13052.lean`](Papers/arxiv_2510_13052/) | Root export | Re-exports all formalization modules |
| [`Auxiliary.lean`](Papers/arxiv_2510_13052/Auxiliary.lean) | Appendix Lemmas 1 & 3 | `meanHessian_exists_matrix`, `gradStep_contraction`, `tendsto_affineRecurrence`, `hasLipschitzGrad_sum`, `strongConvexOn_sum` |
| [`SystemModel.lean`](Papers/arxiv_2510_13052/SystemModel.lean) | Section 2, Assumptions 1–2, Appendix Lemma 2 | `weightedObjective`, `IsTemporalWeightSchedule`, `outerIterate`, `IsSmoothStronglyConvexLossSeq`, `HasBoundedSampleMinimizers`, `trackingError`, `asymptoticTrackingError`, `norm_globalMinimizer_sq_le` |
| [`TrackingRecurrence.lean`](Papers/arxiv_2510_13052/TrackingRecurrence.lean) | Section 3 (`\eqref{TE_analysis}`–`\eqref{minimizer_drift}`) | `contractionFactor`, `trackingError_succ_le_of_step`, `trackingError_succ_le_recurrence`, `trackingError_le_unrolled`, `norm_globalMinimizer_sub_le` |
| [`UniformWeighting.lean`](Papers/arxiv_2510_13052/UniformWeighting.lean) | Section 3.1, Proposition 1, Remark 1 | `uniformWeights`, `driftConstant`, `norm_globalMinimizer_sub_uniform_le`, `uniformSeries_le`, `trackingError_uniform_le`, `trackingError_uniform_isBigO`, `uniformSeries_ge`, `uniformSeries_isTheta`, `asymptoticTrackingError_uniform_eq_zero` |
| [`DiscountedWeighting.lean`](Papers/arxiv_2510_13052/DiscountedWeighting.lean) | Section 3.2, Proposition 2, Remarks 2–3, Proposition 3 | `discountedWeights`, `discountSeries_le`, `tendsto_discountSeries`, `trackingError_discounted_le`, `asymptoticTrackingError_discounted_le`, `tendsto_discountedWeights_one`, `tendsto_asymptoticTrackingError_discounted_one`, `asymptoticTrackingError_discounted_le_of_iter_ge`, `minDiscountIter`, `minDiscountIter_isBigO_log_inv` |
| [`QuadraticExample.lean`](Papers/arxiv_2510_13052/QuadraticExample.lean) | Section 4 | `scalarQuadraticLoss`, `sampleMinimizer_scalarQuadraticLoss`, `globalMinimizer_scalarQuadraticLoss`, `clampedRandomWalk`, `uniform_benchmark_joint_bounds`, `discounted_benchmark_joint_bounds` |

## Source & Attribution

- **Title**: *Time-Varying Optimization for Streaming Data Via Temporal Weighting*
- **Author(s)**: Muhammad Faraz Ul Abrar, Nicolò Michelusi, Erik G. Larsson
- **Copyright**: Copyright © 2025 Muhammad Faraz Ul Abrar, Nicolò Michelusi, Erik G. Larsson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.13052 (`arXiv:2510.13052v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
