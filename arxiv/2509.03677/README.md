# Insights from Gradient Dynamics: Gradient Autoscaled Normalization (`arXiv:2509.03677v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, gradient normalization operator, and stochastic gradient descent convergence guarantees from Vincent-Daniel Yun, *"Insights from Gradient Dynamics: Gradient Autoscaled Normalization"* (`arXiv:2509.03677v2`).

## Formalization Notes

All references below are to the compiled LaTeX source of Vincent-Daniel Yun, *"Insights from Gradient Dynamics: Gradient Autoscaled Normalization"* (`arXiv:2509.03677v2`).

### 1. Algebraic Simplification of the Autoscale Formula for $p_t = 2$

- **Source location**: Section 3.2 (`contents/3-methodology.tex`, Eq. (1), lines 27–36).
- **Preprint statement**: Equation (1) defines
  $$a_t = \left(\left(0.5 + \frac{1}{0.5(\lvert \log s_t \rvert + \epsilon)}\right) - 0.5\right) \cdot 2^{p_t},$$
  and the text immediately below states: *"Algebraically, eq 1 simplifies to $a_t = \left(\frac{4}{\lvert \log s_t \rvert + \epsilon}\right)^{p_t}$."*
- **Note**: Canceling $+0.5$ and $-0.5$ and rewriting $1 / 0.5 = 2$ yields
  $$\frac{2 \cdot 2^{p_t}}{\lvert \log s_t \rvert + \epsilon} = \frac{2^{p_t + 1}}{\lvert \log s_t \rvert + \epsilon}.$$
  This agrees with $\left(\frac{4}{\lvert \log s_t \rvert + \epsilon}\right)^{p_t}$ when $p_t = 1$ (both equal $\frac{4}{\lvert \log s_t \rvert + \epsilon}$), but for $p_t = 2$ Equation (1) evaluates to $\frac{8}{\lvert \log s_t \rvert + \epsilon}$ whereas the simplified expression evaluates to $\frac{16}{(\lvert \log s_t \rvert + \epsilon)^2}$; the two agree for $p_t = 2$ only when $\lvert \log s_t \rvert + \epsilon = 2$.
- **Formalization & counterexample**: Both formulas are formalized (`rawAutoscaleFactor` and `autoscaleFactor` in `Papers/arxiv_2509_03677/Methodology.lean`), their exact equality for $p_t = 1$ is proved in `rawAutoscaleFactor_eq_autoscaleFactor_one`, and their inequality at $p_t = 2$, $s_t = 1$, $\epsilon = 10^{-8}$ is proved directly in `rawAutoscaleFactor_two_ne_autoscaleFactor_two` and on an explicit 2-layer neural network gradient realizing $s_1 = 1$ in `autoscale_counterexample_on_network`.

### 2. Upper Bound $a_t \in (0, 1]$ on the Autoscale Multiplier

- **Source location**: Section 4 (`contents/4-theoretical-analysis.tex`, line 16).
- **Preprint statement**: *"Since $a_t \in (0, 1]$, it simply reduces the effective stepsize while leaving the overall convergence guarantees maintained."*
- **Note**: For any $\epsilon > 0$, both $\frac{2^{p_t + 1}}{\lvert \log s_t \rvert + \epsilon}$ and $\left(\frac{4}{\lvert \log s_t \rvert + \epsilon}\right)^{p_t}$ are strictly positive, so $a_t > 0$, but $a_t \le 1$ holds only when $\lvert \log s_t \rvert + \epsilon \ge 4$ (for the simplified formula) or $\lvert \log s_t \rvert + \epsilon \ge 2^{p_t + 1}$ (for Eq. (1)). When $s_t$ is close to $1$ and $\epsilon = 10^{-8}$, $\lvert \log s_t \rvert + \epsilon < 4$ and therefore $a_t > 1$. Theorem 2 remains valid without $a_t \le 1$ because it explicitly assumes the effective step-size bound $\eta a_t \le 1 / \beta$.
- **Formalization & counterexample**: Positivity for all $\epsilon > 0$ is proved in `autoscaleFactor_pos` and `rawAutoscaleFactor_pos`, and counterexamples refuting $a_t \le 1$ at $s_t = 1$, $\epsilon = 10^{-8}$, $p_t = 2$ are proved in `not_autoscaleFactor_le_one`, `not_rawAutoscaleFactor_le_one`, and on a concrete 2-layer network in `autoscale_counterexample_on_network` (`Papers/arxiv_2509_03677/Methodology.lean`).

### 3. Constant vs. Time-Varying $a_t$ in Theorem 2

- **Source location**: Section 4 (`contents/4-theoretical-analysis.tex`, Theorem 2, lines 8–13) and Appendix B (`contents/appendix_proof.tex`, Theorem 2, lines 91–121).
- **Preprint statement**: Theorem 2 states
  $$\frac{1}{T} \sum_{t=0}^{T-1} \mathbb{E}[\|\nabla L(w_t)\|^2] \le \frac{2}{T \eta a_t} \big( L(w_0) - \mathbb{E}[L(w_T)] \big) + \frac{\eta a_t \beta \sigma^2}{b},$$
  and the proof in Appendix B (lines 108–119) factors $a_t$ outside the sum $\sum_{t=0}^{T-1}$, leaving $t$ unbound on the right-hand side.
- **Note**: When $a_t \equiv a > 0$ is constant across $t = 0, \dots, T-1$ (and $T \ge 1$, $\eta > 0$, $\eta a \beta \le 1$), factoring $a$ out of the sum is exact and the bound holds verbatim. When $a_t$ varies with $t$, evaluating the right-hand side at an arbitrary single iterate $a_{t_0}$ need not upper-bound the unweighted ergodic average; instead, summing Lemma 1 over $t = 0, \dots, T-1$ yields a step-size-weighted average bound and a uniform envelope bound in terms of $a_{\min} \le a_t \le a_{\max}$.
- **Formalization & counterexample**: In `Papers/arxiv_2509_03677/Convergence.lean`, `scaled_sgd_convergence_const_scale` and `scaled_sgd_convergence_const_scale_det_init` prove Theorem 2 verbatim for constant $a_t \equiv a > 0$, `scaled_sgd_convergence_weighted` and `scaled_sgd_convergence_time_varying_envelope` prove the exact time-varying generalizations, and `not_const_scale_rhs_for_varying_scale` provides a compiling counterexample satisfying all standing and local hypotheses of Theorem 2 ($1$-smoothness, $a_t \in (0, 1]$, $\eta a_t \beta \le 1$, conditional unbiasedness, bounded variance, and the scaled SGD recursion) with $T = 2$, $a_0 = 1/4$, $a_1 = 1$, where the constant-scale right-hand side evaluated at $a_1 = 1$ fails.

### 4. One-Sided Descent Inequality vs. $\beta$-Smoothness in Assumption 1

- **Source location**: Appendix B (`contents/appendix_proof.tex`, Assumption 1, lines 4–11).
- **Preprint statement**: Assumption 1 defines $\beta$-smoothness as $\beta$-Lipschitz continuity of $\nabla L$ and asserts: *"Equivalently, for any $u, v \in \mathbb{R}^d$, the following descent lemma holds: $L(u) \le L(v) + \langle \nabla L(v), u - v \rangle + \frac{\beta}{2}\|u - v\|^2$."*
- **Note**: $\beta$-Lipschitz continuity of $\nabla L$ implies the one-sided quadratic upper bound (the descent lemma), and the converse holds when $L$ is convex, or when the two-sided bound $|L(u) - L(v) - \langle \nabla L(v), u - v \rangle| \le \frac{\beta}{2}\|u - v\|^2$ is assumed. For general non-convex $L$, the one-sided inequality alone does not imply $\beta$-Lipschitz continuity of $\nabla L$: any concave differentiable function such as $L(x) = -x^2$ satisfies the one-sided inequality with $\beta = 0$, yet $\nabla L(x) = -2x$ is not $0$-Lipschitz. Downstream results (Lemma 1 and Theorem 2) only use the forward direction of the descent lemma and remain completely valid under $\beta$-smoothness.
- **Formalization & counterexample**: In `Papers/arxiv_2509_03677/Convergence.lean`, the forward implication is proved in `IsBetaSmoothLoss.descent_lemma` and the failure of the converse for non-convex $L(x) = -x^2$ at $\beta = 0$ is proved in `not_isBetaSmoothLoss_of_descent_lemma`.

## Source & Attribution

- **Title**: *Insights from Gradient Dynamics: Gradient Autoscaled Normalization*
- **Author(s)**: Vincent-Daniel Yun
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2509.03677 (`arXiv:2509.03677v2`); arXiv cs.LG (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized content**: All mathematical definitions, gradient transformations, assumptions, intermediate derivations, Lemma 1, and Theorem 2 in Sections 2–4 and Appendices A–B (`contents/0-relatedworks.tex`, `contents/appendix_proof.tex`) of `arXiv:2509.03677v2` are formalized on canonical inner-product, Euclidean, filtration, conditional-expectation, and Bochner-integration carriers (`TauCeti.HasLipschitzGrad`, `ProbabilityTheory.centerVec`, `ProbabilityTheory.unbiasedSampleStdDev`, `EuclideanSpace`, `MeasureTheory.Filtration`, `MeasureTheory.condExp`, and `MeasureTheory.Measure`).
- **Out of scope**: Empirical training curves and benchmark accuracy tables on CIFAR-10 and CIFAR-100 for ResNet-20, ResNet-56, and VGG-16-BN (Sections 2 and 5, Figures 1–4, Table 1) are experimental evaluations outside the scope of deductive formalization.
- **Statement discrepancies**: Four minor statement/formula discrepancies in the preprint are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Structure

| Module | Summary |
|:--- |:--- |
| `Papers/arxiv_2509_03677.lean` | Root umbrella importing all formalization modules. |
| `Papers/arxiv_2509_03677/Methodology.lean` | Layer-wise Z-score normalization (`zNorm`, `regZNorm`), exact $1/\mathrm{Std}$ norm scaling and small-variance amplification (`norm_toLp_zNorm_eq_centeredL2Norm_div_std`, `zNorm_amplification_of_small_std`), eligible tensor set $\mathcal{S}_t$ (`eligibleLayers`), aggregated eligible gradient (`aggregatedEligibleGrad`), global standard deviation $s_t$ (`globalGradStdDev`), the log-std autoscale map $a_t$ and adaptive exponent $p_t$ (`rawAutoscaleFactor`, `autoscaleFactor`, `adaptiveExponent`, `adaptiveAutoscale`, `adaptiveAutoscale_ge_two_of_four_le`), and concrete 2-layer network counterexample `autoscale_counterexample_on_network`. |
| `Papers/arxiv_2509_03677/GradientTransform.lean` | Layer-wise zero-centering $\widetilde{G}^{(l)}_t$ (`zeroCenterLayer`), orthogonality and Pythagorean norm decomposition, global rescaling $\widehat{G}^{(l)}_t$ (`transformedLayerGrad`), linear preservation of layer-wise standard deviation, full-network transformed gradient $\widehat{\mathbf{g}}_t$ (`ganGradientTransform`), SGD update (`ganSgdStep`), reduction to scaled SGD (`ganGradientTransform_eq_smul_of_all_eligible_zero_mean`, `sgdStep_ganGradientTransform_descent_of_zero_mean`), deterministic $\beta$-smooth descent, and a 3-layer Conv2D + Linear + Bias witness (`cnnThreeLayerWitness`). |
| `Papers/arxiv_2509_03677/Convergence.lean` | Assumption 1 ($\beta$-smoothness, plus counterexample `not_isBetaSmoothLoss_of_descent_lemma`), Assumption 2 (filtered conditional unbiasedness `IsCondUnbiasedStochGrad` and bounded variance `IsBoundedVarianceStochGrad`), $L^2$-orthogonality and second-moment bounds via `MeasureTheory.condExp`, Lemma 1 (`one_step_scaled_sgd_descent`, `one_step_scaled_sgd_descent_det`), Theorem 2 (`scaled_sgd_convergence_const_scale`, `scaled_sgd_convergence_const_scale_det_init`, `scaled_sgd_convergence_weighted`, `scaled_sgd_convergence_time_varying_envelope`), varying-scale counterexample `not_const_scale_rhs_for_varying_scale`, and multi-step filtered stochastic witness `stochasticQuadraticConvergenceWitness`. |
