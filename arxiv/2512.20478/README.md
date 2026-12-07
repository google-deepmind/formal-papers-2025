# Adaptive Accelerated Gradient Method for Smooth Convex Optimization (`arXiv:2512.20478`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Index domain $k \ge 1$ in the step-size polynomial upper bound (Proposition 2.2)

- **Source location**: `main.tex`, Proposition 2.2 (lines 250–253).
- **Note**: Proposition 2.2 states that for $m \in (0, 1]$ and *every* $k \ge 0$,
  $$s_k \le \left[ s_0 e^{\frac{2(1-m)}{m}} \right] k^{\frac{2(1-m)}{m}}.$$
  When $m \in (0, 1)$, the exponent $p = \frac{2(1-m)}{m}$ is strictly positive, so at $k = 0$ the right-hand side evaluates to $[s_0 e^p] \cdot 0^p = 0$, whereas the left-hand side is $s_0 > 0$. In the proof (`main.tex:260-261`), the harmonic-sum integral bound $\sum_{j=1}^K \frac{1}{j} \le 1 + \int_1^K \frac{d\zeta}{\zeta} = 1 + \ln K$ applies for integers $K \ge 1$ (for $K = 0$, $\ln 0$ is undefined).
- **Compiling counterexample**: `Papers.arxiv_2512_20478.not_adaAgmS_le_rpow_at_zero` in `Papers/arxiv_2512_20478/Algorithm.lean` instantiates the scalar quadratic $f(x) = \frac{1}{2}x^2$ ($L = 1$) with $m = \frac{1}{2}$, $t_0 = 2$, $\omega = \delta = 0$, $\beta = 1$, $\gamma = \frac{1}{2}$, and $s_0 = \frac{1}{4}$, where $s_0 = \frac{1}{4} > 0 = \left[\frac{1}{4} e^2\right] \cdot 0^2$ at $k = 0$.
- **Formalized statement**: `Papers.arxiv_2512_20478.adaAgmS_le_rpow` in `Papers/arxiv_2512_20478/Algorithm.lean` establishes the sharp upper bound
  $$s_k \le \left[ s_0 e^{\frac{2(1-m)}{m}} \right] k^{\frac{2(1-m)}{m}}$$
  for all $m \in (0, 1]$ and every $k \ge 1$.

### 2. Sign condition $(1 + \beta)\gamma s_0 t_0 L \ge 1$ in the upper bound on $D$ (Remark 4)

- **Source location**: `main.tex`, Remark 4 (lines 535–541).
- **Note**: Remark 4 substitutes the smoothness bounds $\|\nabla f(x_0)\|^2 \le 2L(f(x_0) - f^*)$ and $\|\nabla f(x_0)\|^2 \le L^2 \|x_0 - x^*\|^2$ into the gradient-norm term $\frac{s_0 t_0 ((1+\beta)\gamma s_0 t_0 L - 1)}{2L} \|\nabla f(x_0)\|^2$ of $D$ (`main.tex:508`). This preserves the inequality when $(1+\beta)\gamma s_0 t_0 L - 1 \ge 0$, whereas Hypothesis 2.3 allows parameter choices with $(1+\beta)\gamma s_0 t_0 L < 1$ for which the second branch of Remark 4 can be strictly smaller than $D$.
- **Compiling counterexample**: `Papers.arxiv_2512_20478.not_convexConstD_le_of_neg` in `Papers/arxiv_2512_20478/ConvexConvergence.lean` instantiates $f(x) = \frac{1}{2}\max(0, x - 1)^2$ on $\mathbb{R}$ ($L = 1$, $x^* = 0$) with $m = \frac{1}{2}$, $t_0 = 2$, $\omega = \delta = 0$, $\beta = 1$, $\gamma = \frac{1}{2}$, $s_0 = \frac{1}{4}$, and $x_0 = 1$, where all standing hypotheses hold, $(1+\beta)\gamma s_0 t_0 L - 1 = -\frac{1}{2} < 0$, and $D = 4 > \frac{7}{2}$.
- **Formalized statement**: `Papers.arxiv_2512_20478.convexConstD_le_of_nonneg` in `Papers/arxiv_2512_20478/ConvexConvergence.lean` proves Remark 4 under the sharp sign condition $0 \le (1 + \beta) \gamma s_0 t_0 L - 1$.

## Source & Attribution

- **Title**: *Adaptive Accelerated Gradient Method for Smooth Convex Optimization*
- **Author(s)**: Zepeng Wang, Juan Peypouquet
- **Copyright**: Copyright © 2025 Zepeng Wang, Juan Peypouquet (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.20478 (`arXiv:2512.20478v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, propositions, lemmas, theorems, and corollaries in Sections 2–5 of `main.tex` (`arXiv:2512.20478v1`, submitted 2025-12-23), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Adaptive step-size & inertial sequences** (Section 2): quadratic recurrence and two-sided linear growth bounds for $(t_k)_{k \ge 0}$, uniform positive lower bound $s_k \ge q / L$ for $(s_k)_{k \ge 0}$, and the polynomial upper bound $s_k \le [s_0 e^{2(1-m)/m}] k^{2(1-m)/m}$ for all $k \ge 1$ (with the $k = 0$ boundary behavior documented in `## Formalization Notes`).
- **Lyapunov energy estimates** (Section 3): one-step energy difference bounds for convex and $\mu$-strongly convex $L$-smooth objectives on a real inner product space, establishing monotonicity and convergence of $(E_k(x^*))_{k \ge 0}$.
- **Convex convergence & weak iterate convergence** (Section 4): $\mathcal{O}(1 / t_k^2) = \mathcal{O}(1 / k^2)$ function-value convergence rate, Remark 4 upper bound on $D$ (with the $(1+\beta)\gamma s_0 t_0 L \ge 1$ condition documented in `## Formalization Notes`), explicit specializations for $(\gamma, \beta, t_0) \in \{(1/2, 1, 2), (1, 1/3, 3)\}$, boundedness of $(x_k)$ and $(y_k)$, the weighted real sequence convergence lemma, and weak convergence of both $(x_k)$ and $(y_k)$ in `WeakSpace ℝ H` to a common global minimizer of $f$.
- **Strongly convex linear convergence** (Section 5): quadratic energy upper bound, linear convergence rate $\mathcal{O}((L / t_k^2)(1 - \rho)^k)$ for $\mu$-strongly convex $L$-smooth objectives, summability $\sum_{k=0}^\infty k^2 \|\nabla f(x_k)\|^2 < \infty$ when $\omega = \delta = 1/2$, explicit specializations for $(\gamma, \beta, t_0) \in \{(1/2, 1, 2), (1, 1/3, 3)\}$, and a non-degenerate witness on `EuclideanSpace ℝ (Fin 2)`.

## Module Map

| Source section (`main.tex`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 2 (Adaptive accelerated gradient method) | `Papers/arxiv_2512_20478/Algorithm.lean` | `tSeq`, `coeffA`, `coeffB`, `coeffC`, `kappaQ`, `AdaAgmParamHypothesis`, `localSmoothEst`, `adaAgmState`, `adaAgmS_ge_div`, `adaAgmS_le_rpow`, `not_adaAgmS_le_rpow_at_zero` |
| Section 3 (Energy estimations) | `Papers/arxiv_2512_20478/Energy.lean` | `phiSeq`, `energySeq`, `energySeq_sub_le`, `energySeq_sub_le_of_hypo`, `energySeq_antitone`, `tendsto_energySeq` |
| Section 4 (Convergence analysis I: the convex case) | `Papers/arxiv_2512_20478/ConvexConvergence.lean` | `convexConstD`, `convex_func_value_rate`, `convex_func_value_rate_inv_sq`, `convexConstD_le_of_nonneg`, `not_convexConstD_le_of_neg`, `isMinOn_of_weakClusterPt`, `convex_rate_case_one`, `convex_rate_case_two`, `adaAgmX_and_Y_isBounded`, `tendsto_of_weighted_diff_tendsto`, `exists_isMinOn_tendsto_weakSpace` |
| Section 5 (Convergence analysis II: the strongly convex case) | `Papers/arxiv_2512_20478/StronglyConvexConvergence.lean` | `energySeq_sub_le_half`, `energySeq_le_of_strongConvexOn`, `linearRateRho`, `stronglyConvex_func_value_rate`, `summable_sq_mul_norm_grad_sq`, `stronglyConvex_rate_case_one`, `stronglyConvex_rate_case_two`, `exists_nontrivial_adaAgm_witness` |
