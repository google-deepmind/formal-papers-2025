# Regret Analysis: a control perspective

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Travis E. Gibson and Sawal Acharya, *Regret Analysis: a control perspective* (`arXiv:2501.04572v3`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All citations below refer strictly to the compiled text before `\end{document}` (line 361) in `main.tex` of Travis E. Gibson and Sawal Acharya, *Regret Analysis: a control perspective* (`arXiv:2501.04572v3`).

### 1. Theorem 2 (Section 3, `main.tex` lines 246–275)

#### Note

Theorem 2 states that for the noiseless online regression model $y_t = \theta_*^\top x_t$, $\hat y_t = \hat\theta_t^\top x_t$ with bounded features $x_t \in \mathbb{R}^n$, gradient descent $\hat\theta_{t+1} = \hat\theta_t - \eta_t \nabla \ell_t(\hat\theta_t)$ on $\ell_t(\hat\theta_t) = \frac{1}{2}(\hat y_t - y_t)^2$, and normalized learning rate $\eta_t = \alpha_t / (m + x_t^\top x_t)$ with $m > 0$, assuming $\alpha_t \in (0, 2)$ for each $t$ implies that all signals are uniformly bounded, $\sum_{t=1}^\infty (\hat y_t - y_t)^2$ is bounded, and $\lim_{t \to \infty} \hat y_t = y_t$.

While uniform boundedness of all signals holds under the literal assumption $\alpha_t \in (0, 2)$, in the proof (`main.tex` line 274) the step from
$$
\sum_{t=1}^T \alpha_t (2 - \alpha_t) \frac{e_t^2}{m + x_t^\top x_t} \le V_1 - V_{T+1} \le V_1
$$
(written with the minor index typo $V_1 - V_T$ on the left-hand side of Eq. (9)) to $\sum_{t=1}^T e_t^2 \le c_1 V_1$ requires a uniform positive lower bound $\alpha_t \ge \alpha_{\min} > 0$ (as in Goodwin, Ramadge, and Caines, 1980, cited in the proof). No uniform upper margin away from $2$ is needed because $m > 0$ and $\|x_t\| \le B$ already keep $2 - \alpha_t \|x_t\|^2 / (m + \|x_t\|^2) \ge 2m / (m + B^2) > 0$ for all $\alpha_t < 2$. Without a uniform lower bound away from $0$, $\alpha_t \in (0, 2)$ can decay fast enough that parameter adaptation stalls before reaching $y_t$.

#### Lean Formalization and Counterexample

- `Papers.arxiv_2501_04572.normalizedReg_bounded_of_lt_two` proves Lyapunov monotonicity and uniform boundedness of all signals under the literal hypothesis $\alpha_t \in (0, 2)$.
- `Papers.arxiv_2501_04572.not_theorem2_without_uniform_alpha_lower_bound` instantiates the model on `EuclideanSpace ℝ (Fin 1)` with constant unit feature $x_t = 1$ ($\|x_t\| = 1$), $m = 1 > 0$, $\theta_* = 0$, $\hat\theta_1 = 1$, and $\alpha_t = (t + 1)^{-2} \in (0, 2)$ for all $t \ge 1$. Induction shows
$$
\hat\theta_t \ge \frac{1}{2} + \frac{1}{2t} > \frac{1}{2} \qquad \text{for all } t \ge 1,
$$
so $\hat y_t - y_t = \hat\theta_t > \frac{1}{2}$ for all $t \ge 1$, $\lim_{t \to \infty} (\hat y_t - y_t) \neq 0$, and $\sum_{t=1}^\infty (\hat y_t - y_t)^2 = \infty$.
- `Papers.arxiv_2501_04572.normalizedReg_bounded_and_tendsto_zero` (together with `normalizedReg_sum_Icc_error_sq_le`) assumes the sharp uniform lower bound $\exists \alpha_{\min} > 0,\; \forall t \ge 1,\; \alpha_{\min} \le \alpha_t < 2$ alongside $\exists B \ge 0,\; \forall t \ge 1,\; \|x_t\| \le B$ and $m > 0$, and proves Lyapunov monotonicity, uniform boundedness of all signals, the finite-horizon cumulative squared-error bound, square-summability of prediction errors, and $\lim_{t \to \infty} (\hat y_t - y_t) = 0$.

---

### 2. Theorem 3 and Proof Step (Section 3, `main.tex` lines 287–302)

#### Statement and Proof Discrepancies

Theorem 3 considers the disturbed regression model $y_t = \theta_*^\top x_t + d_t$ with $\theta_* \in \Theta$ for a bounded convex set $\Theta \subset \mathbb{R}^n$, bounded disturbances $\|d_t\| \le d$, normalized learning rate $\eta_t = \alpha_t / (m + x_t^\top x_t)$ with $\alpha_t \in (0, 2)$ and $m > \max\{d, 1\}$, and the $\sigma$-modification update
$$
\hat\theta_{t+1} = \hat\theta_t - \eta_t \nabla \ell_t(\hat\theta_t) - \sigma_t \hat\theta_t, \qquad
\sigma_t = \begin{cases} 0 & \text{if } \hat\theta_t \in \Theta, \\ \sigma > 0 & \text{otherwise.} \end{cases}
$$

Two issues arise in the compiled statement and proof:

1. **Unconstrained leakage gain $\sigma > 0$**: Neither Eq. (11) nor Theorem 3 imposes an upper bound on $\sigma$ or a joint stability condition coupling $\alpha_t$ and $\sigma$. When $\sigma > 2$ (or even when $0 < \sigma < 1$ if $\alpha_t + \sigma > 2$), the linear damping factor $1 - \sigma - \alpha_t \|x_t\|^2 / (m + \|x_t\|^2)$ can have magnitude strictly greater than $1$, causing geometric divergence of $\hat\theta_t$.
2. **Sign of $\sigma_t \hat\theta_t^\top \tilde\theta_t$ on general convex sets**: On line 301, the proof asserts that by Eq. (11), $\sigma_t$ is nonzero only when $\hat\theta_t^\top \tilde\theta_t > 0$ (where $\tilde\theta_t = \hat\theta_t - \theta_*$). While this sign property holds when $\Theta = \{\theta : \|\theta\| \le M_0\}$ is a closed ball centered at the origin with $\|\theta_*\| \le M_0$ (as in Ioannou and Tsakalis, 1986), it does not hold for arbitrary bounded convex sets $\Theta$ containing $\theta_*$.

#### Lean Counterexamples

Three compiling counterexamples on `EuclideanSpace ℝ (Fin 1)` in `Papers/arxiv_2501_04572/AdaptiveRegression.lean` witness these behaviors (with $\Theta = [-1, 1]$ convex and bounded in the first two):

- `Papers.arxiv_2501_04572.not_theorem3_without_sigma_upper_bound`: takes $\Theta = [-1, 1]$, $\theta_* = 0$, $x_t = 0$, $d_t = 0$ ($d = 0$), $m = 2 > \max\{0, 1\}$, $\alpha_t = 1 \in (0, 2)$, $\sigma = 3 > 0$, and $\hat\theta_1 = 2$, yielding $\|\hat\theta_t\| = 2^t \to \infty$.
- `Papers.arxiv_2501_04572.not_theorem3_with_small_sigma_near_two_alpha`: takes $\Theta = [-1, 1]$, $\theta_* = 0$, $x_t = 2$, $d_t = 0$ ($d = 0$), $m = 2 > \max\{0, 1\}$, $\alpha_t = 19/10 \in (0, 2)$, $\sigma = 4/5 \in (0, 1)$, and $\hat\theta_1 = 2$, yielding $\|\hat\theta_t\| = 2 (16/15)^{t-1} \to \infty$.
- `Papers.arxiv_2501_04572.exists_sigmaModGain_inner_neg_of_convex`: takes the compact convex interval $\Theta = [1, 3]$ with $\theta_* = 3 \in \Theta$, $\theta = 1/2 \notin \Theta$, and $\sigma = 1 > 0$, giving $\sigma_t = 1 \neq 0$ while $\sigma_t \langle \theta, \theta - \theta_* \rangle = -5/4 < 0$. (Conversely, `sigmaModGain_inner_nonneg_of_closedBall` proves that $\sigma_t \langle \theta, \theta - \theta_* \rangle \ge 0$ holds whenever $\Theta = \overline{B}(0, M_0)$ with $\|\theta_*\| \le M_0$ and $\sigma \ge 0$.)

#### Repaired Formalization

`Papers.arxiv_2501_04572.leakyReg_uniformly_bounded` holds for every bounded set $\Theta$ containing $\theta_*$ (in particular every bounded convex set $\Theta$ containing $\theta_*$, without requiring $\Theta$ to be a closed ball) and adds the coupled step-size condition $\forall t \ge 1,\; 0 < \alpha_t \land \alpha_t + \sigma \le 2$ (alongside $\sigma > 0$, $m > \max\{d, 1\}$, $|d_t| \le d$, and $\|x_t\| \le B$), proving uniform boundedness of all parameter, error, output, prediction-error, learning-rate, $\sigma$-gain, and gradient signals via an orthogonal contraction decomposition outside $\Theta$.

## Source & Attribution

- **Title**: *Regret Analysis: a control perspective*
- **Author(s)**: Travis E. Gibson, Sawal Acharya
- **Copyright**: Copyright © 2025 Travis E. Gibson, Sawal Acharya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.04572 (`arXiv:2501.04572v3`); arXiv eess.SY (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, technical lemmas, theorems, and corollaries of the compiled preprint `main.tex` (up to `\end{document}` at line 361) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms:

1. **Section 1 — Online Regret and Gradient Descent Update Laws**:
   Defines cumulative fixed-comparator regret `regretAgainst`, worst-case static regret `regret`, and optimal static comparators `IsOptimalComparator` (Definition 1, Eq. (1)), proving existence of optimal comparators on compact sets and closed bounded subsets of $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`) under convex losses. Formalizes unconstrained gradient descent (`gdStep`, `IsGdTraj`, Eq. (2)), projected gradient descent (`projGdStep`, `IsProjGdTraj`, Eq. (3)) via Hilbert metric projection `Optimization.metricProj`, and leaky-integrator / $\sigma$-modification gradient descent (`sigmaModGain`, `leakyGdStep`, `IsLeakyGdTraj`, Eqs. (4) and (11)).
2. **Section 2 — Online Convex Optimization Regret Bounds**:
   Proves the discrete square-root harmonic sum bound $\sum_{t=1}^T t^{-1/2} \le 2\sqrt{T}$ (Technical Lemma 1), a supporting hyperplane inequality for convex functions on arbitrary convex subsets of Hilbert spaces without interiority assumptions, the $\frac{3}{2} G D \sqrt{T}$ and asymptotic $O(\sqrt{T})$ regret bounds for online projected gradient descent with learning rate $\eta_t = D / (G \sqrt{t})$ (Theorem 1), the McMahan–Streeter adaptive partial-sum inequality $\sum_{t=1}^T b_t / \sqrt{\sum_{\tau=1}^t b_\tau} \le 2\sqrt{\sum_{t=1}^T b_t}$ (Technical Lemma 2) and its bounded-sequence specialization (Corollary 1), and a concrete 2-dimensional unit-ball witness (`projGd_regret_witness`).
3. **Section 3 — Control-Theoretic Analysis of Online Linear Regression**:
   Formalizes the noiseless and disturbed linear regression models (`linearModelOutput`, `disturbedLinearModelOutput`, Eqs. (5), (6), (10)), half-squared prediction loss (`sqHalfLoss`) together with its exact Hilbert-space gradient $\nabla \ell_t(\hat\theta_t) = (\hat y_t - y_t) x_t$, and the feature-normalized learning rate $\eta_t = \alpha_t / (m + \|x_t\|^2)$ (`adaptiveLearningRate`, Eq. (7)). Proves the Lyapunov difference identity, uniform boundedness under the literal $\alpha_t \in (0, 2)$ condition (`normalizedReg_bounded_of_lt_two`), square-summability of prediction errors, and asymptotic output convergence $\hat y_t - y_t \to 0$ (Theorem 2, repaired with the sharp uniform positive lower bound $\alpha_t \in [\alpha_{\min}, 2)$), as well as uniform boundedness of all signals under bounded disturbances and $\sigma$-modification (Theorem 3, repaired with $\alpha_t + \sigma \le 2$). Compiling counterexamples for the unguarded statements in Section 3 are documented in `## Formalization Notes`, and 2-dimensional intended-domain witnesses (`normalizedReg_fin_two_witness`, `leakyReg_fin_two_witness`) verify joint satisfiability on non-degenerate systems.
4. **Section 4 — Online Adaptive Control and LQR Feedback**:
   Section 4 of the preprint is an expository discussion contrasting vanishing exploration schedules in certainty-equivalence online adaptive control with the offline LQR infinite-horizon feedback $u_t = K x_t$ obtained from the Discrete Algebraic Riccati Equation (DARE). To ground this discussion formally, `Defs.lean` and `AdaptiveRegression.lean` define the discrete-time linear state transition `lqrLinearStep` and quadratic stage cost `lqrStageCost` on `EuclideanSpace` and prove the infinite-horizon DARE optimality characterization (`lqr_dare_optimal_feedback_eq`, `lqr_dare_closedLoop_cost_eq`) via `Matrix.IsStabilizingDARE`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2501_04572/Defs.lean`](Papers/arxiv_2501_04572/Defs.lean) | Online regret, optimal comparators, gradient descent update laws, linear regression models, exact quadratic loss gradient, normalized step sizes, and LQR dynamics/stage cost. |
| [`Papers/arxiv_2501_04572/OnlineConvexRegret.lean`](Papers/arxiv_2501_04572/OnlineConvexRegret.lean) | Technical Lemma 1, Theorem 1 (projected gradient descent regret bounds), Technical Lemma 2, Corollary 1, and 2D unit-ball non-vacuity witness. |
| [`Papers/arxiv_2501_04572/AdaptiveRegression.lean`](Papers/arxiv_2501_04572/AdaptiveRegression.lean) | Theorem 2 (noiseless normalized regression), Theorem 3 (disturbed regression with $\sigma$-modification), Section 3 counterexamples, Section 4 DARE optimal feedback bridge, and 2D witnesses. |
| `## Formalization Notes` | Formal documentation of the two Section 3 statement/proof discrepancies, compiling Lean counterexamples, and amended theorems. |

## Source-to-Lean Correspondence

| Preprint Item (`arXiv:2501.04572v3`) | Lean Declaration(s) (`Papers.arxiv_2501_04572.*`) |
|:--- |:--- |
| Definition 1, Eq. (1) (lines 118–123) | `regretAgainst`, `regret`, `IsOptimalComparator`, `regret_eq_regretAgainst_of_isOptimalComparator`, `exists_isOptimalComparator_of_convexOn` |
| Equations (2)–(4) (lines 130–134) | `gdStep`, `IsGdTraj`, `projGdStep`, `IsProjGdTraj`, `leakyGdStep`, `IsLeakyGdTraj` |
| Technical Lemma 1 (lines 179–185) | `sum_Icc_one_div_sqrt_le` |
| Theorem 1 (lines 187–206) | `projGdRegretStepRate`, `projGd_regretAgainst_le`, `projGd_regret_le`, `projGd_regret_isBigO`, `projGd_regret_isBigO_of_nonneg` |
| Technical Lemma 2 (lines 209–211) | `sum_Icc_div_sqrt_partialSum_le` |
| Corollary 1 (lines 219–222) | `sum_Icc_sq_div_sqrt_partialSum_le`, `sum_Icc_norm_sq_div_sqrt_partialSum_le` |
| Equations (5)–(7) (lines 230–237) | `linearModelOutput`, `sqHalfLoss`, `gradient_sqHalfLoss`, `adaptiveLearningRate` |
| Theorem 2, Eqs. (8)–(9) (lines 246–275) | `normalizedReg_lyapunov_sub_eq`, `normalizedReg_bounded_of_lt_two`, `normalizedReg_sum_Icc_error_sq_le`, `normalizedReg_bounded_and_tendsto_zero` (see also `## Formalization Notes`) |
| Equations (10)–(11) (lines 284–290) | `disturbedLinearModelOutput`, `sigmaModGain` |
| Theorem 3 (lines 293–302) | `leakyReg_uniformly_bounded`, `sigmaModGain_inner_nonneg_of_closedBall` (see also `## Formalization Notes`) |
| Section 4 LQR / DARE discussion (lines 313–323) | `lqrLinearStep`, `lqrStageCost`, `lqr_dare_optimal_feedback_eq`, `lqr_dare_closedLoop_cost_eq` |
