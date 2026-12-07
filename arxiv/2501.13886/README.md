# On the Almost Sure Convergence of the Stochastic Three Points Algorithm

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On the Almost Sure Convergence of the Stochastic Three Points Algorithm*
by Taha El Bakkali El Kadi and Omar Saadi (`arXiv:2501.13886v5`).

## Formalization Notes

Notes on statement hypotheses in `arXiv:2501.13886v5`.

### 1. Two-Sided Order Bound on Polynomial Step Sizes in Appendix Lemma 8 and Section 4 Theorem 5

- **Compiled source location (`arXiv:2501.13886v5`)**:
  - Appendix A, Lemma 8 (citing Lemma 1 of J. Liu and Y. Yuan, *On Almost Sure Convergence Rates of Stochastic Gradient Methods*, COLT 2022).
  - Section 4, Theorem 5 (with proof in Appendix A).
- **Statement comparison**:
  - Both Appendix Lemma 8 and Section 4 Theorem 5 write the step-size condition as the upper-bound asymptotic $\alpha_t = O(1 / t^{1 - \beta})$ for $\beta \in (0, 1/2)$ (whereas Lemma 1 of Liu and Yuan 2022 uses the exact polynomial step size $\alpha_t = \alpha_1 / t^{1 - \beta}$, which satisfies both upper and lower bounds of order $1 / t^{1 - \beta}$).
  - Without a matching positive lower bound on $\alpha_t$, positive summable step-size sequences such as $\alpha_t = 2^{-t}$ satisfy $\alpha_t = O(1 / t^{1 - \beta})$ for every $\beta \in (0, 1/2)$, yet the total displacement $\sum_{t=1}^{\infty} \alpha_t = 1$ is finite, so an STP trajectory initialized at distance greater than $1$ from the minimizer remains bounded away from $\theta^*$ at all iterations and cannot achieve $f(\theta^T) - f(\theta^*) = o(1 / T^{1 - \varepsilon})$.
- **Formalized counterexamples (satisfying all standing and local assumptions)**:
  - `Papers.arxiv_2501_13886.not_ae_isLittleO_of_bigO_only_lemma4` (`Papers/arxiv_2501_13886/SequenceLemmas.lean`): on any probability space, for $\beta = 1/4$, $\varepsilon = 3/4 \in (2\beta, 1)$, $c_1 = c_2 = 1$, and $\alpha_t = 2^{-(t+1)} = O(1 / t^{1 - \beta})$, the nonnegative adapted sequence $Y_1 = 1$, $Y_{t+1} = (1 - \alpha_t) Y_t$ satisfies $\mathbb{E}[Y_{t+1} \mid \mathcal{F}_t] \le (1 - c_1 \alpha_t) Y_t + c_2 \alpha_t^2$ for all $t \ge 1$ while $Y_t \ge 1/2 + 2^{-t} > 1/2$, so $Y_t = o(1 / t^{1 - \varepsilon})$ fails everywhere.
  - `Papers.arxiv_2501_13886.not_ae_stp_sub_isLittleO_of_bigO_only_thm5` (`Papers/arxiv_2501_13886/Convex.lean`): on `EuclideanSpace ℝ (Fin 1)` with the `1`-smooth, `1`-strongly convex objective $f(x) = \frac{1}{2}\|x\|_2^2$ (unique minimizer $\theta^* = 0$, compact sublevel sets), Rademacher unit-sphere search distribution $D = \frac{1}{2}\delta_{e_0} + \frac{1}{2}\delta_{-e_0}$ ($\mu_{\mathcal{D}} = 1$, $\|s\|_2 = 1$ almost surely), initial point $\theta^1 = 2 e_0$, and step sizes $\alpha_t = 2^{-t} = O(1 / t^{3/4})$ ($\beta = 1/4$), every standing and local hypothesis of Theorem 5 holds, yet $f(\theta^T) - f(\theta^*) \ge 1/2$ almost surely for all $T \ge 1$, disproving $f(\theta^T) - f(\theta^*) = o(1 / T^{1 - \varepsilon})$ for $\varepsilon = 3/4 \in (2\beta, 1)$.
- **Amended formalization**:
  - `Papers.arxiv_2501_13886.ae_isLittleO_rpow_of_condExp_rec` (`Papers/arxiv_2501_13886/SequenceLemmas.lean`) and `Papers.arxiv_2501_13886.ae_stp_sub_isLittleO_rpow` / `Papers.arxiv_2501_13886.ae_forall_stp_sub_isLittleO_rpow` (`Papers/arxiv_2501_13886/Convex.lean`) replace $\alpha_t = O(1 / t^{1 - \beta})$ with the two-sided asymptotic $\alpha = \Theta(1 / t^{1 - \beta})$ (`Asymptotics.IsTheta`), with `Papers.arxiv_2501_13886.ae_stp_sub_isLittleO_rpow_of_eq` providing the exact polynomial specialization $\alpha_t = \alpha_0 / t^{1 - \beta}$ ($\alpha_0 > 0$).

## Source & Attribution

- **Title**: *On the Almost Sure Convergence of the Stochastic Three Points Algorithm*
- **Author(s)**: Taha El Bakkali El Kadi, Omar Saadi
- **Copyright**: Copyright © 2026 Taha El Bakkali El Kadi, Omar Saadi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.13886v5 (`arXiv:2501.13886v5`); arXiv math.OC (2025; v5 updated February 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, propositions, theorems, remarks, concrete search-distribution
claims, and analytical properties of the Nesterov tridiagonal benchmark objective in
`arXiv:2501.13886v5` are formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with all paper-specific declarations placed in `namespace Papers.arxiv_2501_13886`:

- **Smooth non-convex objectives (Section 3)**: Under global `L`-smoothness (`IsLSmooth L f`),
  lower boundedness (`BddBelow (Set.range f)`), unit-ball-supported search directions
  (`IsUnitBallSupported D`), and a search-distribution norm bound (`IsSearchDistribution D normD μD`),
  square-summable non-summable step sizes satisfy
  $\min_{1 \le t \le T} \|\nabla f(\theta^t)\|_{\mathcal{D}} = o(1 / \sum_{t=1}^T \alpha_t)$
  almost surely (`ae_bestGradNorm_isLittleO_inv_sum`), yielding $o(1 / T^{1/2 - \varepsilon})$ for
  $\alpha_t = \alpha_0 / t^{1/2 + \varepsilon}$ in any norm on `EuclideanSpace ℝ (Fin d)`
  (`ae_bestGradNorm_any_norm_isLittleO_rpow`), as well as final-iterate gradient convergence
  $\|\nabla f(\theta^T)\| \to 0$ both almost surely (`ae_tendsto_gradNorm_zero`) and in expectation
  (`tendsto_integral_gradNorm_zero`).
- **Smooth convex objectives (Section 4)**: Under convexity with a bounded sublevel set
  (`IsConvexWithBoundedSublevel f`) and a global minimizer $\theta^*$, step sizes $\alpha_t = \alpha_0 / t$
  with $\alpha_0 > R / \mu_{\mathcal{D}}$ achieve the non-asymptotic expectation bound
  $\mathbb{E}[f(\theta^T)] - f(\theta^*) \le a / T$ (`integral_stp_sub_le_div_of_inv_step`) and complexity
  $O(d / T)$ when $\mu_{\mathcal{D}} = K / \sqrt{d}$ and $\alpha_0 = 2 R / \mu_{\mathcal{D}}$
  (`integral_stp_sub_isBigO_dim_div_of_two_mul_radius`). For polynomial step sizes of exact order
  $\alpha_t = \Theta(1 / t^{1 - \beta})$ with $\beta \in (0, 1/2)$, the objective gap satisfies
  $f(\theta^T) - f(\theta^*) = o(1 / T^{1 - \varepsilon})$ almost surely for all
  $\varepsilon \in (2\beta, 1)$ (`ae_forall_stp_sub_isLittleO_rpow`; see `## Formalization Notes` for
  the step-size lower-bound note on Appendix Lemma 8 and Section 4 Theorem 5).
- **Smooth strongly convex objectives (Section 5)**: Under $\mu$-strong convexity
  (`IsStronglyConvex μ f`) and $\mu_{\mathcal{D}} < 1$ with adaptive finite-difference step sizes
  $\alpha_t = |f(\theta^t + h^{-t} s_t) - f(\theta^t)| / (L h^{-t})$ and
  $h > 1 / \sqrt{1 - \mu_{\mathcal{D}}^2 \mu / L}$, the objective gap decays geometrically as
  $O((1 - \mu_{\mathcal{D}}^2 \mu / L)^T)$ in expectation (`integral_adaptive_stp_sub_le`,
  `integral_adaptive_stp_sub_isBigO_of_eq_div_sqrt`) and as
  $o((1 - s \mu_{\mathcal{D}}^2 \mu / L)^T)$ almost surely for every $s \in (0, 1)$
  (`ae_forall_adaptive_stp_sub_isLittleO_pow`).
- **Concrete search distributions & Nesterov benchmark (Sections 2, 5 & 6)**: Exact second moments
  and directional projection constants are proved for the scaled isotropic Gaussian law
  $\mathcal{N}(0, I_d / d)$ (`scaledGaussianMeasure`) and the embedded uniform unit-sphere law
  (`embeddedUniformSphereMeasure`), yielding the explicit $O((1 - \mu / (2 \pi d L))^T)$ and
  $o((1 - s \mu / (2 \pi d L))^T)$ unit-sphere convergence rates (`integral_adaptive_stp_uniformSphere_isBigO`,
  `ae_forall_adaptive_stp_uniformSphere_isLittleO`). The Section 6 Nesterov tridiagonal quadratic
  objective (`nesterovBenchmark`) is proved `4`-smooth and `(1 / d ^ 2)`-strongly convex with
  non-stationary initial point `0 ≠ θ*`, instantiating the smooth ($d = 500$, $\alpha_t = 4 / t^{0.51}$),
  convex, and strongly convex convergence theorems (`nesterovBenchmark_500_stp_convergence`,
  `nesterovBenchmark_convex_uniformSphere_rates`, `nesterovBenchmark_adaptive_uniformSphere_rates`).
  Empirical simulation plots comparing wall-clock times and sample trajectories in Section 6 are
  numerical illustrations rather than formal theorems.

## Module Mapping

| Paper Section / Statements | Lean Module | Key Contents |
|:--- |:--- |:--- |
| Algorithm 1, Section 2 (Assumptions 1–7, Remark 1), Appendix A (Lemma 4) | `Papers/arxiv_2501_13886/Setup.lean` | Smoothness, convexity, strong convexity, vector/dual norms, search distributions, filtration, STP trajectories, one-step expected descent |
| Appendix A (Lemmas 5, 6, 7, and 8) | `Papers/arxiv_2501_13886/SequenceLemmas.lean` | Summation-by-parts rate lemma, power-sum asymptotics, Alber–Iusem–Solodov / Mairal sequence lemma, conditional-expectation polynomial rate |
| Section 3 (Lemma 1, Theorems 1–3, Remarks 2–4) | `Papers/arxiv_2501_13886/Smooth.lean` | Best-iterate gradient norm rate $o(1 / \sum_{t=1}^T \alpha_t)$ and $o(1 / T^{1/2 - \varepsilon})$, almost-sure and $L^1$ last-iterate gradient convergence |
| Section 4 (Equation (2), Theorems 4–5, Remark 5) | `Papers/arxiv_2501_13886/Convex.lean` | Sublevel dual-norm radius $R$, expected $O(1 / T)$ and $O(d / T)$ bounds, almost-sure $o(1 / T^{1 - \varepsilon})$ rate |
| Section 5 (Lemmas 2–3, Theorems 6–7) | `Papers/arxiv_2501_13886/StronglyConvex.lean` | Unique global minimizer, adaptive finite-difference step decrease, geometric expectation and almost-sure convergence rates |
| Section 2 (Distributions (i)–(ii)), Section 5 (Remark 6), Section 6 | `Papers/arxiv_2501_13886/Distributions.lean` | Scaled Gaussian and uniform unit-sphere search distributions, concrete unit-sphere rates, Nesterov tridiagonal benchmark (`d = 500` and `d ≥ 1`) |
| Paper Umbrella | `Papers/arxiv_2501_13886.lean` | Re-exports all modules in `Papers.arxiv_2501_13886` |
