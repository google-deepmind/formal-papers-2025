# Formalization of `arXiv:2503.13764v2` — Effective Dimension Aware Fractional-Order Stochastic Gradient Descent for Convex Optimization Problems

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled LaTeX source `root.tex` of `arXiv:2503.13764v2`.

### 1. Gamma Lower Bound, Offset-Power Exponents, and Ratio Condition (`root.tex:338, 348–369`)

- **Source statement**: In Section 4.1, Assumption 5 (`root.tex:338`), the paper states that for $\alpha_j \in (0, 1]$ and $\|\theta_t^j - \theta_{t-1}^j\| \le R_\Delta$:
  1. $1 \le \Gamma(2 - \alpha_j) \le 1.6$ with $c_\Gamma = \Gamma(2) = 1$ and $C_\Gamma = \Gamma(1) = 1$;
  2. $c_\Delta = \delta^{1 - \alpha_{j,\min}}$ and $C_\Delta = (\delta + R_\Delta)^{1 - \alpha_{j,\max}}$ bracket $(\|\theta_t^j - \theta_{t-1}^j\| + \delta)^{1 - \alpha_j}$, where $\alpha_{j,\min} = \min_{j,t} \alpha_j$ and $\alpha_{j,\max} = \max_{j,t} \alpha_j$.
  In Proposition 1 (`root.tex:348–369`), the warm-start step $t = 1$ gives $\|\theta_1^j - \theta_0^j\| \le \mu_0 (G + \sigma)$, which is then asserted to be bounded by $R_\Delta = \mu_0 (C_\Delta / c_\Gamma) (G + \sigma)$.
- **Note**:
  1. By log-convexity of $\Gamma$ on $(0, \infty)$ (`Bohr–Mollerup`), $\Gamma$ attains its minimum on $[1, 2]$ in the interior near $1.4616$, and $\Gamma(3/2) = \sqrt{\pi}/2 \approx 0.8862 < 1$. Thus $1 \le \Gamma(2 - \alpha_j)$ fails for $\alpha_j \in (0, 1)$, and $\Gamma(2 - \alpha_j) \le 1$ holds throughout $[1, 2]$ instead of $1 \le \Gamma(2 - \alpha_j)$.
  2. When $\delta + R_\Delta > 1$, the map $\alpha \mapsto (\delta + R_\Delta)^{1 - \alpha}$ is decreasing in $\alpha$, so its maximum over $\alpha \in [\alpha_{\min}, \alpha_{\max}]$ occurs at $\alpha_{\min}$ rather than $\alpha_{\max}$. Symmetrically, when $\delta > 1$, $\alpha \mapsto \delta^{1 - \alpha}$ is decreasing in $\alpha$, so $\delta^{1 - \alpha_{\min}}$ exceeds $(r + \delta)^{1 - \alpha}$ for $r = 0$ and $\alpha > \alpha_{\min}$.
  3. At $t = 1$, $\mu_0 (G + \sigma) \le \mu_0 (C_\Delta / c_\Gamma) (G + \sigma)$ requires $1 \le C_\Delta / c_\Gamma$ (which holds automatically under the repaired constants $C_\Delta = \max(1, \delta + R_\Delta) \ge 1$ and $c_\Gamma \le 1$, whereas the unadjusted $(\delta + R_\Delta)^{1 - \alpha_{\max}}$ could be strictly less than $1$ when $\delta + R_\Delta < 1$).
- **Lean counterexamples**:
  - `Papers.arxiv_2503_13764.not_one_le_gamma_two_sub_alpha` (`Counterexamples.lean`) disproves $\forall \alpha \in (0, 1],\, 1 \le \Gamma(2 - \alpha)$ at $\alpha = 1/2$.
  - `Papers.arxiv_2503_13764.not_rpow_le_rpow_one_sub_alpha_max` (`Counterexamples.lean`) exhibits $\delta = 1, R_\Delta = 1, r = 1, \alpha = 1/2 \in (0, 1], \alpha_{\max} = 1$, where $(r + \delta)^{1 - \alpha} = \sqrt{2} > 1 = (\delta + R_\Delta)^{1 - \alpha_{\max}}$.
  - `Papers.arxiv_2503_13764.not_rpow_min_le_rpow` (`Counterexamples.lean`) exhibits $\delta = 2, R_\Delta = 1, r = 0, \alpha_{\min} = 1/2, \alpha = 1$, where $(r + \delta)^{1 - \alpha} = 1 < \sqrt{2} = \delta^{1 - \alpha_{\min}}$.
- **Formalized statement**:
  - `gamma_two_sub_alpha_bounds` (`CaputoAndAlgorithm.lean`) proves $\frac{1}{2} \le \Gamma(2 - \alpha) \le 1$ for all $\alpha \in (0, 1]$.
  - `fractional_offset_power_bounds` (`CaputoAndAlgorithm.lean`) proves $\min(1, \delta) \le (r + \delta)^{1 - \alpha} \le \max(1, \delta + R_\Delta)$ for all $\delta > 0$, $0 \le r \le R_\Delta$, and $\alpha \in (0, 1]$ (without $\alpha_{\min}$ or $\alpha_{\max}$ parameters), yielding `effectiveLayerStepSize_mem_Icc`.
  - `bounded_iterates` (`BoundsAndDescent.lean`) formalizes Proposition 1 (`root.tex:348–369`) explicitly assuming `1 ≤ C_Δ / c_Γ`.

### 2. Elementary Power Inequality and Determinant Moment Step in Lemma 1 (`root.tex:371–456`)

- **Source statement**: In the proof of Lemma 1 (`root.tex:426–429`), the paper asserts:
  1. $(1 + x)^{d_j} \le 1 + x^{d_j}$ for $x \ge 0$;
  2. $\mathbb{E}_\theta[(1 + \varepsilon^{-\xi} \sqrt{\lambda_{\max}})^{d_j}] \le (1 + \varepsilon^{-\xi} \mathbb{E}_\theta[\sqrt{\lambda_{\max}}])^{d_j}$.
- **Note**:
  1. For $d_j \ge 2$ and $x > 0$, $(1 + x)^{d_j} > 1 + x^{d_j}$ by the binomial expansion (e.g., $(1 + 1)^2 = 4 > 2 = 1 + 1^2$).
  2. For $d_j \ge 2$, the function $u \mapsto (1 + \varepsilon^{-\xi} u)^{d_j}$ is convex rather than concave on $[0, \infty)$, so Jensen's inequality runs in the opposite direction ($\mathbb{E}[(1 + X)^{d_j}] \ge (1 + \mathbb{E}[X])^{d_j}$). Moreover, under only the second-moment bound $\mathbb{E}[\|g^j(\theta^t)\|^2] \le G^2 + \sigma^2$ (without standing Assumption 6's pointwise bound $\|g^j(\theta^t)\| \le G + \sigma$), the degree-$d_j$ expectation $\mathbb{E}[\det(I_{d_j} + \varepsilon^{-\xi} \widehat{F}_j(\theta)^{1/2})]$ is not uniformly bounded for $d_j \ge 3$ (e.g., an EMA of three orthogonal gradient directions with a common heavy-tailed scalar amplitude $R$ satisfying $\mathbb{E}[R^2] \le G^2 + \sigma^2$ can have $\mathbb{E}[R^3] = \infty$).
- **Lean counterexamples**:
  - `Papers.arxiv_2503_13764.not_one_add_pow_le_one_add_pow` (`Counterexamples.lean`) disproves $(1 + x)^d \le 1 + x^d$ at $x = 1, d = 2$.
  - `Papers.arxiv_2503_13764.not_expected_one_add_pow_le_pow_expected` (`Counterexamples.lean`) exhibits a uniform two-point probability space where $(1 + \mathbb{E}[X])^2 = 4 < 5 = \mathbb{E}[(1 + X)^2]$.
- **Formalized statement**:
  - Under standing Assumption 6 ($\|g^j(\theta^t)\| \le G + \sigma$), `trace_emaFisherMatrix_le` (`BoundsAndDescent.lean`) proves the pointwise deterministic trace bound $\operatorname{Tr}(\widehat{F}_j(\theta^t)) \le (G + \sigma)^2$, while `expected_trace_emaFisherMatrix_le` proves $\mathbb{E}[\operatorname{Tr}(\widehat{F}_j(\theta^t))] \le G^2 + \sigma^2$ under bounded second moments. Assuming the pointwise deterministic trace bound `∀ j ω, (Fhat j ω).trace ≤ (G + σ) ^ 2` supplied by Assumption 6, `twoSed_measure_bound` (`BoundsAndDescent.lean`) establishes the uniform upper bound
    $$d_\zeta^j(\varepsilon) \le \max_k \left( \zeta d_k + (1 - \zeta) \frac{d_k \log(1 + \varepsilon^{-\xi} (G + \sigma))}{\xi \log(1/\varepsilon)} \right)$$
    validly via `det_one_add_smul_psdMatrixSqrt_le_pow` and integral monotonicity (`integral_mono`).

### 3. Compatibility Conditions and Sharp Descent Bounds in Lemma 2 (`root.tex:460–507`)

- **Source statement**: Lemma 2 (`root.tex:460–507`) states:
  $$\mathbb{E}[f(\theta^{t+1}) \mid \theta^t] \le f(\theta^t) - \sum_j \eta_t^j \frac{c_\Gamma}{2 C_\Delta} \|\nabla^j f(\theta^t)\|^2 + \sum_j (\eta_t^j)^2 \frac{C_\Delta^2}{c_\Gamma^2} (G^2 + \sigma^2).$$
- **Note**: In `root.tex:480–504`, $L_{\mathrm{sm}}$-smoothness directly gives linear coefficient $1$ (or $1/2$ in `root.tex:492` under $\eta_t^j \le 1/L_{\mathrm{sm}}$) and quadratic coefficient $L_{\mathrm{sm}}/2$, whereas the final display replaces $1$ by $\frac{c_\Gamma}{2 C_\Delta}$ and drops $L_{\mathrm{sm}}/2$ in favor of $\frac{C_\Delta^2}{c_\Gamma^2}$. Comparing those rescaled constants against the sharp smoothness coefficients $(1, L_{\mathrm{sm}}/2)$ yields the exact compatibility conditions $c_\Gamma \le 2 C_\Delta$ (automatic under the repaired Assumption 5 bounds $c_\Gamma \le 1 \le C_\Delta$) and $L_{\mathrm{sm}} c_\Gamma^2 \le 2 C_\Delta^2$ (violated for general parameters unless $C_\Delta$ is enlarged so that $C_\Delta \ge \sqrt{L_{\mathrm{sm}}/2}\, c_\Gamma$).
- **Lean counterexample**:
  - `Papers.arxiv_2503_13764.not_descent_lemma_without_coeff_bounds` (`Counterexamples.lean`) exhibits the convex $100$-smooth bounded-gradient objective $f(\theta) = \sqrt{\|10\theta\|^2 + 1} - 1$ ($G = 10$, global minimum at $0$), $\sigma = 10$, $c_\Gamma = 1/2$, $C_\Delta = 1$, $\theta^t = 0$, and $\eta_t = 1/100 \le 1/L_{\mathrm{sm}}$ with unbiased bounded-variance stochastic gradient over a non-Dirac probability space, where $\mathbb{E}[f(\theta^{t+1})] = \sqrt{2} - 1 > 0.08 = f(\theta^t) - 0 + (\eta_t)^2 (C_\Delta^2 / c_\Gamma^2)(G^2 + \sigma^2)$.
- **Formalized statements**:
  - `one_step_smooth_layer_bound`, `condExp_descent_lemma_sharp`, and `expected_descent_lemma_sharp` (`BoundsAndDescent.lean`) prove the unconditioned sharp $L_{\mathrm{sm}}$-smoothness descent inequalities with coefficients $1$ and $L_{\mathrm{sm}}/2$ (requiring no side conditions on $c_\Gamma, C_\Delta, L_{\mathrm{sm}}$).
  - `condExp_descent_lemma` and `expected_descent_lemma` (`BoundsAndDescent.lean`) formalize Lemma 2 with the paper's rescaled constants $\frac{c_\Gamma}{2 C_\Delta}$ and $\frac{C_\Delta^2}{c_\Gamma^2}$ under the explicit compatibility hypotheses `hcoeff1 : c_Γ ≤ 2 * C_Δ` and `hcoeff2 : L_sm * c_Γ ^ 2 ≤ 2 * C_Δ ^ 2`.

### 4. Suboptimality-vs-Gradient Inequality and Error-Bound Requirement in Theorem 3 (`root.tex:510–593`)

- **Source statement**: Theorem 3 (`root.tex:510–593`) states that under convexity, $L$-smoothness, and bounded gradients alone, $\min_{1 \le s \le T} \mathbb{E}[f(\theta^s) - f(\theta^\star)] = \mathcal{O}(1/\sqrt{T})$ as $T \to \infty$, using in `root.tex:577` the step:
  $$\sum_{t=1}^T \mathbb{E}[f(\theta^t) - f(\theta^\star)] \le C_1 \sum_{t=1}^T \mathbb{E}\left[\sum_j \eta_t^j \|\nabla^j f(\theta^t)\|^2\right].$$
- **Note**:
  1. The display inequality at `root.tex:577` is false in general: at any point where $\|\nabla f(\theta)\|$ is small relative to $f(\theta) - f(\theta^\star)$ (or for small step sizes $\eta_t^j$), the left-hand side strictly exceeds the right-hand side.
  2. Even for deterministic gradient descent with step sizes $\eta_t \asymp t^{-1/2}$, convexity, $L$-smoothness, and $\|\nabla f\| \le G$ alone cannot yield a uniform $\mathcal{O}(1/\sqrt{T})$ objective-value rate without either a Polyak–Łojasiewicz / strong-convexity error bound or an explicit bound on the initial distance $\mathbb{E}[\|\theta^1 - \theta^\star\|^2]$ (together with a $(1 + \log T)/\sqrt{T}$ numerator from $\sum_{t=1}^T \mu_t^2 \le \mu_0^2(1 + \log T)$): starting at $\theta^1 = (2 \mu_0 (C_\Delta / c_\Gamma) + 1)\sqrt{T}$ on the $1$-smooth convex bounded-gradient pseudo-Huber objective $f(\theta) = \sqrt{\|\theta\|^2 + 1} - 1$, each step moves by at most $\eta_t \le \mu_t (C_\Delta / c_\Gamma)$, so the cumulative displacement over $s - 1 < T$ steps is at most $\sum_{t=1}^{s-1} \eta_t \le 2 \mu_0 (C_\Delta / c_\Gamma)\sqrt{T}$, giving $\min_{1 \le s \le T} (f(\theta^s) - f(0)) \ge \sqrt{T + 1} - 1 \to \infty$ (refuting the display inequality `root.tex:587`, whose right-hand side remains $\mathcal{O}(1)$).
  3. In `root.tex:561,569,581,587`, the paper lowers $\sum_j \eta_t^j \ge L \mu_t (c_\Delta / C_\Gamma)$ and carries an extra factor of $L$ into the denominator of the final rate, and `root.tex:581,587` also omits the $(C_\Delta / c_\Gamma)^2$ factor from the numerator relative to `root.tex:556`. For general layerwise gradients, $\sum_j \eta_t^j \|\nabla^j f(\theta^t)\|^2 \ge \mu_t (c_\Delta / C_\Gamma) \sum_j \|\nabla^j f(\theta^t)\|^2 = \mu_t (c_\Delta / C_\Gamma) \|\nabla f(\theta^t)\|^2$ carries factor $1$ (not $L$) in the denominator, while the numerator error sum $\sum_j (\eta_t^j)^2 \le L \mu_t^2 (C_\Delta / c_\Gamma)^2$ retains both $L$ and $(C_\Delta / c_\Gamma)^2$.
- **Lean counterexamples**:
  - `Papers.arxiv_2503_13764.pseudoHuberObj_convex`, `Papers.arxiv_2503_13764.pseudoHuberObj_hasLipschitzGrad`, and `Papers.arxiv_2503_13764.norm_pseudoHuberGrad_lt_one` (`Counterexamples.lean`) certify that $f(\theta) = \sqrt{\|\theta\|^2 + 1} - 1$ is globally convex, $1$-smooth, and satisfies $\|\nabla f(\theta)\| < 1$ everywhere with global minimum at $0$.
  - `Papers.arxiv_2503_13764.not_sum_suboptimality_le_weighted_grad_norm_sq` (`Counterexamples.lean`) disproves `root.tex:577` for every $T \ge 1$, every $C_1 > 0$, and every valid step-size bracket $[\mu_t c_\Delta / C_\Gamma, \mu_t C_\Delta / c_\Gamma]$ along an exact gradient-descent trajectory on `LayerParamSpace (fun _ : Fin 1 ↦ 1)` over a non-Dirac probability space (with explicit `Integrable` guards for both integrands) for $f(\theta) = \sqrt{\|\theta\|^2 + 1} - 1$.
  - `Papers.arxiv_2503_13764.not_suboptimality_uniform_in_init_dist` (`Counterexamples.lean`) constructs for every $T \ge 2$ and every valid step-size bracket $[\mu_t c_\Delta / C_\Gamma, \mu_t C_\Delta / c_\Gamma]$ an exact gradient-descent trajectory of $f(\theta) = \sqrt{\|\theta\|^2 + 1} - 1$ starting at $\|\theta^1\| = (2\mu_0 (C_\Delta / c_\Gamma) + 1)\sqrt{T}$ (so $f(\theta^1) - f(0) \le (2\mu_0 (C_\Delta / c_\Gamma) + 1)\sqrt{T}$) whose minimum objective gap over $1 \le s \le T$ is at least $\sqrt{T + 1} - 1$.
  - `Papers.arxiv_2503_13764.not_theorem3_display_587` (`Counterexamples.lean`) directly refutes the display inequality at `root.tex:587` for every valid parameter tuple $(C_1, C_2, \mu_0, c_\Gamma, C_\Gamma, c_\Delta, C_\Delta)$ over a non-Dirac probability space with explicit integrability guards, exhibiting $T \ge 2$ and an exact gradient-descent trajectory of $f(\theta) = \sqrt{\|\theta\|^2 + 1} - 1$ where the right-hand side of `root.tex:587` is strictly smaller than $\min_{1 \le s \le T} \mathbb{E}[f(\theta^s) - f(0)]$.
- **Amended formulations (`Convergence.lean`)**:
  - `min_expected_grad_norm_sq_bound` and `min_expected_grad_norm_sq_bound_of_smooth`: Under the paper's standing assumptions, prove the stationarity rate $\min_{1 \le s \le T} \mathbb{E}[\|\nabla f(\theta^s)\|^2] = \mathcal{O}((1 + \log T)/\sqrt{T})$.
  - `min_expected_suboptimality_pl` and `min_expected_suboptimality_pl_of_smooth`: Under the Polyak–Łojasiewicz / strong-convexity error bound $\frac{1}{2}\|\nabla f(\theta)\|^2 \ge \mu_{\mathrm{PL}}(f(\theta) - f_\star)$, prove $\min_{1 \le s \le T} \mathbb{E}[f(\theta^s) - f_\star] = \mathcal{O}((1 + \log T)/\sqrt{T})$.
  - `min_expected_suboptimality_uniform_lyapunov`: Under general convexity with uniform layer step sizes $\eta_t^j = \eta_t$ and bounded initial distance $\mathbb{E}[\|\theta^1 - \theta_\star\|^2]$, proves $\min_{1 \le s \le T} \mathbb{E}[f(\theta^s) - f_\star] = \mathcal{O}((1 + \log T)/\sqrt{T})$ via Euclidean Lyapunov telescoping.

### 5. Lower 2SED Formulation (Equations (7)–(8), `root.tex:236–254`)

- **Source statement**: Equations (7)–(8) (`root.tex:239–253`) define the layerwise Markovian Fisher Information Matrix $F_j(\theta_1, \dots, \theta_j)$ and the Lower 2SED recurrence $\underline{d}_\zeta^j(\varepsilon)$, deferring the first-layer value $\underline{d}_\zeta^1(\varepsilon)$ and the exact normalization of $d\Phi_j$ to Datres et al. (2024).
- **Formalized definitions**: `layerFisherInformationMatrix` (`FisherAnd2SED.lean`) formalizes Equation (7) together with symmetry (`isSymm_layerFisherInformationMatrix`) and positive semidefiniteness (`posSemidef_layerFisherInformationMatrix`). `layerLower2sedLogDetIntegral` and `lowerTwoScaleEffectiveDim` formalize Equation (8) directly as the double integral over `PrefixLayerParamSpace d j` ($\hat{\Theta}_j$) and `EuclideanSpace ℝ (Fin (d j))` ($\Theta_j$), explicitly parameterizing the unspecified first-layer value $\underline{d}_\zeta^1(\varepsilon)$ as `d1 : ℝ`.

## Source & Attribution

- **Title**: *Effective Dimension Aware Fractional-Order Stochastic Gradient Descent for Convex Optimization Problems*
- **Author(s)**: Mohammad Partohaghighi, Roummel Marcia, YangQuan Chen
- **Copyright**: Copyright © 2025 Mohammad Partohaghighi, Roummel Marcia, YangQuan Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.13764 (`arXiv:2503.13764v2`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all theoretical definitions, algorithmic update rules, propositions, lemmas, and convergence theorems of `arXiv:2503.13764v2` (`Sections 2–4`) in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (`2.1`–`2.2`, `Defs. 1–4`, `Eqs. 1–8`)**: Fisher Information Matrix (`Def. 1`), Empirical Fisher Information Matrix (`Def. 2`), Normalized Fisher Information Matrix (`Def. 3`), spectral determinant identity $\det(I + c F^{1/2}) = \prod_i (1 + c \sqrt{\lambda_i})$, Two-Scale Effective Dimension (`2SED`, `Def. 4`), and Markovian layerwise FIM and Lower 2SED (`Sec. 2.2.1`, `Eqs. 7–8`).
- **Section 3 (`3.1`–`3.3`, `Def. 5`, `Algorithm 1`)**: Caputo fractional derivative (`Def. 5`, `Eqs. 9–10`), adaptive layerwise fractional order $\alpha^j = \alpha_0 - \beta d_\zeta^j(\varepsilon) / d_{\max}$ (`Sec. 3.2`), and the 2SEDFOSGD update rule (`Sec. 3.3`, `Algorithm 1`).
- **Section 4.1 (`Assumptions 1–7`)**: Smoothness, convexity, step-size schedule $\mu_t = \mu_0 / \sqrt{t}$ and its summation bounds (`Assumption 7`), and corrected Gamma / offset-power brackets (`Assumption 5`).
- **Section 4.2 (`Proposition 1`, `Lemma 1`, `Lemma 2`)**: Iterate step bound (`Proposition 1`), exponential moving average (EMA) Fisher trace/spectral bounds and sharp 2SED upper bound (`Lemma 1`), and one-step conditional and total expectation descent inequalities (`Lemma 2`).
- **Section 4.3 (`Theorem 3`, `root.tex:510–593`)**: Telescoped weighted gradient-norm sum, stationarity convergence rate $\min_{1 \le s \le T} \mathbb{E}[\|\nabla f(\theta^s)\|^2] = \mathcal{O}((1 + \log T)/\sqrt{T})$, Polyak–Łojasiewicz / strong-convexity objective-gap rate $\min_{1 \le s \le T} \mathbb{E}[f(\theta^s) - f_\star] = \mathcal{O}((1 + \log T)/\sqrt{T})$, general convex Lyapunov objective-gap bound under uniform layer step sizes, and asymptotic vanishing.
- **Empirical benchmarks (`Section 5`)**: Numerical experiments (AR model, MNIST, CIFAR-100) are empirical evaluations and are out of scope.

Where intermediate inequalities or proof steps in `arXiv:2503.13764v2` (`Assumption 5`, `Lemma 1`, `Lemma 2`, and `Theorem 3` at `root.tex:510–593`) require side conditions or fail as stated, both formal Lean counterexamples on genuine carriers and sharp amended theorems are included; see `## Formalization Notes`.

## Module Map

| Source Section (`root.tex` in `arXiv:2503.13764v2`) | Lean Module | Key Declarations |
| --- | --- | --- |
| Sec. 2 (`2.1`–`2.2`), Defs. 1–4, Eqs. (1)–(8) (`lines 161–254`) | [`FisherAnd2SED.lean`](Papers/arxiv_2503_13764/FisherAnd2SED.lean) | `fisherInformationMatrix`, `empiricalFisherMatrix`, `normalizedFisherMatrix`, `psdMatrixSqrt`, `det_one_add_smul_psdMatrixSqrt_eq_prod`, `twoScaleEffectiveDim`, `layerFisherInformationMatrix`, `layerLower2sedLogDetIntegral`, `lowerTwoScaleEffectiveDim`, `noncollapse_fisher_and_2sed_witnesses` |
| Sec. 3 (`3.1`–`3.3`), Def. 5, Alg. 1; Sec. 4.1, Assump. 5 (`lines 255–303, 336–339`) | [`CaputoAndAlgorithm.lean`](Papers/arxiv_2503_13764/CaputoAndAlgorithm.lean) | `caputoDeriv`, `caputoDeriv_id_half_pos`, `adaptiveFractionalOrder`, `baseStepSize`, `effectiveLayerStepSize`, `gamma_two_sub_alpha_bounds`, `fractional_offset_power_bounds`, `LayerParamSpace`, `IsTwoSedFosgdTrajectory` |
| Sec. 4.1–4.2, Assump. 7, Prop. 1, Lemmas 1–2 (`lines 343–507`) | [`BoundsAndDescent.lean`](Papers/arxiv_2503_13764/BoundsAndDescent.lean) | `sum_baseStepSize_le`, `sum_baseStepSize_ge`, `sum_baseStepSize_sq_le`, `bounded_iterates`, `emaFisherMatrix`, `expected_trace_emaFisherMatrix_le`, `twoSed_measure_bound`, `condExp_descent_lemma_sharp`, `expected_descent_lemma_sharp`, `condExp_descent_lemma`, `expected_descent_lemma` |
| Sec. 4.3, Theorem 3 (`lines 510–593`) | [`Convergence.lean`](Papers/arxiv_2503_13764/Convergence.lean) | `weighted_grad_norm_sq_sum_bound`, `min_expected_grad_norm_sq_bound`, `min_expected_grad_norm_sq_bound_of_smooth`, `min_expected_suboptimality_pl`, `min_expected_suboptimality_pl_of_smooth`, `one_step_convex_lyapunov_bound`, `min_expected_suboptimality_uniform_lyapunov`, `tendsto_const_add_log_div_sqrt_sub_one_zero` |
| Counterexamples & non-vacuity (`lines 338, 426–593`) | [`Counterexamples.lean`](Papers/arxiv_2503_13764/Counterexamples.lean) | `not_one_le_gamma_two_sub_alpha`, `not_rpow_le_rpow_one_sub_alpha_max`, `not_rpow_min_le_rpow`, `not_one_add_pow_le_one_add_pow`, `not_expected_one_add_pow_le_pow_expected`, `not_descent_lemma_without_coeff_bounds`, `not_sum_suboptimality_le_weighted_grad_norm_sq`, `not_suboptimality_uniform_in_init_dist`, `not_theorem3_display_587`, `exists_nondegenerate_twoSedFosgd_pl_witness` |
