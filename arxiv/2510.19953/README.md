# On the Optimal Construction of Unbiased Gradient Estimators for Zeroth-Order Optimization (`arXiv:2510.19953v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shaocong Ma and Heng Huang, *"On the Optimal Construction of Unbiased Gradient Estimators for Zeroth-Order Optimization"* (`arXiv:2510.19953v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

During formalization of Shaocong Ma and Heng Huang, *"On the Optimal Construction of Unbiased Gradient Estimators for Zeroth-Order Optimization"* (`arXiv:2510.19953v1`), eight statement or proof discrepancies were identified in the compiled LaTeX source (`neurips_2025.tex`, `tex/main.tex`, `tex/appendix.tex`). Each item below gives the exact compiled location, summarizes the mathematical discrepancy, and points to both a compiling genuine-carrier counterexample and the amended theorem proved under standard Lean axioms in `Papers.arxiv_2510_19953`.

---

### 1. Missing Uniform-Selection Rescaling Factors in $\mathsf{P}_3$, $\mathsf{P}_2$, and $\mathsf{P}_1$

- **Source location**: Section 2.3, Equations (7), (8), and (9) (`tex/main.tex:125–137`), repeated in Appendix C (`tex/appendix.tex:182–189, 328–335, 377–379`).
- **Note**: With $\mathrm{U}_2 \sim \mathrm{Uniform}(\{0,1\})$, $\mathrm{U}_3 \sim \mathrm{Uniform}(\{0,1,2\})$, and $\mathrm{U}_4 \sim \mathrm{Uniform}(\{0,1,2,3\})$, each active branch occurs with probability $1/2$, $1/3$, or $1/4$, respectively, yet the displayed formulas omit the corresponding importance-sampling weights $2$, $3$, and $4$. Consequently, the unrescaled formulas (`rawEstimatorP3`, `rawEstimatorP2`, `rawEstimatorP1`) have conditional expectation equal to $1/2$, $1/3$, and $1/4$ times the telescoping summand (`integral_rawEstimatorP3`, `integral_rawEstimatorP2`, `integral_rawEstimatorP1`), and expected vector equal to $\frac{1}{2}\nabla f(x)$, $\frac{1}{3}\nabla f(x)$, and $\frac{1}{4}\nabla f(x)$ (`integral_gradient_rawEstimatorP3`, `integral_gradient_rawEstimatorP2`, `integral_gradient_rawEstimatorP1`).
- **Counterexamples**: `counterexample_rawEstimatorP3_biased`, `counterexample_rawEstimatorP2_biased`, and `counterexample_rawEstimatorP1_biased` in [BiasAnalysis.lean](Papers/arxiv_2510_19953/BiasAnalysis.lean) exhibit concrete `EuclideanSpace ℝ (Fin 1)` instances (`f y = ‖y‖ ^ 2 / 2`, `x = e₀`, `V = scaledSphereMeasure 1`, geometric PMF `p` and stepsize `μ`) satisfying every standing hypothesis while failing `InUnbiasedFamily` and gradient unbiasedness.
- **Formalization**: Rescaling the selected branches by `2`, `3`, and `4` (`estimatorP3`, `estimatorP2`, `estimatorP1` in [Defs.lean](Papers/arxiv_2510_19953/Defs.lean)) restores membership in `InUnbiasedFamily` and unbiasedness (`inUnbiasedFamily_estimatorP3`, `inUnbiasedFamily_estimatorP2`, `inUnbiasedFamily_estimatorP1` in [BiasAnalysis.lean](Papers/arxiv_2510_19953/BiasAnalysis.lean)).

---

### 2. Omitted $f(x) \neq 0$ Hypothesis in Lemma C.2 for $\mathsf{P}_1$

- **Source location**: Appendix C.1, Lemma C.2 (`tex/appendix.tex:177–179`).
- **Note**: Whereas Theorem 3.1(a) (`tex/main.tex:155`) and Theorem C.1(a) (`tex/appendix.tex:152`) include $f(x) \neq 0$, Lemma C.2 states infinite variance solely under $\nabla^2 f(x) \succ 0$, omitting $f(x) \neq 0$. At a zero root $f(x) = 0$ with positive definite Hessian, $|f(x + \mu_n v)| = O(\mu_n^2)$ cancels the $\mu_n^{-1}$ singularity and keeps the second moment finite.
- **Counterexample**: `counterexample_lemma_variance_p1` in [SpecificVariances.lean](Papers/arxiv_2510_19953/SpecificVariances.lean) constructs `f y = ‖y‖ ^ 2 / 2` on `EuclideanSpace ℝ (Fin 2)` at `x = 0` (`f 0 = 0`, Hessian `I` positive definite) with `p = geometricPMF (1 / 2)` and `μ = geometricStepsize 1 (1 / 2)`, proving `MemLp _ 2` and `estimatorVarianceENNReal ... ≠ ⊤`.
- **Formalization**: Assuming $f(x) \neq 0$ (even under continuity of $f$ at $x$ alone, without needing $\nabla^2 f(x) \succ 0$) yields infinite variance (`estimatorVarianceENNReal_estimatorP1_eq_top_of_ne_zero`, `not_memLp_two_estimatorP1_of_ne_zero`, `lemma_variance_p1_repaired`, `thm_variance_p1` in [SpecificVariances.lean](Papers/arxiv_2510_19953/SpecificVariances.lean)).

---

### 3. Understated Relative Variance Excess for $\mathsf{P}_3$

- **Source location**: Section 3.1, Theorem 3.1(b) (`tex/main.tex:160`); Appendix C, Theorem C.1(c) (`tex/appendix.tex:159–160`) and Lemma C.5 (`tex/appendix.tex:368–399`).
- **Note**: The appendix calculation replaces the difference quotients $\Delta_1 = \nabla f(x)^\top v + \delta_1(v)$ and $(\Delta_{n+1}-\Delta_n)/p_n = (\delta_{n+1}(v)-\delta_n(v))/p_n$ with the remainder $\delta_1(v)$ alone, dropping both the directional derivative $\nabla f(x)^\top v$ and the uniform-selection rescaling factor $2$. This yields the stated inequality $\mathrm{Var}[\mathsf{P}_3(n,v)v] \le \mathrm{Var}[\mathsf{P}_4(n,v)v] + \frac{L^2}{8}d^3\mu_1^2 + \frac{L^2}{8}d^3\varrho$.
- **Counterexample**: `counterexample_lemma_variance_p3` in [SpecificVariances.lean](Papers/arxiv_2510_19953/SpecificVariances.lean) takes `f y = ‖y‖ ^ 2 / 2` (`L = 1`) on `EuclideanSpace ℝ (Fin 2)` at `x = EuclideanSpace.single 0 10` with `p = geometricPMF (1 / 2)` and `μ = geometricStepsize 1 (1 / 2)`, where all standing assumptions hold yet $\mathrm{Var}[\mathsf{P}_3 v] = \mathrm{Var}[\mathsf{P}_4 v] + 208 > \mathrm{Var}[\mathsf{P}_4 v] + 2$.
- **Formalization**: `lemma_variance_p3_repaired` and `thm_variance_p3_repaired` in [SpecificVariances.lean](Papers/arxiv_2510_19953/SpecificVariances.lean) prove the sharp bounds
  $$\mathrm{Var}[\mathsf{P}_3 v] \le \mathrm{Var}[\mathsf{P}_4 v] + 2d\|\nabla f(x)\|^2 + \frac{7}{4}L^2 d^3 \mu_1^2 + \frac{1}{4}L^2 d^3 \varrho \le (3d-1)\|\nabla f(x)\|^2 + \frac{7}{4}L^2 d^3 \mu_1^2 + \frac{1}{2}L^2 d^3 \varrho.$$

---

### 4. Infinite Variance of $\mathsf{P}_2$ at Non-Critical Points ($\nabla f(x) \neq 0$)

- **Source location**: Section 3.1, Theorem 3.1(b) (`tex/main.tex:158–159`); Appendix C, Theorem C.1(b) (`tex/appendix.tex:155–158`) and Lemma C.4 (`tex/appendix.tex:319–359`).
- **Note**: When $\mathrm{U}_3 = 1$ or $\mathrm{U}_3 = 2$, `estimatorP2` evaluates a single difference quotient scaled by $1/p_n$ without subtracting the paired term, so the conditional value includes $\pm \frac{3}{p_n}(\nabla f(x)^\top v + \delta_m(v))$. The proof in `tex/appendix.tex` drops the linear term $\nabla f(x)^\top v$; however, whenever $\nabla f(x) \neq 0$, squaring and summing over $n \in \mathbb{N}_+$ against $p_n$ yields $\sum_{n=1}^\infty p_n \cdot p_n^{-2} = \sum_{n=1}^\infty p_n^{-1} = +\infty$, regardless of whether $\varrho < \infty$ or $\varphi < \infty$.
- **Counterexample**: `estimatorVarianceENNReal_estimatorP2_eq_top_of_grad_ne_zero` and `counterexample_lemma_variance_p2` in [SpecificVariances.lean](Papers/arxiv_2510_19953/SpecificVariances.lean) prove that for `f y = ‖y‖ ^ 2 / 2`, `x = EuclideanSpace.single 0 1` (`∇ f x ≠ 0`), `p = geometricPMF (1 / 2)`, and `μ = geometricStepsize 1 (1 / 2)`, both `varrho` and `varphi` are finite yet `estimatorP2` has variance `⊤` and fails `MemLp _ 2`.
- **Formalization**: At critical points $\nabla f(x) = 0$ (assuming finite $\varrho$ and $\varphi$), `lemma_variance_p2_at_critical_point` in [SpecificVariances.lean](Papers/arxiv_2510_19953/SpecificVariances.lean) proves the amended bound
  $$\mathrm{Var}[\mathsf{P}_2 v] \le \mathrm{Var}[\mathsf{P}_4 v] + \frac{3}{4}L^2 d^3 \mu_1^2 + \frac{3}{2}L^2 d^3 \varrho + \frac{9}{4}L^2 d^3 \varphi.$$

---

### 5. Missing $s^2$ Factor in the Zipf $\varphi$ Upper Bound

- **Source location**: Section 3.2, Example 3.4 (`tex/main.tex:224–230`); Appendix C, Zipf's $\mathsf{P}_k$-Estimators derivation (`tex/appendix.tex:551–595`).
- **Note**: For $s > 3$, the derivation estimates $\sum_{j=n}^\infty j^{-s} \le \int_{n-1}^\infty x^{-s}\,dx = \frac{(n-1)^{1-s}}{s-1}$ for all $n \ge 1$ and substitutes $(n-1)^{1-s} \mapsto n^{1-s}$. At $n = 1$, the integral diverges and the actual tail sum is $\zeta(s)$; combining the exact $n=1$ term with the $n \ge 2$ tail bound introduces a constant factor in $s$, so $\varphi \le \frac{\zeta(s-2)}{(s-1)^2 \zeta(s)} \mu_1^2$ does not hold without an $s$-dependent prefactor.
- **Counterexample**: `counterexample_example_zipf_varphi` in [OptimalSampling.lean](Papers/arxiv_2510_19953/OptimalSampling.lean) proves at `s = 4`, `μ₁ = 1` that the `varphi` series is summable and satisfies $\varphi \ge \zeta(4) \ge 1$, whereas $\frac{\zeta(2)}{9\zeta(4)} \le \frac{2}{9} < 1$.
- **Formalization**: `varphi_zipf_le_repaired` in [OptimalSampling.lean](Papers/arxiv_2510_19953/OptimalSampling.lean) proves $\varphi \le \frac{s^2 \zeta(s-2)}{(s-1)^2 \zeta(s)} \mu_1^2$ for all $s > 3$.

---

### 6. Gradient-Norm Term vs. Function-Value Gap in Lemma D.2

- **Source location**: Appendix D, Lemma D.2 (`tex/appendix.tex:653–656`).
- **Note**: Citing Proposition 2 of Khaled & Richtárik (2022, *Transactions on Machine Learning Research*), the lemma states $\mathbb{E}\|\nabla f(x;\xi)\|^2 \le L\|\nabla f(x)\|^2 + 2L(f^* - \mathbb{E}_{\xi\sim\Xi} f^*_\xi)$ instead of $2L(f(x) - f^*) + 2L(f^* - \mathbb{E}_{\xi\sim\Xi} f^*_\xi)$.
- **Counterexample**: `counterexample_lemma_0` in [Convergence.lean](Papers/arxiv_2510_19953/Convergence.lean) instantiates a deterministic unit probability space (`Ξ = Unit`), `F _ y = ‖y‖ ^ 2 / 4` (`L = 1 / 2`, `f^* = f^*_\xi = 0`), and `x = EuclideanSpace.single 0 2`, where $\mathbb{E}\|\nabla f(x;\xi)\|^2 = 1$ while $L\|\nabla f(x)\|^2 + 2L(f^* - \mathbb{E} f^*_\xi) = 1/2$.
- **Formalization**: `lemma_0_repaired` in [Convergence.lean](Papers/arxiv_2510_19953/Convergence.lean) (via `Optimization.integral_norm_grad_sq_le_expected_smoothness` in [ExpectedSmoothness.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/FirstOrder/ExpectedSmoothness.lean)) establishes $\mathbb{E}\|\nabla f(x;\xi)\|^2 \le 2L(f(x) - f^*) + 2L(f^* - \mathbb{E}_{\xi\sim\Xi} f^*_\xi)$.

---

### 7. Expected Smoothness Regime and Constants for Stochastic $\mathsf{P}_k$ (Lemma D.4)

- **Source location**: Appendix D, Lemma D.4 (`tex/appendix.tex:672–697`).
- **Note**: Using Lemma D.2 and Theorem 3.1 yields an $(A = 0, B = dL)$ BC expected-smoothness bound for $k = 2, 3, 4$ with $C_2 = \frac{28}{12}L^2$ and $C_3 = \frac{3}{4}L^2$. Because of Items 3, 4, and 6 above: (i) for $k = 2$, `stochasticEstimatorP2` has variance `⊤` (and is not in $L^2$) at every point with $\nabla f(x;\xi) \neq 0$ even when $\varrho = \mu_1^2$ and $\varphi \le 2\mu_1^2$; (ii) the $(A = 0, B = dL)$ BC inequality fails even for $k = 4$; and (iii) in the ABC regime for $k = 3$, the parameters become $A = 3dL$, $C_3 = \frac{9}{4}L^2$, and gap coefficient $6dL$.
- **Counterexample**: `counterexample_lemma_2` in [Convergence.lean](Papers/arxiv_2510_19953/Convergence.lean) uses `F _ y = ‖y‖ ^ 2 / 4` (`L = 1 / 2`), `x = EuclideanSpace.single 0 4`, `p = geometricPMF (1 / 4)`, and `μ = tailStepsize (1 / 10) p` (`ϱ = μ₁^2`, `φ = (16/9) μ₁^2 ≤ 2 μ₁^2`), proving both that `stochasticEstimatorP2` has variance `⊤` and fails `MemLp _ 2`, and that `stochasticEstimatorP4` has second moment `8 > 161/40`.
- **Formalization**: `lemma_2_repaired_p4_sharp` ($A = dL, B = 0, C = \frac{L^2}{4}d^3\mu_1^2 + 2dL\Delta$), `lemma_2_repaired_p4` (with $C_4 = \frac{5}{4}L^2$), `lemma_2_repaired_p4_deterministic_bc` (BC regime when $f$ is deterministic without stochastic sample variation), and `lemma_2_repaired_p3` ($A = 3dL, B = 0, C = \frac{9}{4}L^2 d^3\mu_1^2 + 6dL\Delta$) in [Convergence.lean](Papers/arxiv_2510_19953/Convergence.lean).

---

### 8. Stepsize Horizon Condition and Exponential Prefactor in SGD Convergence (Corollary 3.5 / Corollary D.1)

- **Source location**: Section 3.3, Corollary 3.5 (`tex/main.tex:241–245`); Appendix D, Corollary D.1 (`tex/appendix.tex:631–649`).
- **Note**: Invoking the BC regime (Lemma D.3) rather than the Khaled & Richtárik (2022) ABC theorem with $A = dL$ ($k = 4$) or $A = 3dL$ ($k = 3$), the corollary allows any $\eta \in (0, 1/(L^2 d)]$ without the horizon restriction $L A \eta^2 T \le 1$ (namely $L^2 d \eta^2 T \le 1$ for $k = 4$ and $3 L^2 d \eta^2 T \le 1$ for $k = 3$), omits the factor $e = \exp(1)$ from Theorem 2 of Khaled & Richtárik (2022), and retains $k = 2$ and the unadjusted $k = 3$ constants. (In addition, the appendix complexity display `tex/appendix.tex:647` carries `12 \underline{\delta} L / \epsilon^2` in place of the ABC condition $L A \eta^2 T \le 1$, which is satisfied by $\eta = 1 / (2 L \sqrt{d T})$.)
- **Counterexample**: `counterexample_cor_sgd_convergence` in [Counterexamples.lean](Papers/arxiv_2510_19953/Counterexamples.lean) constructs `F _ y = ‖y‖ ^ 2 / 8` on `EuclideanSpace ℝ (Fin 2)` (`L = 1 / 4`, `d = 2`), `x₀ = EuclideanSpace.single 0 4`, `p = geometricPMF (1 / 4)`, `μ₁ = 1 / 10`, and `η = 8 = 1 / (L ^ 2 * d)`, proving `∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P = 5 ^ t` for every `t : ℕ`, so $\min_{t < T} \mathbb{E}\|\nabla f(x_t)\|^2 = 1$ strictly violates both the literal BC bound and its $\exp(1)$-scaled version for all `T ≥ 10`.
- **Formalization**: `cor_sgd_convergence_repaired_p4_sharp`, `cor_sgd_convergence_repaired_p4`, `cor_sgd_convergence_repaired_p3`, and optimal $O(d/\varepsilon^4)$ sample complexity bounds `cor_sgd_sample_complexity_p4` and `cor_sgd_sample_complexity_p3` in [SGDConvergence.lean](Papers/arxiv_2510_19953/SGDConvergence.lean), together with the intended-domain joint non-vacuity witness `exists_joint_stochastic_zoo_sgd_witness` in [Counterexamples.lean](Papers/arxiv_2510_19953/Counterexamples.lean).

## Source & Attribution

- **Title**: *On the Optimal Construction of Unbiased Gradient Estimators for Zeroth-Order Optimization*
- **Author(s)**: Shaocong Ma, Heng Huang
- **Copyright**: Copyright © 2025 Shaocong Ma, Heng Huang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.19953 (`arXiv:2510.19953v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**: All compiled definitions, examples, lemmas, propositions, theorems, and corollaries from Sections 1–3 and Appendices A–D of `arXiv:2510.19953v1`. Where formalization uncovered statement discrepancies in the source text (eight items detailed in `## Formalization Notes`), both explicit genuine-carrier counterexamples to the literal source claims and sharp amended theorems are proved.
- **Empirical sections outside mathematical scope**: Section 4 (Experiments) and Appendix E (Experimental Details) present numerical gradient MSE plots on synthetic regression/classification objectives and OPT-1.3B training-loss curves on SST-2; those experimental benchmarks contain no mathematical theorems and are not formalized.

## Module Map

All modules live under [Papers/arxiv_2510_19953/](Papers/arxiv_2510_19953/) (`namespace Papers.arxiv_2510_19953`):

- [Defs.lean](Papers/arxiv_2510_19953/Defs.lean) — finite-difference quotients (`diffQuotient`), Taylor remainders (`diffRemainder`), telescoping terms (`telescopingTerm`), variance functionals (`varrho`, `varphi`), isotropic direction distributions (`HasIsotropicSecondMoment`, `scaledSphereMeasure`), unbiased estimator family (`InUnbiasedFamily`), raw and rescaled constructions `P_1`–`P_4`, and reverse-tail / Geometric / Zipf schedules.
- [BiasAnalysis.lean](Papers/arxiv_2510_19953/BiasAnalysis.lean) — telescoping partial sums, positive-integer convergence predicates and Riemann series rearrangement theorem, smoothness absolute convergence (`prop_abs_conv`), exponential/polynomial decay examples, unbiasedness theorems (`thm_unbiased_directional`, `thm_unbiased_gradient`), unbiasedness of rescaled `estimatorP1`–`estimatorP4`, and bias counterexamples (`counterexample_rawEstimatorP3_biased`, `_P2_`, `_P1_`).
- [VarianceAnalysis.lean](Papers/arxiv_2510_19953/VarianceAnalysis.lean) — variance of the random directional-derivative estimator (`variance_directionalGradEstimator`), difference-remainder smoothness bounds, general variance identity and decomposition relative to `estimatorP4`, and `estimatorP4` variance upper bounds (`lemma_variance_p4_sharp`, `thm_variance_p4`).
- [OptimalSampling.lean](Papers/arxiv_2510_19953/OptimalSampling.lean) — sharp Cauchy–Schwarz lower bounds and optimizer characterizations for `varrho` and `varphi` (`prop_lower_bound_varrho`, `prop_lower_bound_varphi`), parameter-agnostic reverse-tail optimality (`varrho_tailStepsize`), Geometric formulas (`varrho_geometric`, `varphi_geometric`), Zipf `varrho = μ₁ ^ 2` (`varrho_zipf`), the `s = 4` counterexample (`counterexample_example_zipf_varphi`), and the repaired `s ^ 2`-scaled Zipf `varphi` bound (`varphi_zipf_le_repaired`).
- [SpecificVariances.lean](Papers/arxiv_2510_19953/SpecificVariances.lean) — `P_1` infinite-variance theorems and `x = 0` counterexample (`estimatorVarianceENNReal_estimatorP1_eq_top_of_ne_zero`, `counterexample_lemma_variance_p1`), `P_3` square-integrability, repaired variance bounds, and counterexample (`lemma_variance_p3_repaired`, `thm_variance_p3_repaired`, `counterexample_lemma_variance_p3`), and `P_2` divergence for `∇ f x ≠ 0` together with critical-point variance bound (`estimatorVarianceENNReal_estimatorP2_eq_top_of_grad_ne_zero`, `counterexample_lemma_variance_p2`, `lemma_variance_p2_at_critical_point`).
- [Convergence.lean](Papers/arxiv_2510_19953/Convergence.lean) — stochastic expectation smoothness inheritance (`hasLipschitzGrad_expectation`), Khaled–Richtárik sample-gradient bound (`lemma_0_repaired`, `counterexample_lemma_0`), abstract BC and ABC descent guarantees (`lemma_1`, `lemma_1_abc`, `lemma_1_abc_exp`), stochastic `P_k`-estimators, repaired ABC expected smoothness (`lemma_2_repaired_p4_sharp`, `lemma_2_repaired_p4`, `lemma_2_repaired_p4_deterministic_bc`, `lemma_2_repaired_p3`), and counterexample (`counterexample_lemma_2`).
- [SGDConvergence.lean](Papers/arxiv_2510_19953/SGDConvergence.lean) — i.i.d. SGD iterate trajectories over `Measure.infinitePi` (`zooSGDPrefix`, `zooSGDIterate`), tower-property and moment bundles, general i.i.d. ABC SGD convergence, repaired convergence corollaries for `stochasticEstimatorP4` and `stochasticEstimatorP3` (`cor_sgd_convergence_repaired_p4_sharp`, `cor_sgd_convergence_repaired_p4`, `cor_sgd_convergence_repaired_p3`), and `O(d / ε^4)` sample complexity bounds (`cor_sgd_sample_complexity_p4`, `cor_sgd_sample_complexity_p3`).
- [Counterexamples.lean](Papers/arxiv_2510_19953/Counterexamples.lean) — genuine-carrier counterexample to the unguarded BC convergence corollary (`counterexample_cor_sgd_convergence`), intended-domain two-point stochastic quadratic witness (`exists_joint_stochastic_zoo_sgd_witness`), and unified statements `thm_unbiased` and `thm_variance_repaired`.

Shared mathematical prerequisites developed alongside this formalization:
- [PaperLib/Analysis/SpecificLimits/RiemannRearrangement.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecificLimits/RiemannRearrangement.lean) — ordered vs. absolute vs. conditional series convergence, rearrangement invariance for absolutely convergent series, and the Riemann series rearrangement theorem (with `1`-indexed `ℕ+` bridge and alternating harmonic witness).
- [PaperLib/Optimization/FirstOrder/ExpectedSmoothness.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/FirstOrder/ExpectedSmoothness.lean) — smoothness gradient-suboptimality inequality, sample-level expected smoothness, ABC expected smoothness (`Optimization.HasExpectedSmoothness`), and Khaled–Richtárik (2022) BC/ABC nonconvex SGD convergence theorems with sharpness witnesses.

## Source Mapping

| Source Reference (`arXiv:2510.19953v1`) | Lean Declarations (`namespace Papers.arxiv_2510_19953`) |
|:--- |:--- |
| Equations (2), (4), (5) | `telescoping_partialSum_eq`, `tendsto_telescoping_partialSum`, `expectation_telescopingTerm_of_absolutelyConvergent` |
| Appendix B.1 series defs & Theorem B.3 (Riemann theorem) | `IsPNatSeriesConvergent`, `IsPNatAbsolutelyConvergent`, `IsPNatConditionallyConvergent`, `riemann_series_theorem`, `hasSum_pmf_expectation_perm` |
| Proposition 2.1, Proposition B.4 & Examples B.5–B.6 (decay examples) | `prop_abs_conv`, `expectation_telescopingTerm_of_smooth`, `example_exponential_decay`, `example_polynomial_decay` |
| Definition 2.2, Theorem 2.3, Theorem B.7 | `InUnbiasedFamily`, `thm_unbiased_directional`, `thm_unbiased_gradient`, `thm_unbiased` |
| Equations (6)–(9) | `estimatorP4`, `estimatorP3`, `estimatorP2`, `estimatorP1`, `inUnbiasedFamily_estimatorP4`..`P1`; `counterexample_rawEstimatorP3_biased`..`P1` |
| Theorem 3.1, Theorem C.1, Lemmas C.2–C.5 | `thm_variance_repaired`, `thm_variance_p1`, `lemma_variance_p1_repaired`, `lemma_variance_p4_sharp`, `thm_variance_p4`, `lemma_variance_p3_repaired`, `thm_variance_p3_repaired`, `lemma_variance_p2_at_critical_point`, plus `counterexample_lemma_variance_p1`..`p3` |
| Appendix C.6 directional derivative variance | `directionalGradEstimator`, `variance_directionalGradEstimator` |
| Theorem 3.2, Theorem C.6 | `prop_lower_bound_varrho`, `prop_lower_bound_varphi`, `varrho_tailStepsize`, `summable_tailStepsize_iff` |
| Example 3.3, Example 3.4 & Appendix C (Zipf derivation) | `varrho_geometric`, `varphi_geometric`, `varrho_zipf`, `varphi_zipf_le_repaired`, `counterexample_example_zipf_varphi` |
| Lemma D.2, Lemma D.3, Lemma D.4 | `lemma_0_repaired`, `counterexample_lemma_0`, `lemma_1`, `lemma_1_abc`, `lemma_1_abc_exp`, `lemma_2_repaired_p4_sharp`, `lemma_2_repaired_p4`, `lemma_2_repaired_p3`, `counterexample_lemma_2` |
| Corollary 3.5, Corollary D.1 | `cor_sgd_convergence_repaired_p4_sharp`, `cor_sgd_convergence_repaired_p4`, `cor_sgd_convergence_repaired_p3`, `cor_sgd_sample_complexity_p4`, `cor_sgd_sample_complexity_p3`, `counterexample_cor_sgd_convergence`, `exists_joint_stochastic_zoo_sgd_witness` |
