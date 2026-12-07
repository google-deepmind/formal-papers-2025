# Why Does Stochastic Gradient Descent Slow Down in Low-Precision Training? (`arXiv:2508.07142v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the gradient-shrinkage convergence theory for low-precision stochastic gradient descent (SGD) from Vincent-Daniel Yun, *Why Does Stochastic Gradient Descent Slow Down in Low-Precision Training?* (`arXiv:2508.07142v4`).

## Source & Attribution

- **Title**: *Why Does Stochastic Gradient Descent Slow Down in Low-Precision Training?*
- **Author(s)**: Vincent-Daniel Yun
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2508.07142 (`arXiv:2508.07142v4`); arXiv cs.LG (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

All definitions, intermediate descent lemmas, main convergence theorems, asymptotic limits, schedule properties, full-precision comparison bounds, and intended-domain witnesses are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Gradient-Shrinkage Model & Moment Bounds (`Defs.lean`, `Assumptions.lean`)**:
   - Models low-precision stochastic gradients $\tilde{g}(w_k, \xi_k) = q_k g(w_k, \xi_k) + \varepsilon_k$ with multiplicative shrinkage factors $q_k \in [q_{\min}, q_{\max}] \subseteq (0, 1]$ and conditionally mean-zero, conditionally orthogonal quantization perturbations $\varepsilon_k$, inducing effective stepsize $\mu_k q_k$ and effective descent coefficient $\mu_q = q_{\min}\mu$.
   - Formalizes $L$-smoothness (`TauCeti.HasLipschitzGrad`, Assumption 1), conditional first- and second-moment limits with quantization (`HasQuantizedMomentBounds`, Assumption 2, including the derivation of Assumption 2 from the multiplicative-additive shrinkage decomposition and the second-moment bound $\tilde{M}_G = \tilde{M}_V + q_{\max}^2 \mu_G^2 \ge (q_{\min}\mu)^2 > 0$), and $c$-strong convexity (`StrongConvexOn`, Assumption 3, including the Polyak–Łojasiewicz inequality $2c(F(w) - F_*) \le \|\nabla F(w)\|^2$ and existence/uniqueness of the minimizer $w_* \in \mathbb{R}^d$).
2. **One-Step Descent Lemmas (`DescentLemmas.lean`)**:
   - Proves the pathwise smoothness descent step, conditional and total expectation bounds in **Lemma 1** (`lemma1_condExp`, `lemma1_integral`, and the unbiased specialization `lemma1_unbiased_condExp`), and the shrinkage-isolated one-step descent inequalities in **Lemma 2** (`lemma2_condExp_first`, `lemma2_condExp`, `lemma2_integral`).
3. **Fixed-Stepsize & Diminishing-Stepsize Convergence (`Convergence.lean`)**:
   - **Theorem 1** (`theorem1_fixed_stepsize`, `theorem1_fixed_stepsize_deterministic_init`): establishes the linear-plus-noise-floor bound
     $$\mathbb{E}[F(w_k) - F_*] \le \frac{\bar{\alpha} L \tilde{M}}{2 c \mu_q} + (1 - \bar{\alpha} c \mu_q)^{k-1}\!\left(\mathbb{E}[F(w_1) - F_*] - \frac{\bar{\alpha} L \tilde{M}}{2 c \mu_q}\right)$$
     for all $k \ge 1$ under $0 < \bar{\alpha} \le \mu_q / (L \tilde{M}_G)$, proves convergence to $\frac{\bar{\alpha} L \tilde{M}}{2 c \mu_q} = \frac{1}{q_{\min}}\frac{\bar{\alpha} L \tilde{M}}{2 c \mu}$ as $k \to \infty$ (`theorem1_tendsto`), quantifies the contraction slowdown and floor inflation when $q_{\min} < 1$ (`theorem1_shrinkage_slowdown`), and proves the dyadic stepsize-halving stage bound (`theorem1_stepsize_halving_stage`).
   - **Theorem 2 & Remark 1** (`theorem2_diminishing_stepsize`, `theorem2_diminishing_stepsize_deterministic_init`, `remark1_tendsto_zero`): verifies the Robbins–Monro divergence and square-summability conditions (`robbins_monro_not_summable`, `robbins_monro_sq_summable`), proves the $O(1/k)$ suboptimality bound $\mathbb{E}[F(w_k) - F_*] \le \nu_q / (\gamma + k)$ for $\alpha_k = \beta / (\gamma + k)$ with $\beta > 1/(c\mu_q)$, $\gamma > 0$, and $\alpha_1 \le \mu_q / (L \tilde{M}_G)$, and deduces $\lim_{k \to \infty} \mathbb{E}[F(w_k) - F_*] = 0$.
   - **Comparison with Full Precision** (`inflationFactor_identity`, `nu_le_nu_q_of_one_le_inflationFactor`, `diminishing_bound_weakened`): formalizes the inflation factor $\rho = (\tilde{M}/M) \cdot (\beta c \mu - 1)/(\beta c \mu_q - 1)$ and proves $\nu \le \nu_q$ whenever $\rho \ge 1$.
4. **Intended-Domain Joint Witness (`Witness.lean`)**:
   - Constructs a concrete stochastic optimization instance on `EuclideanSpace ℝ (Fin 2)` with $c = 1$, $L = 1$, $q_{\min} = 1/2$, $q_{\max} = 3/4$, and initial suboptimality $F(w_1) - F_* = 1/2 > 0$, verifying joint satisfiability of the hypotheses of Theorems 1 and 2.

*Indexing convention*: Following the source paper ($w_1$, $\alpha_1$, $(1 - \bar{\alpha} c \mu_q)^{k-1}$, $(\gamma + 1)(F(w_1) - F_*)$), iterate indices $k \in \mathbb{N}$ satisfy $1 \le k$.

## Module Map

| Source Section (`arXiv:2508.07142v4`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 3 (`contents/3-analysis.tex`), Section 4 | `Papers/arxiv_2508_07142/Defs.lean` | `isQuantizedSgdIterates`, `isShrinkageGradient`, `effectiveStepsize`, `effectiveStepCoeff`, `tildeM`, `tildeMV`, `tildeMG`, `HasQuantizedMomentBounds`, `fixedStepLimit`, `diminishingStep`, `diminishingRateConst`, `fullPrecisionRateConst`, `inflationFactor` |
| Section 4 & Appendix (`\label{assum1}`, `(1)`, `(10)`, `(15)`–`(16)`) | `Papers/arxiv_2508_07142/Assumptions.lean` | `smooth_quadratic_upper_bound`, `tildeMG_ge_effectiveStepCoeff_sq`, `condExp_norm_sq_le`, `hasQuantizedMomentBounds_of_shrinkage`, `strongly_convex_quadratic_lower_bound`, `polyak_lojasiewicz_of_strongly_convex`, `unique_minimizer_of_strongly_convex`, `existsUnique_minimizer_euclidean`, `strong_convex_le_smooth` |
| Section 4 & Appendix (`\label{Lemma1}`, `(2)`–`(5)`, `(11)`–`(14)`) | `Papers/arxiv_2508_07142/DescentLemmas.lean` | `pathwise_descent_step`, `lemma1_condExp`, `lemma1_integral`, `lemma1_unbiased_condExp`, `lemma2_condExp_first`, `lemma2_condExp`, `lemma2_integral` |
| Section 4 & Appendix (`\label{theory1}`, Remark 1, Full-precision comparison) | `Papers/arxiv_2508_07142/Convergence.lean` | `fixed_stepsize_contraction_bounds`, `theorem1_one_step`, `theorem1_fixed_stepsize`, `theorem1_fixed_stepsize_deterministic_init`, `theorem1_tendsto`, `theorem1_shrinkage_slowdown`, `theorem1_stepsize_halving_stage`, `robbins_monro_not_summable`, `robbins_monro_sq_summable`, `theorem2_one_step`, `theorem2_diminishing_stepsize`, `theorem2_diminishing_stepsize_deterministic_init`, `remark1_tendsto_zero`, `inflationFactor_identity`, `nu_le_nu_q_of_one_le_inflationFactor`, `diminishing_bound_weakened` |
| Intended-domain instantiation | `Papers/arxiv_2508_07142/Witness.lean` | `witnessObj`, `witnessGrad`, `witnessIterate`, `exists_nontrivial_quantized_sgd_witness` |
| Top-level barrel module | `Papers/arxiv_2508_07142.lean` | Re-exports all modules in `Papers.arxiv_2508_07142` |
