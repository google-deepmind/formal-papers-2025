# Non-Expansive Mappings in Two-Time-Scale Stochastic Approximation: Finite-Time Analysis

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2501.10806v4` inside `namespace Papers.arxiv_2501_10806`, exported via `Papers/arxiv_2501_10806.lean`.

## Formalization Notes

- **Paper**: Siddharth Chandak, *"Non-Expansive Mappings in Two-Time-Scale Stochastic Approximation: Finite-Time Analysis"*, `arXiv:2501.10806v4` (`article_arXiv.tex`), *SIAM Journal on Control and Optimization*, DOI: `10.1137/25m1725000`.
- **Counterexample module**: `Papers/arxiv_2501_10806/Errata.lean` (proved under standard Lean axioms).

Below we record four mathematical statement discrepancies in compiled `article_arXiv.tex` where the literal formula or hypothesis set admits a counterexample under all standing assumptions, together with the amended formulations verified in Lean.

---

### 1. Contraction Modulus `μ` vs. Damping Modulus `1 - μ` in Threshold `γ₂`

- **Source location**: `article_arXiv.tex`, Section 2, line 175 (definition of `γ₂` preceding Theorem 2.1, also used in Theorem 2.2 on line 237) and Appendix A.4, line 739 (proof of Lemma 3.4).
- **Source statement**: Defines $\gamma_2 \coloneqq \max\left\{(2\mathfrak{a}/(\mu\alpha))^{1/(1-\mathfrak{a})},\, (2\mathfrak{b}/\beta)^{1/(1-\mathfrak{b})}\right\}$ (written with exponent $1 - \mathfrak{a}$ on line 739) and claims in Appendix A.4 (lines 738–739) that for $\alpha_k = \alpha / (k + K_1)^{\mathfrak{a}}$ with $\mu' = 1 - \mu$ and $K_1 \ge \gamma_2$,
  $$\sum_{i=0}^{k-1} \alpha_i^2 \prod_{j=i+1}^{k-1} (1 - \mu' \alpha_j) \le \frac{2}{\mu'} \alpha_k.$$
- **Discrepancy and counterexample**: The contraction recurrence for $\|x_k - x^*(y_k)\|^2$ damps at rate $\mu' = 1 - \mu$, not $\mu$. When $\mu \in (0, 1)$ is close to $1$, $(2\mathfrak{a}/(\mu\alpha))^{1/(1-\mathfrak{a})}$ remains small while $\mu' = 1 - \mu$ is arbitrarily small. Specifically, for $\mathfrak{a} = 3/4$, $\alpha = 1/2$, $K_1 = 256$, and $\mu = 399/400$ (`Papers.arxiv_2501_10806.erratum_gamma2_sum_prod_bound_fails`), all standing step-size and contraction assumptions hold and $(2\mathfrak{a}/(\mu\alpha))^{1/(1-\mathfrak{a})} = (1200/399)^4 < 256 = K_1$, yet at $k = 100^4 - 256$ the claimed upper bound equals $\frac{2}{1-\mu}\alpha_k = \frac{1}{2500}$ whereas the left-hand sum exceeds $\frac{256}{125000} > \frac{1}{2500}$. Moreover, at $\mu = 0$ (e.g., constant $f = 0$, valid under Assumption 2.1), the denominator $\mu\alpha$ vanishes (`Papers.arxiv_2501_10806.erratum_gamma2_div_zero_at_mu_zero`).
- **Formalization**: Replace $\mu\alpha$ by $(1 - \mu)\alpha$ in $\gamma_2$, requiring $\max\left\{(2\mathfrak{a}/((1-\mu)\alpha))^{1/(1-\mathfrak{a})},\, (2\mathfrak{b}/\beta)^{1/(1-\mathfrak{b})}\right\} \le K_1$ (`contraction_rec_bound`, `sum_sq_mul_prod_one_sub_le`, `theorem_main`, `theorem_main_projected`).

---

### 2. Smoothness Constant `L_J` in the Non-Convex Gradient Analysis

- **Source location**: `article_arXiv.tex`, Appendix C, lines 1045–1049 and line 1112 (proof of Theorem 4.1).
- **Source statement**: Under Assumption 4.1 ($g(x^*(y), y) - y = -\nabla J(y)$) and Assumption 4.2 ($f(\cdot, y)$ is $\mu$-contractive and $(f, g)$ is jointly $L$-Lipschitz), Appendix C defines $G(x, y) = g(x, y) - y$ (line 978) and asserts on lines 1045–1049 that $\nabla J$ is $L_J$-Lipschitz with $L_J \coloneqq L(L_0 + 1)$ (where $L_0 = L / (1 - \mu)$), using this formula in the step-size bound $C_4$ on line 1112.
- **Discrepancy and counterexample**: Because Assumption 2.3 bounds the Lipschitz constant of $g$ (not $G(x, y) = g(x, y) - y$) by $L$, subtracting $y$ contributes an extra $+1$ to the $y$-Lipschitz constant of $\nabla J(y) = y - g(x^*(y), y)$. In `Papers.arxiv_2501_10806.erratum_gradient_LJ_formula_fails_pos`, with strictly positive parameters $\mu = 1/4$, $L = 1/2$, $f(x, y) = \frac{1}{4}x$, $g(x, y) = -\frac{1}{2}y$, and $J(y) = \frac{3}{4}y^2 \ge 0$, every standing Section 4 hypothesis holds ($x^*(y) = 0$, $L_0 = 2/3$), yet $\nabla J(y) = \frac{3}{2}y$ has Lipschitz constant $\frac{3}{2} > \frac{5}{6} = L(L_0 + 1)$ (see also `Papers.arxiv_2501_10806.erratum_gradient_LJ_formula_fails` for the $L = 0$ case where $L(L_0 + 1) = 0$).
- **Formalization**: Define `gradSmoothnessConst μ L = L * (L / (1 - μ) + 1) + 1` ($\ge 1$ for $\mu < 1, L \ge 0$) and prove `TauCeti.HasLipschitzGrad (gradSmoothnessConst μ L) J gradJ` in `hasLipschitzGrad_of_fixedPointMap`, yielding a strictly positive threshold `gradStepSizeThreshold μ L > 0` for `theorem_gradient`.

---

### 3. Saddle-Point Existence and Constrained Envelope `Φ_X` in Minimax TTSGDA

- **Source location**: `article_arXiv.tex`, Subsection 5.1 (Assumption 5.1, Corollary 5.1, lines 344–350) and Appendix D.1 (lines 1142–1158).
- **Source statement**: Assumption 5.1 assumes that $H(x, y)$ is $L$-smooth, $\rho$-strongly concave in $x$, and convex in $y$, with $\mathcal{X} \subset \mathbb{R}^{d_1}$ convex and bounded. Line 347 defines the unconstrained envelope $\Phi(y) = \max_{x \in \mathbb{R}^{d_1}} H(x, y)$, and Corollary 5.1 concludes that projected TTSGDA (5.1) converges almost surely to the set of saddle points of $H$ and satisfies $\mathbb{E}[\|\nabla\Phi(y_k)\|^2] \le \mathcal{O}(1/k^{1/4-\epsilon})$ by appealing in Appendix D.1 to unprojected Theorem 2.1 via $x^*(y)$.
- **Discrepancy and counterexamples**:
  1. *Non-emptiness of the saddle-point set*: Because $y$ ranges over the unbounded space $\mathbb{R}^{d_2}$, convexity in $y$ does not guarantee existence of a saddle point (the minimax analogue of $\mathcal{Y}^* \neq \emptyset$ in Assumptions 2.2 and 2.6). For $H(x, y) = -\frac{1}{2}x^2 + y$ on $\mathcal{X} = [-1, 1]$ (`Papers.arxiv_2501_10806.erratum_minimax_no_saddle_point`), $H$ is $1$-smooth, $1$-strongly concave in $x$, and convex in $y$ on bounded convex $\mathcal{X}$, yet $H$ has no saddle point on $[-1, 1] \times \mathbb{R}$ and $\Phi'(y) = 1$ everywhere.
  2. *Constrained vs. unconstrained envelope*: Because the projected TTSGDA iteration (5.1) projects $x_{k+1}$ onto $\mathcal{X}$, the fast iterate tracks the constrained maximizer $\hat{x}(y) = \arg\max_{x \in \mathcal{X}} H(x, y)$ rather than the unconstrained maximizer $x^*(y) = \arg\max_{x \in \mathbb{R}^{d_1}} H(x, y)$, and the slow step descends the constrained Danskin envelope $\Phi_{\mathcal{X}}(y) = \sup_{x \in \mathcal{X}} H(x, y)$ via Theorem 2.2. For $H(x, y) = -\frac{1}{2}(x - 2)^2 + (x - 1)y$ on $\mathcal{X} = [-1, 1]$ (`Papers.arxiv_2501_10806.erratum_minimax_constrained_vs_unconstrained_envelope`), $(1, 0)$ is the unique constrained saddle point on $[-1, 1] \times \mathbb{R}$ with $\Phi_{\mathcal{X}}'(0) = 0$, whereas the unconstrained envelope $\Phi_{\mathbb{R}}(y) = \frac{1}{2}y^2 + y$ has derivative $\Phi_{\mathbb{R}}'(0) = 1 \neq 0$.
- **Formalization**: Assume existence of a constrained saddle point (`hsaddle : ∃ xStar yStar, IsMinimaxSaddlePoint X H xStar yStar`) and formulate `minimaxEnvelope X H` as $\Phi_{\mathcal{X}}(y) = \sup_{x \in \mathcal{X}} H(x, y)$ with $\hat{x}(y) = \text{minimaxMaximizer}(y) \in \mathcal{X}$, reducing (5.1) to projected `theorem_main_projected` (`minimax_ttsgda_convergence`, `corollary_minimax`).

---

### 4. Matrix Symmetry for Cocoercivity in Linear Stochastic Approximation

- **Source location**: `article_arXiv.tex`, Subsection 5.2 (Assumption 5.2(a), line 370; Corollary 5.2, lines 376–379) and Appendix D.2 (lines 1161–1163).
- **Source statement**: Assumption 5.2(a) states that $-A_{11}$ is negative definite and $-\Delta$ ($\Delta = A_{22} - A_{21} A_{11}^{-1} A_{12}$) is non-zero negative semidefinite without explicitly requiring symmetry, and Appendix D.2 deduces that $\Delta$ is $(1/\lambda_{\Delta,\max})$-cocoercive so that $y \mapsto y - (2/\lambda_{\Delta,\max})(\Delta y + \dots)$ is non-expansive.
- **Discrepancy and counterexample**: Over $\mathbb{R}^d$, quadratic-form positive semidefiniteness $\langle \Delta y, y \rangle \ge 0$ without symmetry does not imply cocoercivity or non-expansiveness of $I - \gamma \Delta$. For the non-zero $2 \times 2$ skew-symmetric matrix $\Delta = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ (`Papers.arxiv_2501_10806.skewMatrix2`), `Papers.arxiv_2501_10806.erratum_linear_nonsymmetric_psd_not_cocoercive` proves that $\Delta \neq 0$ and $\langle \Delta y, y \rangle = 0 \ge 0$ for all $y \in \mathbb{R}^2$, yet $\Delta$ is not $c$-cocoercive for any $c > 0$, and $\|(I - \gamma \Delta) e_0\| = \sqrt{1 + \gamma^2} > \|e_0\|$ for every $\gamma > 0$.
- **Formalization**: Require Mathlib's `A₁₁.PosDef` and `(schurComplement A₁₁ A₁₂ A₂₁ A₂₂).PosSemidef` (which include symmetry `IsHermitian`), under which spectral coercivity and $(1/\lambda_{\Delta,\max})$-cocoercivity hold (`exists_spectral_bounds_of_posDef`, `exists_cocoercive_add_const_of_posSemidef`, `linearSA_convergence`, `corollary_linear`).

## Source & Attribution

- **Title**: *Non-Expansive Mappings in Two-Time-Scale Stochastic Approximation: Finite-Time Analysis*
- **Author(s)**: Siddharth Chandak
- **Copyright**: Copyright © 2025 Siddharth Chandak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.10806v4 (`arXiv:2501.10806v4`); DOI: https://doi.org/10.1137/25m1725000; *SIAM Journal on Control and Optimization*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every definition, intermediate lemma, main theorem, corollary, non-vacuity witness, and counterexample in `Papers.arxiv_2501_10806` is proved solely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproved conjecture hypotheses.
- **Mathematical coverage**: Covers Sections 2–5 and Appendices A–E of `arXiv:2501.10806v4` (`article_arXiv.tex`). Section 6 (*Numerical Experiments*, Figures 1–3) consists solely of empirical simulation plots over randomly generated problem instances and contains no mathematical statements or proofs.
- **Hilbert-space generality & Robbins–Siegmund proof of almost-sure convergence**:
  - Whereas the preprint states its results on finite-dimensional Euclidean spaces $\mathbb{R}^{d_1} \times \mathbb{R}^{d_2}$, the core two-time-scale theorems (`theorem_main`, `theorem_main_projected`, `theorem_gradient`, `minimax_ttsgda_convergence`, `corollary_minimax`) are proved on general real Hilbert spaces `E₁, E₂` (assuming `[ProperSpace E₂]` for almost-sure convergence of slow iterates to the fixed-point set, and `[FiniteDimensional ℝ E₂]` for Slater dual multiplier attainment in `lagrangian_convergence` / `corollary_lagrangian`, while `linearSA_convergence` / `corollary_linear` act on `EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂` for arbitrary finite index types `ι₁, ι₂`).
  - Rather than appealing to external ODE-limit theorems for stochastic approximation (Borkar 2022; Nagurney & Zhang 2012), almost-sure convergence of both the fast tracking error $\|x_k - \hat{x}(y_k)\| \to 0$ and the slow iterates $y_k \to y^* \in \mathcal{Y}^*$ is proved directly under standard Lean axioms in `AlmostSure.lean` via the Robbins–Siegmund almost-supermartingale convergence theorem (`PaperLib.Probability.StochasticApproximation.RobbinsSiegmund`).
- **Statement discrepancies & formalization notes**: Four statement discrepancies in compiled `article_arXiv.tex` (the $\gamma_2$ damping factor $1 - \mu$ vs. $\mu$, the smoothness constant $L_J = L(L_0 + 1) + 1$, saddle-point existence and the constrained Danskin envelope $\Phi_{\mathcal{X}}$ in minimax TTSGDA, and symmetry of $A_{11}$ and the Schur complement $\Delta$ in linear SA) are documented with machine-checked counterexamples in `Errata.lean` and `## Formalization Notes`. In addition, division-prone step-size conditions such as $\beta / \alpha \le (1 - \mu)/(2L^2)$ and dual rescaling $2\rho / \|A\|^2$ are stated in division-free / positive-denominator form (`2 * L ^ 2 * β ≤ (1 - μ) * α` and `2 * ρ / (‖A‖ ^ 2 + 1)`) so the theorems remain valid at $L = 0$ and $A = 0$, and standing step-size positivity conventions ($\alpha, \beta > 0, K_1 \ge 1$) are recorded explicitly in `IsMainStepSize` and `IsGradStepSize`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2501_10806/StepSizes.lean` | Polynomial step-size predicates `IsMainStepSize` (Assumption 2.5) and `IsGradStepSize` (Assumption 4.2(d)), exponent separation $3\mathfrak{a} \le 2\mathfrak{b}$, ratio decay, and optimal-rate families. |
| `Papers/arxiv_2501_10806/Recurrences.lean` | Discrete Gronwall bounds, polynomial contraction recurrences, double-series tail bounds, harmonic-logarithm bounds, and antitone summation by parts. |
| `Papers/arxiv_2501_10806/Operators.lean` | Parametric Banach fixed-point map `fixedPointMap`, $(L/(1-\mu))$-Lipschitz stability (Lemma 3.1), monotone/cocoercive/contractive/non-expansive equivalences (Lemmas E.1–E.2), and one-step inexact Krasnoselskii–Mann residual inequality. |
| `Papers/arxiv_2501_10806/CoreAdapted.lean` | Strong adaptedness, $L^2$ integrability propagation, and technical conditional-drift bounds (Lemma A.1). |
| `Papers/arxiv_2501_10806/CoreInter.lean` | Conditional and unconditional intermediate coupled recursive bounds (Lemma 3.2). |
| `Papers/arxiv_2501_10806/CoreLyapunov.lean` | Uniform $L^2$ Lyapunov boundedness (Lemma 3.3), fast-scale $\mathcal{O}(\alpha_k)$ rate, weighted slow residual sum bound, and one-step index shifting. |
| `Papers/arxiv_2501_10806/AlmostSure.lean` | Almost-sure convergence of fast tracking error and slow iterates to fixed points (Lemma 3.4(a)) via Robbins–Siegmund. |
| `Papers/arxiv_2501_10806/MainIter.lean` | Averaged noise sequence `averagedNoiseSeq`, backward KM residual bounds (Lemma 3.5), `lemma_wp1_and_bound`, `theorem_main` (Theorem 2.1), optimal rates `theorem_main_optimal` / `theorem_main_optimal_66`, and non-vacuity witness. |
| `Papers/arxiv_2501_10806/Projected.lean` | Projected fast fixed-point map `projFixedPointMap` and main projected convergence theorem `theorem_main_projected` (Theorem 2.2) from arbitrary $L^2$ initializations, optimal rates, and constrained witness. |
| `Papers/arxiv_2501_10806/GradientBounds.lean` | Smoothness constant `gradSmoothnessConst`, step-size threshold `gradStepSizeThreshold`, $L_J$-smoothness of $J$, and one-step tracking bound for Section 4. |
| `Papers/arxiv_2501_10806/GradientDescent.lean` | Smooth objective descent, coupled Lyapunov telescoping, `theorem_gradient` (Theorem 4.1) achieving $\min_{0 \le i \le k} \mathbb{E}[\|\nabla J(y_i)\|^2] \le \mathcal{O}((1 + \log(k+1))/(k+1)^{1-\mathfrak{b}})$, and Rademacher witness at $\mathfrak{a} = 2/5, \mathfrak{b} = 3/5$. |
| `Papers/arxiv_2501_10806/MinimaxEnvelope.lean` | Constrained maximizer `minimaxMaximizer`, Danskin Fréchet derivative of `minimaxEnvelope`, and Baillon–Haddad cocoercivity. |
| `Papers/arxiv_2501_10806/Minimax.lean` | Convex gradient-descent case (Section 4), envelope gradient norm identity `norm_fderiv_minimaxEnvelope`, projected minimax TTSGDA convergence (`minimax_ttsgda_convergence`, `corollary_minimax`, Corollary 5.1), and witness. |
| `Papers/arxiv_2501_10806/MatrixBounds.lean` | Spectral coercivity, operator-norm Lipschitzness, invertibility, and cocoercivity for real symmetric `PosDef` and `PosSemidef` matrices. |
| `Papers/arxiv_2501_10806/LinearSA.lean` | Schur complement `schurComplement`, solution equivalence, multiplicative/additive martingale-difference noise propagation (`IsLinearSANoise`), `linearSA_convergence`, `corollary_linear` (Corollary 5.2), and rank-deficient PSD witness. |
| `Papers/arxiv_2501_10806/LagrangianDuality.lean` | Unconstrained strong monotonicity under surjective $A$, constrained cocoercivity, and Slater dual multiplier existence. |
| `Papers/arxiv_2501_10806/Lagrangian.lean` | Primal maximizers, `lemma_lagrangian` (Lemma 5.3), projected Lagrangian SA convergence (`lagrangian_convergence`, `corollary_lagrangian`, Corollary 5.4), and constrained Rademacher witness. |
| `Papers/arxiv_2501_10806/Errata.lean` | Compiling counterexamples for the four statement discrepancies in `## Formalization Notes` plus sharpness witnesses. |

## Paper-to-Lean Theorem Correspondence

| Paper Item | Lean Declaration(s) (`Papers.arxiv_2501_10806`) |
|:--- |:--- |
| Theorem 2.1 & optimal rate | `theorem_main`, `theorem_main_optimal`, `theorem_main_optimal_66` |
| Theorem 2.2 & optimal rate | `theorem_main_projected`, `theorem_main_projected_optimal`, `theorem_main_projected_optimal_66` |
| Lemma 3.1 | `norm_fixedPointMap_sub_le`, `norm_projFixedPointMap_sub_le`, `norm_xHat_sub_le_and_mem` |
| Lemma 3.2 | `condExp_twoTimeScale_inter_bounds`, `integral_twoTimeScale_inter_bounds` |
| Lemma 3.3 | `integral_twoTimeScale_lyapunov_le` |
| Lemma 3.4 | `lemma_wp1_and_bound`, `twoTimeScale_ae_tendsto`, `integral_twoTimeScale_fast_and_weighted_sum_le` |
| Lemma 3.5 | `lemma_h_results`, `averagedNoiseSeq_eq_weightedNoiseSum` |
| Section 4 (convex $J$ case) | `isCocoercive_grad_of_convexOn`, `convex_gradient_convergence`, `exists_stepSize_convex_gradient_optimal` |
| Theorem 4.1 | `theorem_gradient`, `theorem_gradient_threshold`, `theorem_gradient_exists_index` |
| Corollary 5.1 | `minimax_ttsgda_convergence`, `corollary_minimax_optimal_66`, `corollary_minimax`, `norm_fderiv_minimaxEnvelope` |
| Corollary 5.2 | `linearSA_convergence`, `corollary_linear`, `isLinearSASolution_iff_schurComplement` |
| Lemma 5.3 | `lemma_lagrangian`, `isStronglyMonotoneOperator_neg_comp_unconstrained_of_rightInverse`, `isCocoercive_neg_comp_constrained` |
| Corollary 5.4 | `lagrangian_convergence`, `corollary_lagrangian_optimal_66`, `corollary_lagrangian` |
| Lemma A.1 | `condExp_norm_fixedPoint_succ_sub_sq_le`, `one_add_norm_sq_add_norm_sq_le` |
| Lemmas E.1–E.2 | `contraction_of_isStronglyMonotoneOperator_of_lipschitz`, `contraction_of_isStronglyMonotoneOperator_of_lipschitz_nontrivial`, `nonexpansive_of_isCocoercive`, `isCocoercive_sub_iff_nonexpansive` |
