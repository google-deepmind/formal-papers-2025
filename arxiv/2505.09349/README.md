# Formalization of *Safe Primal-Dual Optimization with a Single Smooth Constraint* (`arXiv:2505.09349v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of every formalizable
mathematical definition, assumption, algorithm, lemma, theorem, and corollary in Ilnura Usmanova
and Kfir Yehuda Levy, *Safe Primal-Dual Optimization with a Single Smooth Constraint*
(`arXiv:2505.09349v1`), isolated inside `namespace Papers.arxiv_2505_09349` and verified strictly
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or
open-conjecture assumptions.

## Source & Attribution

- **Title**: *Safe Primal-Dual Optimization with a Single Smooth Constraint*
- **Author(s)**: Ilnura Usmanova, Kfir Yehuda Levy
- **Copyright**: Copyright © 2025 Ilnura Usmanova, Kfir Yehuda Levy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.09349 (`arXiv:2505.09349v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Generality**: Core optimization, duality, safety-ball, convergence, projected-SGD, and
  non-convex SafePD results are stated on arbitrary complete real inner product spaces `E` (without
  unnecessary finite-dimensionality restrictions), using finite-dimensional `EuclideanSpace ℝ (Fin d)`
  only where dimension enters explicitly (coordinatewise minibatch SGD concentration and randomized
  ball smoothing).
- **Canonical carriers**: Built directly on `TauCeti.HasLipschitzGrad`, `TauCeti.projClosedBall`,
  `TauCeti.ineqFeasibleSet`, `TauCeti.ineqLagrangian`, `TauCeti.HasSlaterCondition`,
  `TauCeti.strongConvexOn_half_mul_norm_sq`, `ProbabilityTheory.HasSubgaussianMGF`,
  `ProbabilityTheory.iIndepFun`, and `NonsmoothOptimization.ballSmoothedFun`.
- **Source discrepancies**: Eight technical constant/scaling discrepancies in the compiled preprint
  `main.tex` are documented with verified counterexamples in
  [Formalization Notes](#formalization-notes) and [`Errata.lean`](Papers/arxiv_2505_09349/Errata.lean); all main theorems are proved with the
  repaired constants and scaling.

## Module Map & Source Correspondence

| Module | Paper sections / results | Main declarations |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2505_09349/Defs.lean) | Problem formulation (Problem ($\mathcal{P}$), Assumptions 1–3, Assumption 8, Assumption 16, KKT.1–KKT.3) | `feasibleSet`, `lagrangian`, `dualFun`, `primalOpt`, `HasLipschitzOn`, `HasSlaterPoint`, `HasExtendedMFCQ`, `IsApproxFeasibleSol`, `IsApproxKKT`, `existsUnique_isMinOn_univ_of_strongConvexOn` |
| [`DualProperties.lean`](Papers/arxiv_2505_09349/DualProperties.lean) | Preliminaries (Lemmas 4–6, Lemma 23) | `exists_saddle_of_hasSlaterPoint`, `lamStar_le_div`, `lamStar_le_sub_div_neg`, `norm_primalOpt_sub_le`, `hasDerivWithinAt_dualFun`, `dualFun_smooth_lower`, `strongConvexOn_neg_dualFun_Icc_of_slater`, `neg_g_primalOpt_ge_slater` |
| [`SafetySet.lean`](Papers/arxiv_2505_09349/SafetySet.lean) | Feedback & Safety set (Lemma 7, Algorithm 1 Step 1 UCB) | `safetySet`, `approxSafetySet`, `approxSafetySetHalf`, `mem_feasibleSet_of_mem_closedBall_hasLipschitzOn`, `g_le_half_of_mem_safetySet`, `integral_sq_le_of_hasSubgaussianMGF`, `ucbMean`, `ucbEstimate`, `measureReal_exists_ucbEstimate_not_sandwich_le` |
| [`SafeInit.lean`](Papers/arxiv_2505_09349/SafeInit.lean) | Strongly-convex safety initialization (Lemma 9, Lemma 29 (disturbed-gradient contraction), Lemma 10) | `mem_feasibleSet_of_lagrangian_le_init`, `mem_feasibleSet_of_lagrangian_le_div_alpha`, `lagrangian_step_contract_of_disturb`, `gradMinibatch`, `init_gd_safe_and_linear_conv`, `init_sgd_high_prob_safe_and_conv`, `exists_init_sgd_params` |
| [`SCSASafety.lean`](Papers/arxiv_2505_09349/SCSASafety.lean) | Algorithm 1 (SCSA), Lemma 11, Lemma 22 (sandwich lemma), Theorem 12 (SCSA Safety) | `scsaDualStep`, `lamStar_le_scsaDualStep`, `norm_primalOpt_scsaDualStep_sub_le_of_eta_curr`, `neg_gHat_sandwich_of_prev`, `scsa_inductive_safety_step`, `scsa_deterministic_safety`, `scsa_prob_safety` |
| [`SCSAConvergence.lean`](Papers/arxiv_2505_09349/SCSAConvergence.lean) | Lemma 21, Theorem 13 (and its proof) | `primal_subopt_le_of_lagrangian_and_compl`, `isApproxKKT_of_final_step`, `scsa_phase1_iter_bound`, `scsa_phase2_iter_bound_slater`, `scsa_deterministic_convergence`, `scsa_prob_convergence`, `scsa_prob_convergence_noisy_witness` |
| [`SampleComplexity.lean`](Papers/arxiv_2505_09349/SampleComplexity.lean) | Corollary 14, Algorithm 2, Theorem 15 | `projSGDStep`, `projSGDAvg`, `projSGD_expected_subopt_le`, `projSGD_high_prob_subopt_le`, `scsa_ucb_accuracy_lower_bound`, `scsa_projSGD_per_round_calls_le`, `scsa_projSGD_round_guarantee`, `scsa_total_oracle_calls_le`, `scsa_sgd_sample_complexity_le`, `strongConvexOn_regFun_of_convexOn`, `convex_reg_subopt_transfer`, `convex_scsa_prob_safety_and_convergence`, `convex_scsa_sample_complexity_O_eps_pow_five`, `convex_scsa_prob_safety_and_convergence_noisy_witness` |
| [`NonConvexRegularized.lean`](Papers/arxiv_2505_09349/NonConvexRegularized.lean) | Non-convex subproblems (SafePD algorithm, Lemma 25, Lemma 27, Lemma 28, warm-start safety lemmas) | `regFun`, `regGrad`, `regLagrangian`, `strongConvexOn_regFun`, `isApproxKKT_of_reg_isApproxKKT`, `regSlaterMargin_ge_of_hasExtendedMFCQ`, `strongConvexOn_neg_dualFun_reg_Icc`, `mem_feasibleSet_of_regLagrangian_descent`, `regFun_neg_of_approx_min` |
| [`NonConvexConvergence.lean`](Papers/arxiv_2505_09349/NonConvexConvergence.lean) | Non-convex SafePD convergence (Theorem 17, Theorem 26) | `safePDPotential`, `safePDPotential_step_progress_ge`, `safepd_outer_iter_bound_eps`, `safepd_termination_isApproxKKT`, `safepd_inv_beta_le`, `safepd_inv_mud_le`, `safepd_total_sample_complexity_theta`, `safepd_prob_safety_and_kkt` |
| [`MultipleConstraints.lean`](Papers/arxiv_2505_09349/MultipleConstraints.lean) | Section 6: multiple constraints via randomized smoothing | `maxConstraint`, `smoothedMaxConstraint`, `conservativeSmoothedConstraint`, `hasLipschitzGrad_conservativeSmoothedConstraint`, `forall_le_zero_of_conservativeSmoothedConstraint_nonpos`, `hasSlaterPoint_conservativeSmoothedConstraint`, `strongConvexOn_neg_dualFun_conservativeSmoothedConstraint_Icc` |
| [`Errata.lean`](Papers/arxiv_2505_09349/Errata.lean) | Verified counterexamples for compiled source discrepancies | `erratum_ucb_concentration_factor`, `erratum_dual_upd_prev_eta_32`, `erratum_final_eta_missing_half`, `erratum_stopping_compl_ucb_gap`, `erratum_nonconvex_mud_unregularized_smoothness`, `erratum_nonconvex_safety_first_lemma`, `erratum_nonconvex_safety_second_lemma`, `erratum_sgd_sample_complexity_mu_sq_and_convex_eps_five` |

## Formalization Notes

### Source Notes and Verified Discrepancies (`arXiv:2505.09349v1`)

This document records eight technical discrepancies observed while formalizing the compiled LaTeX
source `main.tex` of Ilnura Usmanova and Kfir Yehuda Levy,
*Safe Primal-Dual Optimization with a Single Smooth Constraint* (`arXiv:2505.09349v1`). Each item is
paired with a machine-checked counterexample in [`Errata.lean`](Papers/arxiv_2505_09349/Errata.lean) on canonical carriers
(`Bool` with uniform Bernoulli measure, its finite product `Measure.pi`, or
`EuclideanSpace ℝ (Fin 2)`) satisfying all standing assumptions of the paper, together with the
repaired statement proved in the corresponding module.

### 1. Sub-Gaussian UCB Concentration Factor (`main.tex:893-895, 949-958`)

- **Source statement**: Algorithm 1 Step 1 (`main.tex:893-895`) and the surrounding discussion
  (`main.tex:949-958`) write the confidence radius as
  $\sqrt{\frac{\sigma^2}{n_t} \log\frac{T}{\delta}}$ (omitting the factor $2$ in the Hoeffding
  exponent and the two-sided union factor $2 T / \delta$).
- **Counterexample**: [`erratum_ucb_concentration_factor`](Papers/arxiv_2505_09349/Errata.lean) constructs a symmetric
  Rademacher variable $X$ on `Bool` with uniform probability measure ($\mathbb{E}[X] = 0$,
  sub-Gaussian variance proxy $\sigma^2 = 1$), $n = 1$, $T = 1$, and $\delta = 2/5$. Because
  $\log(1/\delta) < 1$, the two-sided event $|X| \le \sqrt{\log(1/\delta)}$ has probability
  $0 < 1 - \delta$ and the one-sided UCB event $0 \le X + \sqrt{\log(1/\delta)}$ has probability
  $1/2 < 1 - \delta$.
- **Repair**: Using the standard sub-Gaussian Hoeffding radius
  $\sqrt{\frac{2 \sigma^2}{n_t} \log\frac{2 T}{\delta}}$ and minibatch threshold
  $n_t \ge \frac{8 \sigma^2}{\epsilon_t^2} \log\frac{2 T}{\delta}$ restores both the one-sided and
  two-sided simultaneous confidence bounds over $t \in \{1, \ldots, T\}$
  (`measureReal_ucbEstimate_not_sandwich_le`, `measureReal_exists_ucbEstimate_not_sandwich_le` in
  [`SafetySet.lean`](Papers/arxiv_2505_09349/SafetySet.lean)).

### 2. Previous-Iterate Accuracy Factor `1 / 32` in Lemma 11 (`main.tex:1093`)

- **Source statement**: Lemma 11 (`main.tex:1089-1098`) assumes the primal
  subproblem accuracy $\eta_t \le \frac{\mu_f (-\hat g(x_{t-1}))^2}{32 L_g^2}$ (using the
  previous-iterate estimate $\hat g(x_{t-1})$ with denominator $32$) and concludes
  $\|x_{\lambda_{t+1}} - x_t\| \le \frac{-\hat g(x_t)}{2 L_g}$.
- **Counterexample**: [`erratum_dual_upd_prev_eta_32`](Papers/arxiv_2505_09349/Errata.lean) sets
  $f(x) = \frac{1}{2}\|x - (2, 0)\|^2$ ($\mu_f = M_f = 1$), $g(x) = x_0 - 4$ ($M_g = 0$, $L_g = 1$),
  $x_{t-1} = (0, 0)$ with $\hat g(x_{t-1}) = -4$, $\lambda_t = 0$, and $x_t = (3, 0)$ with exact
  measurement $\hat g(x_t) = -1$. Every hypothesis of Lemma 11 holds
  (including $\mathcal L(x_t, 0) - \mathcal L(x_0, 0) = \frac{1}{2} = \frac{1 \cdot 4^2}{32}$),
  yet $\lambda_{t+1} = 0$ and $\|x_{\lambda_{t+1}} - x_t\| = 1 > \frac{1}{2} = \frac{-\hat g(x_t)}{2 L_g}$.
- **Repair**: Using the current-iterate estimate $\eta_t \le \frac{\mu_f (-\hat g(x_t))^2}{32 L_g^2}$
  yields the exact one-step bound (`norm_primalOpt_scsaDualStep_sub_le_of_eta_curr`), and closing
  the induction in terms of the previous-iterate estimate holds with Algorithm 1 and Theorem 13's
  exact factor $1/128$, $\eta_{t+1} \le \frac{\mu_f (-\hat g(x_t))^2}{128 L_g^2}$
  (`scsa_inductive_safety_step` in [`SCSASafety.lean`](Papers/arxiv_2505_09349/SCSASafety.lean)).

### 3. Missing Factor `1 / 2` in Final-Step Accuracy (`main.tex:1143, 2180-2182`)

- **Source statement**: Theorem 13 (`main.tex:1143`) and its proof
  (`main.tex:2180-2182`) specify final primal accuracy $\eta_T = \frac{\mu_f}{M_L^2} \varepsilon_p^2$
  to conclude $\|\nabla \mathcal L(x_T, \lambda_T)\| \le \varepsilon_p$.
- **Counterexample**: [`erratum_final_eta_missing_half`](Papers/arxiv_2505_09349/Errata.lean) takes
  $f(x) = \frac{1}{2}\|x\|^2$ ($\mu_f = M_f = 1$), $g(x) = x_0 - 2$ ($M_g = 0$, $L_g = 1$),
  $\lambda_T = 0$, $\varepsilon_p = 1$, $\eta_T = 1$, and $x_T = (\sqrt{2}, 0) \in \mathcal X$.
  Then $\mathcal L(x_T, 0) - \mathcal L(x_0, 0) = 1 \le \eta_T$, whereas
  $\|\nabla \mathcal L(x_T, 0)\| = \sqrt{2} > 1 = \varepsilon_p$.
- **Repair**: Including the factor $1/2$ from the smoothness descent inequality
  ($\frac{1}{2 M_L} \|\nabla \mathcal L(x_T, \lambda_T)\|^2 \le \eta_T$) gives
  $\eta_T \le \frac{\varepsilon_p^2}{2 M_L}$ — and in particular
  $\eta_T \le \frac{\mu_f \varepsilon_p^2}{2 M_L^2}$ since $\mu_f \le M_L$
  (`norm_grad_lagrangian_le_of_eta_smooth` and `norm_grad_lagrangian_le_of_eta_strong_smooth` in
  [`SCSAConvergence.lean`](Papers/arxiv_2505_09349/SCSAConvergence.lean)).

### 4. Complementarity Stopping-Criterion UCB Gap (`main.tex:908, 1168, 2128`)

- **Source statement**: Algorithm 1 Step 5 (`main.tex:908`) stops once
  $(-\hat g(x_{T-1})) \lambda_T \le \varepsilon_c$ and Theorem 13
  (`main.tex:1168`) concludes $\lambda_T (-g(x_T)) \le \varepsilon_c$.
- **Counterexample**: [`erratum_stopping_compl_ucb_gap`](Papers/arxiv_2505_09349/Errata.lean) takes
  $f(x) = \frac{1}{2}\|x - (3, 0)\|^2$, $g(x) = x_0 - 2$, $\lambda_{T-1} = 2$, exact minimizer
  $x_{T-1} = (1, 0)$ ($\eta = 0$, $g(x_{T-1}) = -1$), valid UCB estimate $\hat g(x_{T-1}) = -7/8$,
  SCSA dual step $\lambda_T = 121/64$, exact minimizer $x_T = (71/64, 0)$ ($\eta_T = 0$), and
  $\varepsilon_c = (-\hat g(x_{T-1})) \lambda_T = 847/512$. The stopping test holds with equality,
  yet $\lambda_T (-g(x_T)) = 6897/4096 > 847/512 = \varepsilon_c$.
- **Repair**: Rescaling the stopping threshold to $(-\hat g(x_{T-1})) \lambda_T \le \varepsilon_c / 3$
  together with $\eta_T \le \frac{\mu_f \varepsilon_c^2}{18 L_g^2 \lambda_T^2}$ (when $\lambda_T > 0$)
  guarantees $\lambda_T (-g(x_T)) \le \varepsilon_c$ (`compl_le_of_stopping_and_eta` and
  `isApproxKKT_of_final_step` in [`SCSAConvergence.lean`](Papers/arxiv_2505_09349/SCSAConvergence.lean)).

### 5. Unregularized Smoothness Constants in Lemma 27 (`main.tex:2430-2439`)

- **Source statement**: Lemma 27 (`main.tex:2430-2439`) bounds the local dual
  strong-concavity constant of the regularized subproblem $\mathcal P_{x_{k-1}}$ by
  $\frac{\beta_k (\rho_g - M_g)}{32 (M_f + \lambda M_g)}$, using the unregularized smoothness
  constants $M_f, M_g$ instead of the regularized smoothness constants $M_f + \rho_f, M_g + \rho_g$.
- **Counterexample**: [`erratum_nonconvex_mud_unregularized_smoothness`](Papers/arxiv_2505_09349/Errata.lean) takes
  $f(x) = \frac{1}{200}\|x\|^2$ ($M_f = 1/100$), $g(x) = x_0 - 1/4$ ($M_g = 0$, $L_g = 1$),
  $\rho_f = \rho_g = 1$, and anchor $z = 0$. On $\lambda \in [0, 1/10]$, every $x_\lambda$ lies
  inside the feasibility and strong-concavity band, the repaired regularized modulus
  $\frac{\beta_k (\rho_g - M_g)}{32 ((M_f + \rho_f) + \Lambda (M_g + \rho_g))}$ holds, whereas the
  unregularized formula fails at the midpoint $\lambda = 1/20$.
- **Repair**: Replacing $M_f + \lambda M_g$ with $(M_f + \rho_f) + \Lambda (M_g + \rho_g)$ restores
  the local dual strong concavity bound (`strongConvexOn_neg_dualFun_reg_Icc` in
  [`NonConvexRegularized.lean`](Papers/arxiv_2505_09349/NonConvexRegularized.lean)).

### 6. First Non-Convex Warm-Start Safety Lemma (`main.tex:2525-2528, 2635`)

- **Source statement**: The first warm-start safety lemma (`main.tex:2525-2528`, proof line `2635`)
  sets $\check\lambda_k \ge \frac{2 \eta_{k-1}}{\rho_g \|x_{k-1} - x_{k-2}\|^2} + \frac{\rho_f}{\rho_g} + (2 - \frac{\mu_g}{\rho_g}) \lambda_{k-1}$
  and asserts that any descent iterate of the next regularized Lagrangian remains feasible for $g$.
- **Counterexample**: [`erratum_nonconvex_safety_first_lemma`](Papers/arxiv_2505_09349/Errata.lean) takes
  $f(x) = \frac{1}{20}\|x\|^2 - \frac{51}{10} x_0$ ($M_f = 1/10$), $g(x) = x_0 - 3/2$
  ($M_g = 0$, $L_g = 1$), $\rho_f = \rho_g = 1$, $x_{k-2} = (0, 0)$, $x_{k-1} = (1, 0)$,
  $\lambda_{k-1} = 2$, and $\eta_{k-1} = 0$. The source threshold yields $\check\lambda_k = 3$, yet
  $x_{\mathrm{test}} = (7/4, 0)$ achieves strict descent of the regularized Lagrangian while
  violating $g(x_{\mathrm{test}}) = 1/4 > 0$.
- **Repair**: Accounting for the cross-term sign gives the repaired multiplier threshold
  $\check\lambda_k \ge \frac{2 \eta_{k-1}}{\rho_g \|x_{k-1} - x_{k-2}\|^2} + \frac{\rho_f}{\rho_g} + 2 \lambda_{k-1}$
  (and the exact algebraic condition in `mem_feasibleSet_of_regLagrangian_descent` in
  [`NonConvexRegularized.lean`](Papers/arxiv_2505_09349/NonConvexRegularized.lean)).

### 7. Second Non-Convex Warm-Start Safety Lemma (`main.tex:2641-2645`)

- **Source statement**: The second warm-start safety lemma (`main.tex:2641-2645`) sets
  $\check\lambda_k \ge \frac{\eta_{k-1} + \check\eta}{-g(x_{k-1})} + \frac{\rho_f}{\rho_g} + 2 \lambda_{k-1}$
  with unit weight on $\eta_{k-1}$ and $\check\eta$, and asserts that a $\check\eta$-accurate
  minimizer $\check x_k$ of the next regularized Lagrangian satisfies the regularized constraint
  $g(\check x_k) + \frac{\rho_g}{2}\|\check x_k - x_{k-1}\|^2 \le 0$.
- **Counterexample**: [`erratum_nonconvex_safety_second_lemma`](Papers/arxiv_2505_09349/Errata.lean) constructs a globally
  $(1/2)$-smooth, $1$-Lipschitz planar instance ($f(x) = -\frac{1}{4}(x_0 - 1)^2 - x_0$,
  $g(x) = h_{\mathrm{smooth}}(x_0 - 1) - 1/2$, $\rho_f = \rho_g = 1$, $x_{k-2} = 0$,
  $x_{k-1} = (1, 0)$, $\lambda_{k-1} = 0$, $\eta_{k-1} = 0$, $\check\eta = 1/2$,
  $\check\lambda_k = 2$) satisfying all standing assumptions and the source formula with equality,
  yet the approximate minimizer $\check x_k = (37/15, 0)$ (suboptimality $12/25 \le 1/2 = \check\eta$)
  violates regularized feasibility with $g(\check x_k) + \frac{1}{2}\|\check x_k - x_{k-1}\|^2 = 17/450 > 0$.
- **Repair**: Under the quadratic regularization curvature condition $\rho_f / 2 \le \rho_f - M_f$,
  $\rho_g / 2 \le \rho_g - M_g$, scaling the tolerance terms by the factor $3$ gives the repaired
  warm-start threshold
  $\check\lambda_k > 2 \lambda_{k-1} + \frac{\rho_f}{\rho_g} + \frac{3 (\eta_{k-1} + \check\eta)}{-g(x_{k-1})}$
  (and non-strict $\ge$ for non-strict feasibility), yielding regularized feasibility for both exact
  and approximate minimizers (`regFun_neg_of_exact_min`, `regFun_neg_of_approx_min`, and
  `regFun_nonpos_of_approx_min` in [`NonConvexRegularized.lean`](Papers/arxiv_2505_09349/NonConvexRegularized.lean)).

### 8. SGD Sample-Complexity Scaling in Corollary 14 and Theorem 15 (`main.tex:1261, 1303, 2224`)

- **Source statement**: Corollary 14 (`main.tex:1261`) writes the
  per-round projected-SGD sample complexity as $O\!\left(\frac{(L + \hat\sigma)^2}{\mu_f \varepsilon^2}\right)$,
  and Theorem 15 (`main.tex:1303, 2224`; see also Table 1 at `main.tex:478, 491` and
  the Section 6 multiple-constraint convex summary at `main.tex:1436`) substitutes
  $\mu_f = \varepsilon / R^2$ into this expression to claim a total sample complexity of
  $\mathcal N(\varepsilon) = O(1 / \varepsilon^4)$ for Algorithm 2 on general smooth convex
  problems.
- **Counterexample**: [`erratum_sgd_sample_complexity_mu_sq_and_convex_eps_five`](Papers/arxiv_2505_09349/Errata.lean)
  constructs the planar instance $f_\mu(x) = \frac{\mu_f}{2}\|x\|^2$, $g(x) = x_0 - 2$
  ($M_g = 0$, $L_g = 1$, Slater point $0$ with margin $2$) with $N$ i.i.d. symmetric Rademacher
  gradient-noise vectors $\xi_i(\omega) = (\pm \hat\sigma) e_0$ on `Measure.pi` of uniform Bernoulli
  measures. The $N$-step SGD / empirical-average estimator has exact expected excess risk
  $\frac{\hat\sigma^2}{2 \mu_f N}$, so reaching SCSA's inner accuracy
  $\eta = \frac{\mu_f \varepsilon^2}{128 L_g^2}$ requires
  $N \ge \frac{64 \hat\sigma^2}{\mu_f^2 \varepsilon^2}$, which strictly exceeds
  $C \frac{(L + \hat\sigma)^2}{\mu_f \varepsilon^2}$ for every $C > 0$ at sufficiently small
  $\mu_f > 0$. Under Algorithm 2's regularization $\mu_f = \varepsilon / R^2$, each inner round
  requires $N \ge \frac{64 R^4 \hat\sigma^2}{\varepsilon^4}$ while traversing the SCSA dual step
  from $\check\lambda$ to $\lambda^*$ requires $T \ge \frac{8 R^2 (\check\lambda - \lambda^*)}{\varepsilon B}$
  outer steps, yielding total complexity
  $T N \ge \frac{512 R^6 \hat\sigma^2 (\check\lambda - \lambda^*)}{B \varepsilon^5}$ — strictly
  exceeding $C / \varepsilon^4$ for every $C > 0$ and all sufficiently small $\varepsilon > 0$.
- **Repair**: Retaining the missing factor $1 / \mu_f$ from $O(G^2 / (\mu_f \eta_t))$ at
  $\eta_t = \Theta(\mu_f \varepsilon^2 / L_g^2)$ yields the repaired per-round SGD budget
  $O\!\left(\frac{(L + \hat\sigma)^2}{\mu_f^2 \varepsilon^2}\right)$ in Corollary 14
  (`scsa_sgd_sample_complexity_le`) and the repaired total sample
  complexity $\tilde O(1 / \varepsilon^5)$ for Algorithm 2 in Theorem 15
  (`convex_scsa_sample_complexity_O_eps_pow_five` in [`SampleComplexity.lean`](Papers/arxiv_2505_09349/SampleComplexity.lean))
  (and correspondingly $\tilde O(1 / \varepsilon^6)$ for the Section 6 smoothed multiple-constraint
  convex case).

### Additional Minor Notational Notes

- In `main.tex:2222` (proof of Theorem 15), the prose briefly writes
  "$\varepsilon$-strongly-convex" for the regularized objective $\hat f(x) = f(x) + \frac{\mu_f}{2}\|x - x_0\|^2$
  with $\mu_f = \varepsilon / R^2$, whereas the very next line (`main.tex:2224`) uses the exact
  modulus $\mu_f = \varepsilon / R^2$. In [`SampleComplexity.lean`](Papers/arxiv_2505_09349/SampleComplexity.lean),
  `strongConvexOn_regFun_of_convexOn` states the exact modulus $\mu_f = \varepsilon / R^2$.
- Consistent with Algorithm 1's dual step size $\frac{\mu_f}{8 L_g^2}$ (`main.tex:903`), the
  Phase 1 denominator is $32 L_g^2$ and the Phase 2 contraction rate is
  $1 - \frac{\mu_f \mu_d}{32 L_g^2}$ (`SCSAConvergence.lean`).

### Proof-Architecture Notes

Three benign modularization and concentration conventions are used across the proof modules:

1. **Projected-SGD concentration via Markov's inequality (`SampleComplexity.lean`)**:
   `projSGD_high_prob_subopt_le`, `scsa_sgd_sample_complexity_le`, and
   `convex_scsa_sample_complexity_O_eps_pow_five` convert the standard $O((L + \hat\sigma)^2 /
   (\mu_f N))$ expected excess-risk bound of projected SGD into a high-probability guarantee with
   failure probability $\le \delta_{\mathrm{sgd}}$ via Markov's inequality, introducing a factor
   $1 / \delta_{\mathrm{sgd}}$. This avoids adding an unstated sub-Gaussian or bounded-gradient-noise
   tail hypothesis beyond the finite gradient-variance assumption $\hat\sigma^2$ used in
   Corollary 14 (`main.tex:1244-1262`).
2. **Modular initialization interface (`SCSASafety.lean`, `SCSAConvergence.lean`, `SafeInit.lean`)**:
   The combined SCSA safety and convergence theorems `scsa_prob_safety` (`SCSASafety.lean`) and
   `scsa_prob_convergence` (`SCSAConvergence.lean`) parameterize the safe-initialization phase via
   per-sample descent `hinit_desc` and lower-bound hypotheses (`hfMin`, `hlam1_init`), while
   stochastic minibatch initialization under finite failure probability $\le \delta_{\mathrm{init}}$
   is proved independently in `init_sgd_high_prob_safe_and_conv` (`SafeInit.lean`). On the
   intersection of the good initialization event and the good UCB event, safety and convergence hold
   simultaneously with total failure probability at most $\delta_{\mathrm{init}} + \delta$ by a
   union bound.
3. **Parametric per-round inner budget (`NonConvexConvergence.lean`)**:
   `safepd_total_sample_complexity` and `safepd_total_sample_complexity_theta` accept an explicit
   per-round inner sample budget hypothesis `hN` matching the parametric form of
   `scsa_sgd_sample_complexity_le`, cleanly decoupling SafePD's outer-loop and curvature analysis
   from the inner SCSA oracle call count.
