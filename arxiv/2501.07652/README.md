# Finite Sample Identification of Partially Observed Bilinear Dynamical Systems (`arXiv:2501.07652v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yahya Sattar, Yassir Jedra, Maryam Fazel, and Sarah Dean, *Finite Sample Identification of Partially Observed Bilinear Dynamical Systems* (`arXiv:2501.07652v2`).

## Formalization Notes

All items below concern compiled LaTeX in `main.tex` (`arXiv:2501.07652v2`).

### 1. Boundary condition `T = L` in Proposition 1 (`prop:multiplier process`)

- **Location**: `main.tex`, lines 1525–1532 (Section 4.2, `prop:multiplier process`).
- **Source statement**: For $\delta \in (0, 1)$ and $T \ge L$, Proposition 1 states that with probability $1 - \delta$,
  $$\left\| \sum_{t=L}^T \tilde{u}_t (F_t \tilde{w}_t)^\top \right\|_{\mathrm{op}} \le C_2 \frac{\kappa}{1 - \rho} \sqrt{L(T - L)(p + 1)^{L+1}\left(\log\left(\frac{eL}{\delta}\right) + m + nL + (p+1)^{L+1}\right)}$$
  for a positive constant $C_2 = \mathrm{poly}(\sigma, \|C\|_{\mathrm{op}})$.
- **Note**: At the boundary $T = L$ (which is explicitly permitted by the hypothesis $T \ge L$), the factor $T - L$ inside the square root equals $0$, making the stated upper bound identically $0$. However, the sum over $t \in [L, T]$ contains $T - L + 1 = 1$ nonzero summand $\tilde{u}_L (F_L \tilde{w}_L)^\top$, whose operator norm is strictly positive almost surely under standard non-degenerate noise assumptions (for instance, i.i.d. $\mathcal{N}(0, I)$ noise). Note that Appendix C.2 (`main.tex:2181, 2185, 2190`) derives a bound with the factor $T - L + 2$ inside the radical (from the $T - L + 1$ summands), and only the main-text statement drops the additive constant.
- **Formal counterexample**: `Papers.arxiv_2501_07652.exists_multiplierProcessMatrix_counterexample_at_eq` in `Papers/arxiv_2501_07652/MultiplierAndBias.lean` constructs an explicit infinite-product probability space `(ℕ ⊕ ℕ ⊕ ℕ) → EuclideanSpace ℝ (Fin 1)` with `n = p = m = 1`, `L = T = 1`, `sys = ⟨0, 0, 1, 1, 1⟩` (which is $(\sqrt{1} \cdot \mathcal{S}^0, 1, 1/2)$-uniformly stable), i.i.d. $\mathrm{Unif}(\sqrt{1} \cdot \mathcal{S}^0)$ inputs $(u_t)$, and i.i.d. $\mathcal{N}(0, 1)$ noise processes $(w_t), (z_t)$ (`σ = 1`), and proves under all standing assumptions of Section 2 that for every constant $C_2 \in \mathbb{R}$ and every $\delta \in (0, 1)$, the event with factor $T - L = 0$ has probability $0 < 1 - \delta$.
- **Repairs**:
  1. `Papers.arxiv_2501_07652.measure_norm_multiplierProcessMatrix_le_succ` (`MultiplierAndBias.lean`): retains $L \le T$ and replaces $T - L$ inside the radical with the true summand count $T - L + 1$ (with explicit constant $5(1 + \|C\|_{\mathrm{op}})\sigma$).
  2. `Papers.arxiv_2501_07652.measure_norm_multiplierProcessMatrix_le` (`MultiplierAndBias.lean`): strengthens the horizon condition to $L < T$ (under which $T - L + 1 \le 2(T - L)$) and retains the exact $T - L$ factor inside the radical (with explicit constant $7(1 + \|C\|_{\mathrm{op}})\sigma$).
- **Effect on Theorem 1 (`thm:main`)**: None. The sample complexity condition in Theorem 1 (`eqn:trajectory_size_main_thm`) enforces $T - L \ge 384 > 0$, so $L < T$ holds automatically in `MainTheorem.lean`.

### 2. Conditional subgaussianity hypothesis in Lemma 5 (`lem:freedman`)

- **Location**: `main.tex`, lines 2240–2245 (Appendix D, `lem:freedman`).
- **Source statement**: For a filtration $\{\mathcal{F}_t\}_{t \ge 0}$, $\mathcal{F}_t$-measurable noise vectors $\eta_t$ that are zero-mean and $\sigma^2$-subgaussian, and $\mathcal{F}_{t-1}$-measurable vectors $x_t$ satisfying $\|x_t\|_2 \le K$ almost surely, the lemma states a Freedman/Azuma–Hoeffding concentration bound for $\sum_t \langle x_t, \eta_t \rangle$ with variance proxy proportional to $T \sigma^2 K^2$.
- **Note**: Stating marginal zero-mean $\sigma^2$-subgaussianity of each $\eta_t$ without conditioning on the prior $\sigma$-algebra $\mathcal{F}_{t-1}$ does not prevent step-to-step dependence (for instance, if $\eta_t = \eta_1$ for all $t$ with $\eta_1 \sim \mathcal{N}(0, \sigma^2 I)$ and $x_t = e_1$, the sum $\sum_{t=1}^T \langle x_t, \eta_t \rangle$ has variance $T^2 \sigma^2$ rather than $T \sigma^2$). Standard martingale MGF arguments require conditional $\sigma^2$-subgaussianity given $\mathcal{F}_{t-1}$ (which follows in particular when each $\eta_t$ is marginally $\sigma^2$-subgaussian and independent of the history up to $t - 1$).
- **Repairs** (`Papers/arxiv_2501_07652/ConcentrationTools.lean`):
  1. `Papers.arxiv_2501_07652.IsCondSubgaussianVec`: defines conditional $\sigma^2$-subgaussianity `IsCondSubgaussianVec (ℱ k) (η k) σ μ` given the filtration $\sigma$-algebra `ℱ k`, requiring `0 ≤ σ`, `StronglyMeasurable[mΩ] (η k)`, and `μ[exp (t * ⟪x, η k⟫) | ℱ k] ≤ᵐ[μ] exp (σ ^ 2 * K ^ 2 * t ^ 2 / 2)` for every `ℱ k`-strongly-measurable predictable vector `x` with `‖x ω‖ ≤ K` a.s. (`0 ≤ K`) and every `t : ℝ`. Under this hypothesis (with `η k` `ℱ (k + 1)`-strongly-measurable and `x k` `ℱ k`-strongly-measurable), `hasSubgaussianMGF_sum_inner_of_isCondSubgaussianVec`, `measure_sum_inner_gt_le_of_isCondSubgaussianVec`, `measure_abs_sum_inner_gt_le_of_isCondSubgaussianVec`, and `measure_abs_sum_inner_le_of_isCondSubgaussianVec` prove the martingale MGF bound and Freedman concentration bounds under standard Lean axioms.
  2. `Papers.arxiv_2501_07652.hasSubgaussianMGF_sum_inner_of_indep_isSubgaussianVec` and `Papers.arxiv_2501_07652.measure_abs_sum_inner_le_of_indep_isSubgaussianVec` (`ConcentrationTools.lean`): separately prove the step-by-step independence bridge used downstream in `MultiplierAndBias.lean`, where each `η k` is marginally `σ²`-subgaussian and independent of `(fun j ≤ k ↦ x j, fun j < k ↦ η j)`.
- **Effect on Theorem 1 (`thm:main`)**: None. Downstream applications in `MultiplierAndBias.lean` satisfy the step-by-step independence hypothesis via disjoint-block independence (`blockSigma`).

## Source & Attribution

- **Title**: *Finite Sample Identification of Partially Observed Bilinear Dynamical Systems*
- **Author(s)**: Yahya Sattar, Yassir Jedra, Maryam Fazel, Sarah Dean
- **Copyright**: Copyright © 2025 Yahya Sattar, Yassir Jedra, Maryam Fazel, Sarah Dean (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.07652 (`arXiv:2501.07652v2`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized target**: `Papers.arxiv_2501_07652` (root export [`Papers/arxiv_2501_07652.lean`](Papers/arxiv_2501_07652/)), strictly inside `namespace Papers.arxiv_2501_07652`.
- **Discrepancy repaired**: Proposition 1 (`prop:multiplier process`, `main.tex:1525–1532`) fails at $T = L$; a genuine infinite-product counterexample (`exists_multiplierProcessMatrix_counterexample_at_eq`) and both amended bounds (`measure_norm_multiplierProcessMatrix_le_succ` for $T \ge L$ and `measure_norm_multiplierProcessMatrix_le` for $T > L$) are proved in [`MultiplierAndBias.lean`](Papers/arxiv_2501_07652/MultiplierAndBias.lean) and documented in `## Formalization Notes`.
- **Empirical plots excluded**: Section 5 (`sec:experiments`, Figure 1) presents synthetic Monte Carlo plots comparing Gaussian and spherical excitation and illustrating double descent at $T - L = d_{\tilde{u}}$; those numerical plots contain no formal mathematical claims beyond the covariate dimension $d_{\tilde{u}} = (p+1)^L + p - 1$ (`covariateDim_def`, yielding $2188$ at $p = 2, L = 7$) and hypercontractivity constants $\gamma = 3$ vs. $\gamma = 3/(1 + 2/p)$ already proved in [`CovariateFeatures.lean`](Papers/arxiv_2501_07652/CovariateFeatures.lean) and [`InputHypercontractivity.lean`](Papers/arxiv_2501_07652/InputHypercontractivity.lean).

## Module Map & Source Correspondence

| Module | Paper sections & labels | Main declarations |
|:--- |:--- |:--- |
| [`SystemAndStability.lean`](Papers/arxiv_2501_07652/SystemAndStability.lean) | §2.1, §2.2, App. A (`def:stability`, `ass:stability`, `lem:stability notion`, `lem:upper bound stability`) | `BilinearDynamics`, `stateTrajectory`, `outputTrajectory`, `transientBound`, `IsUniformlyStable`, `IsSphereUniformlyStable`, `exists_isUniformlyStable_of_jointSpectralRadius_lt_one`, `IsUniformlyStable.norm_noisePropagationMatrix_le`, `exists_nontrivial_sphereUniformlyStable_bilinearDynamics` |
| [`CovariateFeatures.lean`](Papers/arxiv_2501_07652/CovariateFeatures.lean) | §3, App. B.2 (`eqn:util_wtil_vec`, `eqn:util_vec`) | `augmentedInput`, `CovariateIdx`, `covariateDim_def`, `card_covariateIdx`, `auxCovariateBlock`, `covariateLagBlock`, `covariateVec`, `covariateWindowMap`, `designMatrix`, `covariateGramMatrix`, `norm_covariateGramMatrix_le_covariateDim` |
| [`ConcentrationTools.lean`](Papers/arxiv_2501_07652/ConcentrationTools.lean) | §2.1, App. B.3, App. D (`lem:freedman`, `lem:net argument`) | `uniformScaledSphereMeasure`, `isSubgaussianVec_sqrt_of_hasLaw_uniformScaledSphere`, `isSubgaussianVec_of_hasLaw_uniformScaledSphere`, `mgf_inner_uniformScaledSphere_le`, `IsCondSubgaussianVec`, `hasSubgaussianMGF_sum_inner_of_isCondSubgaussianVec`, `measure_opNorm_gt_two_mul_le_nine_pow`, `measure_sum_le_of_nonneg_iIndepFun` |
| [`MarkovParameters.lean`](Papers/arxiv_2501_07652/MarkovParameters.lean) | §3, §4 (`eq:input-output form`, `eqn:ERM_Ghat`, `eq:estimation error`, `eq:error decomposition`, `rem:param recov`) | `BilinearDynamics.markovMatrix`, `outputTrajectory_eq_markov_linear_form`, `leastSquaresEstimator`, `isMinOn_leastSquaresEstimator`, `frobeniusNorm_leastSquaresEstimator_le`, `BilinearDynamics.norm_leastSquaresEstimator_sub_le`, `extractFeedthrough`, `extractSingleModeMarkov`, `singleModeHankel_markovMatrix`, `norm_singleModeHankel_sub_le` |
| [`InputHypercontractivity.lean`](Papers/arxiv_2501_07652/InputHypercontractivity.lean) | §4.1, App. B.1 (`def:hypercont`, `ass:input distribution`, `lemma:hyper_to_moment`) | `IsIsotropicVec`, `HasZeroThirdMomentMarginals`, `IsHypercontractive`, `HasInputDistProps`, `hasInputDistProps_three_of_hasLaw_stdGaussian`, `hasInputDistProps_of_hasLaw_uniformScaledSphere`, `integral_quadForm_mul_le_of_isHypercontractive` |
| [`CovariateMoments.lean`](Papers/arxiv_2501_07652/CovariateMoments.lean) | App. B.2 (`lemma:hyper_to_moment_cov`) | `integral_covariateVec_eq_zero`, `integral_inner_covariateVec_sq`, `integral_auxCovariateBlock_pow_four_le`, `integral_inner_covariateVec_pow_four_le`, `covariateVec_moment_bounds` |
| [`MultiplierAndBias.lean`](Papers/arxiv_2501_07652/MultiplierAndBias.lean) | §4.2, §4.3, App. C.2–C.3 (`prop:multiplier process`, `prop:truncation bias`) | `measure_norm_multiplierProcessMatrix_le_succ`, `measure_norm_multiplierProcessMatrix_le`, `exists_multiplierProcessMatrix_counterexample_at_eq`, `preTruncationBiasMatrix`, `measure_norm_truncationBiasMatrix_le` |
| [`PersistenceOfExcitation.lean`](Papers/arxiv_2501_07652/PersistenceOfExcitation.lean) | §4.1, App. B.3 (`thm:persistence`, `eqn:trajectory_size_main`, Remark B.1) | `residueBlock`, `iIndepFun_covariateVec_residueBlock`, `measure_sum_inner_covariateVec_sq_le`, `measure_lambdaMin_covariateGramMatrix_ge_exact`, `measure_lambdaMin_covariateGramMatrix_ge`, `measure_lambdaMin_covariateGramMatrix_ge_spherical_net`, `measure_lambdaMin_covariateGramMatrix_ge_of_uniformScaledSphere` |
| [`MainTheorem.lean`](Papers/arxiv_2501_07652/MainTheorem.lean) | §3, App. C.1 (`thm:main`, `eq:error bound`, `eqn:trajectory_size_main_thm`) | `measure_norm_leastSquaresEstimator_sub_le`, `exists_poly_const_measure_norm_leastSquaresEstimator_sub_le`, `exists_joint_nonvacuous_mainTheorem_witness` |
