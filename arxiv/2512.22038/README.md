# Mean-Field Analysis and Optimal Control of a Dynamic Rating and Matchmaking System (`arXiv:2512.22038v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Wataru Nozawa, *Mean-Field Analysis and Optimal Control of a Dynamic Rating and Matchmaking System* (`arXiv:2512.22038v1`, `main_1225.tex`).

## Formalization Notes

All items below refer to Wataru Nozawa, *Mean-Field Analysis and Optimal Control of a Dynamic Rating and Matchmaking System* (`arXiv:2512.22038v1`, `main_1225.tex`).

1. **Initial rating dispersion in Definition 3.1 vs. Theorem 3.3 and Corollary 3.9** (`main_1225.tex`, lines 513–518 and 761–818)
   - **Note**: Definition 3.1 requires $\sigma_0 = 0$ alongside $r_0 \in [0, 1)$, whereas Theorem 3.3 and Corollary 3.9 evaluate the optimal rating scale $\sigma^*(r_0) = r_0 > 0$ at $t = 0$. When $r_0 \in (0, 1)$, no policy satisfying $\sigma_0 = 0$ attains $\sigma^*(r_0)$ at $t = 0$. Conversely, at the boundary $r_0 = 0$, $\sigma^*(0) = 0$ lies on the boundary of $(0, \infty)$, and no positive-scale pair $(K, \sigma) \in (0, \infty)^2$ maximizes the one-step accuracy transition.
   - **Counterexamples in Lean (`Papers.arxiv_2512_22038.MeanFieldRating`)**:
     - `not_optimalScaleStar_of_isAdmissibleLiteral` and `not_attained_benchmark_of_isAdmissibleLiteral` (`Papers/arxiv_2512_22038/OptimalControl.lean`) show that for $r_0 \in (0, 1)$, every `IsAdmissibleLiteral` policy satisfies $\sigma_0 = 0 \neq r_0 = \sigma^*(r_0)$.
     - `no_oneStep_maximizer_at_zero_of_pos_scale` (`Papers/arxiv_2512_22038/OptimalControl.lean`) proves that at $r_0 = 0$ with $\lambda > 0$, no pair $(K, \sigma) \in (0, \infty)^2$ maximizes `transitionPsi lam β 0 K η σ` on $(0, \infty)^2$.
   - **Amended statements**: Both cases are formalized separately: Formulation A (`IsPosScalePolicy`, $r_0 \in (0, 1)$, `discountedWelfare_le_separated` and `boltzmannTrajectory_separated_eq`) starts from $\sigma_0 = r_0 > 0$, while Formulation B (`IsAdmissibleLiteral`, $r_0 = 0$, `isAdmissibleLiteral_hybridSeparated`, `discountedWelfare_le_hybridSeparated`, and `boltzmannTrajectory_hybridSeparated_eq`) sets $\sigma_0 = 0$ at $t = 0$ and switches to $(K^*(r_t), \sigma^*(r_t))$ for $t \ge 1$.

2. **Sign of intermediate correlation trajectories in Corollary 3.9** (`main_1225.tex`, lines 798–808)
   - **Note**: The proof of Corollary 3.9 inductively applies $r_{t+1} \le \Phi(r_t)$ and monotonicity of $\Phi$ on $[0, 1)$ to deduce $r_t \le r_t^*$. Under an arbitrary admissible gain sequence $K_t > 0$, however, $r_t$ can become negative (for instance when $K_t(1 - \eta_t) > 1$), so $r_t$ need not remain in $[0, 1)$.
   - **Counterexample in Lean (`Papers.arxiv_2512_22038.MeanFieldRating`)**:
     - `inducedAccuracy_negative_step_witness` (`Papers/arxiv_2512_22038/OptimalControl.lean`) constructs an explicit admissible policy ($r_0 = 1/2, \sigma_0 = 10, \lambda = 99/100, \beta = 1, \eta_0 = 0, K_0 = 2$) for which $r_1 < 0$.
   - **Amended statements**: `abs_transitionPsi_le_invariantPhi` (`Papers/arxiv_2512_22038/TransitionAlgebra.lean`) proves $|r_{t+1}| \le \Phi(r_t)$, and `abs_inducedAccuracy_le_iterate_invariantPhi` (`Papers/arxiv_2512_22038/OptimalControl.lean`) proves $|r_t| \le \Phi^{[t]}(r_0)$ for all $t \ge 0$, from which $r_t \le \Phi^{[t]}(r_0)$ follows.

3. **Unbounded sorting costs in the infinite-horizon objective of Remark 3.2** (`main_1225.tex`, lines 541–543)
   - **Note**: Remark 3.2 notes that $\eta_t r_t^2 \le 1$ and $C(\eta_t) \ge 0$ imply each summand $\delta^t (\eta_t r_t^2 - C(\eta_t))$ is bounded above by $\delta^t$. Because $C(\eta) \to +\infty$ as $\eta \to 1^-$, policies with $\sum_{t=0}^{\infty} \delta^t C(\eta_t) = +\infty$ have partial sums diverging to $-\infty$, so the infinite series in equation (12) is not convergent without a finite-cost hypothesis or finite-horizon truncation.
   - **Amended statements**: `partialWelfare_le_discountedValueSum` (`Papers/arxiv_2512_22038/OptimalControl.lean`) establishes the upper bound unconditionally on all finite horizons $T$, and `discountedWelfare_le_discountedValueSum` establishes the infinite-horizon bound under `Summable (fun t ↦ δ ^ t * C (η t))`.

4. **Quotient-rule coefficient in the proof of Proposition 3.5** (`main_1225.tex`, line 683)
   - **Note**: Proposition 3.5 holds as stated, while its proof at line 683 writes the derivative of $g(x) = x + (1 - x)^2 / (\beta^2 + 2(1 - x))$ as
     $$1 - \frac{2(1 - x)[\beta^2 + 3(1 - x)]}{(\beta^2 + 2(1 - x))^2}$$
     instead of the true derivative
     $$1 - \frac{2(1 - x)[\beta^2 + (1 - x)]}{(\beta^2 + 2(1 - x))^2} = \frac{\beta^4 + 2\beta^2(1 - x) + 2(1 - x)^2}{(\beta^2 + 2(1 - x))^2}.$$
   - **Counterexample in Lean (`Papers.arxiv_2512_22038.MeanFieldRating`)**:
     - `paperProofGDerivLiteral_half_zero` (`Papers/arxiv_2512_22038/EquilibriumDynamics.lean`) proves that at $\beta = 1/2$ and $x = 0$, the literal formula in line 683 evaluates to $-23/81 < 0$.
   - **Formalized statement**: `hasDerivAt_kineticSqMap` and `kineticSqMap_deriv_pos` (`Papers/arxiv_2512_22038/EquilibriumDynamics.lean`) establish the exact derivative and its strict positivity for all $\beta \neq 0$ or $x < 1$.

5. **Stationary conditional rating variance and self-consistency threshold in Appendix A.2** (`main_1225.tex`, lines 1079–1152)
   - **Note**: For the stationary bivariate Ornstein–Uhlenbeck system $\mathrm{d}\rho_t = -\theta \rho_t\,\mathrm{d}t + \sigma_\rho\,\mathrm{d}B_t$, $\mathrm{d}X_t = \kappa(\rho_t - X_t)\,\mathrm{d}t + \sigma_X\,\mathrm{d}W_t$, line 1151 states the stationary conditional variance of $X_\infty$ given $\rho_\infty$ as $\sigma_X^2 / (2\kappa)$. By the Schur complement $S_{11} - S_{01}^2 / S_{00}$ of the stationary Lyapunov covariance $S$, the exact conditional variance is $\sigma_X^2 / (2\kappa) + \frac{\theta\kappa}{(\theta+\kappa)^2} S_{00}$, which strictly exceeds $\sigma_X^2 / (2\kappa)$ whenever $\theta, \kappa, \sigma_\rho > 0$. Furthermore, coupling the stationary Lyapunov equation with the self-consistent diffusion relation $\sigma_X^2 = \kappa^2\bigl[\sigma_M^2 + (1 - r^2) + (1 - \eta^2)(r - \sigma)^2\bigr]$ (where $r = S_{01}/\sqrt{S_{00} S_{11}}$, $\sigma = \sqrt{S_{11}}$, and $S_{00} = 1$) admits a positive-definite solution if and only if $\kappa(1 - \eta^2) < 2$.
   - **Counterexamples in Lean (`Papers.arxiv_2512_22038.MeanFieldRating`)**:
     - `ouStationaryCov_condVar_gt` (`Papers/arxiv_2512_22038/ContinuousTimeLimit.lean`) proves $\sigma_X^2 / (2\kappa) < S_{11} - S_{01}^2 / S_{00}$ whenever $\theta, \sigma_\rho, \kappa > 0$.
     - `not_exists_selfConsistent_ouStationaryCov_witness` (`Papers/arxiv_2512_22038/ContinuousTimeLimit.lean`) proves that at $\kappa = 2, \eta = 0, \theta = 1, \sigma_\rho = \sqrt{2}, \sigma_M = 1$, no positive-semidefinite stationary covariance matrix satisfies both the Lyapunov equation and the self-consistent diffusion identity.
   - **Amended statements**: `ouStationaryCov_condVar_eq` gives the exact Schur-complement formula, and `existsUnique_selfConsistent_ouStationaryCov_iff` and `unique_selfConsistent_ouStationaryCov` establish existence and uniqueness of the positive-definite self-consistent stationary covariance if and only if $\kappa(1 - \eta^2) < 2$.

6. **Moment-order regime for the planar $W_2^2$ empirical rate in Proposition A.5** (`main_1225.tex`, lines 1188–1192 and 1261–1266)
   - **Note**: Assumption A.3(A1) assumes finite $(2 + \delta)$-th moments $\mu_t \in \mathcal{P}_{2+\delta}(\mathbb{R}^2)$ for some $\delta > 0$, and the empirical-rate display in Proposition A.5 states $\alpha_N(T) = O(N^{-1/2})$ up to logarithmic factors in dimension $2$. By Fournier–Guillin (2015, Theorem 1, $d = 2, p = 2$), the $N^{-1/2}$ rate (up to logarithmic factors) holds when $q = 2 + \delta \ge 4$ (i.e., $\delta \ge 2$: $O(N^{-1/2})$ for $\delta > 2$ and $O(N^{-1/2}\log(2+N))$ for $\delta = 2$), whereas for $0 < \delta < 2$ ($2 < q < 4$) the sharp empirical $W_2^2$ rate is $O(N^{-(q-2)/q}) = O(N^{-\delta/(2+\delta)})$, which strictly dominates $N^{-1/2}(\log(2+N))^\gamma$ for every $\gamma \in \mathbb{R}$. Qualitative convergence $\alpha_N(T) \to 0$, weak convergence $\mu_t^N \Rightarrow \mu_t$, and Sznitman $\mu_t$-chaoticity still hold for all $\delta > 0$.
   - **Counterexample in Lean (`Papers.arxiv_2512_22038.MeanFieldRating`)**:
     - `not_fournierGuillin_sqrtN_log_of_moment_five_halves` (`Papers/arxiv_2512_22038/PropagationOfChaosLimit.lean`) constructs for every horizon $T$ a probability law $\mu_0 \in \mathcal{P}_{5/2}(\mathbb{R}^2)$ ($\delta = 1/2$) satisfying $\alpha_N(T) \ge \frac{1}{24} N^{-1/3}$ for all $N \ge 1$, refuting $\alpha_N(T) \le C (\log(2 + N))^\gamma / \sqrt{N}$ for all $C, \gamma \in \mathbb{R}$.
   - **Amended statements**: `quant_propagation_of_chaos_fournier_guillin_rate_of_four_lt` ($\delta > 2$), `quant_propagation_of_chaos_fournier_guillin_rate` ($\delta = 2$), and `quant_propagation_of_chaos_fournier_guillin_rate_of_lt_four` ($0 < \delta < 2$) in `Papers/arxiv_2512_22038/PropagationOfChaosLimit.lean` establish the sharp Fournier–Guillin rates in all three moment regimes from first principles, and `tendsto_quant_propagation_of_chaos`, `tendsto_empiricalMeasure_law_particleTraj`, and `isSznitmanChaotic_particleTraj` establish $W_2^2$ convergence, weak convergence $\mu_t^N \Rightarrow \mu_t$, and Sznitman $\mu_t$-chaoticity for every $\delta > 0$.

7. **Positivity hypothesis $\lambda > 0$ for uniqueness in Theorem 3.3** (`main_1225.tex`, Section 2.1, line 236 and Section 3.2, lines 557–576)
   - **Note**: Section 2.1 allows $\lambda \in [0, 1]$, whereas Theorem 3.3 states that $(K^*(r), \sigma^*(r)) \in (0, \infty)^2$ is the unique maximizer of $\Psi(r, K, \eta, \sigma)$ on $(0, \infty)^2$. When $\lambda = 0$, the transition map $\Psi(r, K, \eta, \sigma)$ is identically zero for all $(K, \sigma) \in (0, \infty)^2$, so every positive pair is a maximizer and uniqueness fails.
   - **Counterexample in Lean (`Papers.arxiv_2512_22038.MeanFieldRating`)**:
     - `not_existsUnique_maximizer_transitionPsi_zero_lam` (`Papers/arxiv_2512_22038/TransitionAlgebra.lean`) proves that when $\lambda = 0$, there is no unique maximizer of `transitionPsi 0 β r K η σ` on $(0, \infty)^2$.
   - **Formalized statement**: `transitionPsi_existsUnique_maximizer` (`Papers/arxiv_2512_22038/TransitionAlgebra.lean`) establishes uniqueness of $(K^*(r), \sigma^*(r))$ under the explicit positivity hypothesis $0 < \lambda$.

## Source & Attribution

- **Title**: *Mean-Field Analysis and Optimal Control of a Dynamic Rating and Matchmaking System*
- **Author(s)**: Wataru Nozawa
- **Copyright**: Copyright © 2025 Wataru Nozawa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.22038 (`arXiv:2512.22038v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2512_22038.MeanFieldRating` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization covers all analytical results, proofs, and numerical benchmarks in `main_1225.tex` (Sections 2–4 and Appendix A, Subsections A.1–A.5):
- Microscopic skill and matching transition kernels, the nonlinear Boltzmann–Enskog operator, exact bivariate Gaussian closure (Proposition 2.2), and exact covariance/correlation transition dynamics (Theorem 2.3, Appendix A.4).
- Optimal filtering and the invariance principle (Theorem 3.3, Appendix A.5), reducing the infinite-dimensional mean-field control problem to a one-dimensional deterministic recursion (Corollary 3.9) via a dynamic programming separation principle (Remark 3.10).
- Existence, uniqueness, and global monotone convergence to the equilibrium accuracy (Proposition 3.5), the Red Queen invariance property (Remark 3.6), monotonicity of the instantaneous value envelope (Lemma 3.7), and the second-order matchmaking phase transition under quadratic sorting costs (Proposition 3.11).
- Section 4 numerical benchmarks: constant-policy Gaussian trajectory stability (Section 4.1), equilibrium accuracy levels and convergence from $r_0 = 0$ (Section 4.2), and optimal-policy data collapse across matching intensities versus suboptimal fixed-scale divergence (Section 4.3).
- Continuous-time Ornstein–Uhlenbeck diffusion limit, state-independent shadow-opponent conditional variance (Lemma A.1), time-dependent and distribution-dependent McKean–Vlasov Fokker–Planck PDE Gaussian closure (Proposition A.2), Schur-complement stationary variance, and the self-consistency threshold $\kappa(1 - \eta^2) < 2$ (Appendix A.2).
- $W_2$-Lipschitz continuity of second-moment functionals (Lemma A.4), quantitative finite-horizon propagation of chaos (Proposition A.5, Appendix A.3) with an $N$-independent constant $C_T$ on genuine canonical probability measures and Wasserstein distances, first-principles planar Fournier–Guillin (2015) empirical $W_2^2$ rates across all moment regimes ($q > 4$, $q = 4$, $2 < q < 4$), weak convergence $\mu_t^N \Rightarrow \mu_t$, and Sznitman $\mu_t$-chaoticity.

Verified discrepancies between the compiled preprint and the exact mathematical statements are documented in `## Formalization Notes` together with compiling Lean counterexamples and amended theorems.

## Module Overview

| Module | Source Sections | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2512_22038/TransitionAlgebra.lean` | Sec. 2.3 (Thm. 2.3), Sec. 3.2 (Thm. 3.3), App. A.4–A.5 | `preScalingVar`, `transitionPsi`, `kalmanGainStar`, `optimalScaleStar`, `invariantPhi`, `abs_transitionPsi_le_invariantPhi`, `transitionPsi_isMaxOn`, `transitionPsi_existsUnique_maximizer`. |
| `Papers/arxiv_2512_22038/EquilibriumDynamics.lean` | Sec. 3.3 (Prop. 3.5, Rem. 3.6), Sec. 4.2 | `kineticSqMap`, `fixedPtQuad`, `equilibriumAccuracy`, `existsUnique_fixedPt_invariantPhi`, `tendsto_iterate_invariantPhi`, `equilibriumAccuracy_benchmark_99_1`. |
| `Papers/arxiv_2512_22038/ValueAndPhase.lean` | Sec. 3.1, Sec. 3.3 (Lem. 3.7), Sec. 3.5 (Prop. 3.11) | `IsAdmissibleSortingCost`, `instNetUtility`, `valueEnvelope`, `IsAdmissibleSortingCost.monotoneOn_valueEnvelope_Ioc`, `barrierCost`, `optimalMatchmaking`, `not_differentiableAt_optimalMatchmaking`. |
| `Papers/arxiv_2512_22038/KineticModel.lean` | Sec. 2.1–2.3, Prop. 2.2, Thm. 2.3, App. A.1, App. A.4 | `skillTransitionKernel`, `matchingKernel`, `boltzmannStep`, `boltzmannTrajectory`, `boltzmannStep_isCenteredBivariateGaussian`, `boltzmannStep_bivariateGaussianCov`, `corr_boltzmannStep`. |
| `Papers/arxiv_2512_22038/OptimalControl.lean` | Sec. 3.1 (Def. 3.1, Rem. 3.2), Sec. 3.4 (Cor. 3.9, Rem. 3.10), Sec. 4.1 & 4.3 | `IsAdmissibleLiteral`, `IsPosScalePolicy`, `inducedAccuracy`, `discountedWelfare`, `discountedWelfare_le_separated`, `discountedWelfare_le_hybridSeparated`, `boltzmannTrajectory_separated_eq`, `invariance_data_collapse_benchmark`, `suboptimal_fixed_scale_diverges_benchmark`. |
| `Papers/arxiv_2512_22038/ContinuousTimeLimit.lean` | App. A.2, Lem. A.1, Prop. A.2 | `bivariateBaseCov`, `shadowOpponentBaseMeasure`, `condVar_ctOpponentDiff_ae`, `ouTransitionMeasure`, `hasDerivAt_bivariateGaussianDensity_ou`, `ouStationaryCov`, `eq_multivariateGaussian_ouStationaryCov_of_stationary`, `existsUnique_selfConsistent_ouStationaryCov_iff`. |
| `Papers/arxiv_2512_22038/TimeDependentFokkerPlanck.lean` | App. A.2, Prop. A.2 (Fokker–Planck PDE) | `ouTimeDepDuhamelCov`, `ouTimeDepCov`, `ouTimeDepTransitionMeasure`, `hasDerivAt_bivariateGaussianDensity_ouTimeDep`, `hasDerivAt_bivariateGaussianDensity_mckeanVlasov`, `exists_mckeanVlasov_gaussian_pde_witness`, `exists_ouTimeDep_nonconst_gaussian_pde_witness`. |
| `Papers/arxiv_2512_22038/PropagationOfChaos.lean` | App. A.3, Ass. A.3, Lem. A.4 | `w2Dist`, `particleEmpiricalMeasure`, `empW2SqError`, `alphaN`, `particleTraj`, `abs_meanSqRating_sub_le`, `abs_meanCrossMoment_sub_le`, `abs_ratingVar_sub_le`, `abs_skillRatingCov_sub_le`, `abs_skillRatingCorrOfMeasure_sub_le`. |
| `Papers/arxiv_2512_22038/PropagationOfChaosEstimate.lean` | App. A.3, Prop. A.5 | `isSymmetricMeasure_map_particleTraj`, `quant_propagation_of_chaos`, `exists_quant_propagation_of_chaos_witness`. |
| `Papers/arxiv_2512_22038/PropagationOfChaosLimit.lean` | App. A.3, Prop. A.5 | `quant_propagation_of_chaos_fournier_guillin_rate`, `quant_propagation_of_chaos_fournier_guillin_rate_of_four_lt`, `quant_propagation_of_chaos_fournier_guillin_rate_of_lt_four`, `tendsto_quant_propagation_of_chaos`, `tendsto_empiricalMeasure_law_particleTraj`, `IsSznitmanChaotic`, `isSznitmanChaotic_particleTraj`, `not_fournierGuillin_sqrtN_log_of_moment_five_halves`, `exists_sznitmanChaotic_particleTraj_witness`. |
