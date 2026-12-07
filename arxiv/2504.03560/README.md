# Stochastic Optimization with Optimal Importance Sampling (`arXiv:2504.03560`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of *Stochastic Optimization with Optimal Importance Sampling* by
Liviu Aolaritei, Bart P. G. Van Parys, Henry Lam, and Michael I. Jordan (`arXiv:2504.03560v3`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external
megatheorem axioms.

## Formalization Notes

### Source Paper Errata (`arXiv:2504.03560v3`)

All headline results of `arXiv:2504.03560v3` (Fact 2.2, Lemma 2.4, Lemmas 3.2/3.4/3.6, Lemma 4.2,
Theorem 5.2, Proposition 5.5, Theorem 5.9, Corollary 5.10, and Appendix Lemmas B.1–B.3, C.1,
D.1–D.2) hold under standard Lean axioms. During line-by-line formalization, seven local formula,
example-normalization, appendix-statement, or intermediate proof-step discrepancies in `main.tex`
were identified; each is backed below by a compiled, `sorry`-free public counterexample theorem in
`Papers/arxiv_2504_03560/` alongside its sharp repaired theorem.

1. **Section 3, Eq. (14) — Squared vs. unsquared norm in the oracle IS Radon–Nikodym derivative.**
   - *Printed formula*: $\mathbb{P}_\star(\mathcal{E}) := \frac{\int_{\mathcal{E}} \|\mathrm{P}_{A_a^\star} G(\theta^\star, x)\|_2^2\,\mathrm{d}\mathbb{P}_0(x)}{\int \|\mathrm{P}_{A_a^\star} G(\theta^\star, x)\|_2^2\,\mathrm{d}\mathbb{P}_0(x)}$.
   - *Diagnosis*: By Cauchy–Schwarz / Jensen's inequality on $\int \|h(x)\|_2^2 (\mathrm{d}\mathbb{P}_0 / \mathrm{d}\mathbb{P}_{\mathrm{IS}})(x)\,\mathrm{d}\mathbb{P}_0(x)$, minimizing $\mathrm{tr}(\mathrm{Var}_{\mathbb{P}_{\mathrm{IS}}}[\mathrm{P}_{A_a^\star} G_{\mathrm{IS}}(\theta^\star, X)])$ requires density proportional to the *unsquared* Euclidean norm $\|\mathrm{P}_{A_a^\star} G(\theta^\star, x)\|_2$, not its square.
   - *Compiled counterexample*: `exists_squaredNorm_oracleIS_not_optimal_counterexample` (`ImportanceSampling.lean`) constructs a concrete bounded polyhedral problem satisfying `AssumptionSO` where `paperSquaredISMeasure` yields strictly larger projected variance trace ($2$) than `oracleISMeasure` ($16/9$).
   - *Compiled repair*: `oracleISMeasure_unsquared_isMin_trace` (`ImportanceSampling.lean`) proves global trace optimality of the unsquared-norm distribution `oracleISMeasure`.

2. **Section 3.1, Example 3.3 (Normal Quantile Estimation) — Dropped $2\pi$ factor from $p(\theta^\star)^2$ in the tilted asymptotic variance bound.**
   - *Printed display*: For a 1D standard normal $X \sim \mathcal{N}(0, 1)$ and $\alpha$-th quantile $\theta^\star > 0$ ($\alpha < 1/2$), the paper bounds the tilted gradient variance by $\frac{1}{2}\exp(-\theta^{\star 2})\exp((\theta^\star - \mu)^2 / 2)$ and concludes $\sigma^2(\mu) \le \frac{1}{2}\exp((\theta^\star - \mu)^2 / 2)$ with $\min_{\mu \ge 0} \sigma(\mu)^2 = \sigma(\theta^\star)^2 \le 1/2$.
   - *Diagnosis*: Dividing the gradient variance bound by $f''(\theta^\star)^2 = p(\theta^\star)^2 = (2\pi)^{-1} \exp(-\theta^{\star 2})$ introduces a factor of $2\pi$, yielding $\sigma^2(\mu) \le \pi \exp((\theta^\star - \mu)^2 / 2)$ rather than $\frac{1}{2}\exp((\theta^\star - \mu)^2 / 2)$. Moreover, as $\theta^\star \to 0^+$ ($\alpha \to (1/2)^-$), the exact tilted asymptotic variance $\sigma(\theta^\star)^2$ approaches $\pi/2 > 1/2$, violating $\sigma(\theta^\star)^2 \le 1/2$.
   - *Compiled counterexample*: `nqe_tilted_asymptotic_var_gt_half_counterexample` (`ImportanceSampling.lean`) proves that for small $\theta^\star > 0$ near $\theta^\star \to 0^+$, the exact tilted asymptotic variance $\sigma(\theta^\star)^2$ strictly exceeds $1/2$.
   - *Compiled repair*: `nqe_tilted_second_moment_and_var_le` (`ImportanceSampling.lean`) establishes the exact 1D tilted second-moment and asymptotic variance bounds retaining the $2\pi$ factor from $p(\theta^\star)^2$.

3. **Section 3.2, Example 3.5 (Exponential / Laplace Quantile Estimation) — $\alpha X$ typo in the 1D quantile objective.**
   - *Printed formula*: $\min_{\theta \in \mathbb{R}} f(\theta) = \mathbb{E}_{X \sim \mathcal{E}(0, 1)}[\alpha X + \max(X - \theta, 0)]$ for the standard Laplace density $p(x) = \frac{1}{2}\exp(-|x|)$ and $\alpha \in (0, 1/2)$.
   - *Diagnosis*: Writing $\alpha X$ instead of $\alpha \theta$ removes the linear penalty in $\theta$, making $\theta \mapsto \mathbb{E}[\alpha X + \max(X - \theta, 0)]$ strictly decreasing on $\mathbb{R}$ with no minimizer. Replacing $\alpha X$ by $\alpha \theta$ recovers the 1D quantile objective $f(\theta) = \mathbb{E}[\alpha \theta + \max(X - \theta, 0)]$, which has unique 1D minimizer $\theta^\star = \log(1/(2\alpha))$, second derivative $f''(\theta^\star) = p(\theta^\star)$, and mean-translation variance bound minimized at shift $\mu^\star = \theta^\star + \log(6)/3$ giving $6^{1/3}$.
   - *Compiled counterexample*: `laplace_typo_obj_no_minimizer_counterexample` (`TranslationMixtureIS.lean`) proves that the printed 1D objective $\theta \mapsto \mathbb{E}[\alpha X + \max(X - \theta, 0)]$ is strictly decreasing and has no minimizer.
   - *Compiled repair*: `eqe_unique_minimizer_hessian_and_nominal_var` and `eqe_meanTrans_var_bound_and_min` (`TranslationMixtureIS.lean`) establish for the corrected 1D objective the unique minimizer $\theta^\star = \log(1/(2\alpha))$, second derivative $p(\theta^\star)$, and the mean-translation variance bound minimized at shift $\theta^\star + \log(6)/3$ with value $6^{1/3}$.

4. **Section 5.1, Proof of Theorem 5.2 — Unrooted $2 H_M^2$ vs. $2 H_M$ gradient norm bound.**
   - *Printed intermediate step*: $\|\nabla_\mu v(\theta, \mu) - \nabla_\mu v(\theta^\star, \mu)\|_2 \le 2 H_M^2$ deduced from Assumption 4.1(iii.2) ($\mathbb{E}_{\mathbb{P}_0}[\|H(\theta, \mu, X)\|_2^2] \le H_M^2$).
   - *Diagnosis*: By Jensen's inequality / Cauchy–Schwarz, $\|\nabla_\mu v(\theta, \mu)\|_2 \le (\mathbb{E}[\|H(\theta, \mu, X)\|_2^2])^{1/2} \le H_M$, so the triangle inequality yields the homogeneous linear bound $2 H_M$, whereas $2 H_M^2$ fails whenever $0 < H_M < 1/2$.
   - *Compiled counterexample*: `exists_unrooted_holder_bound_counterexample` (`AlmostSureConvergence.lean`) constructs a problem satisfying `AssumptionSO`, `IsParametricISFamily`, and `AssumptionIS` with $H_M = 1/15000$ where $\|\nabla_\mu v(\theta, \mu) - \nabla_\mu v(\theta^\star, \mu)\|_2 > 2 H_M^2$ at $\mu = \frac{1}{2} e_0$ (with $\mu^\star = 0$).
   - *Compiled repair*: `norm_gradient_isVarObj_le_of_assumptionIS` (`AlmostSureConvergence.lean`) proves the sharp $2 H_M$ bound, and `thm_as_conv` proves Theorem 5.2 verbatim without altering its statement.

5. **Appendix A, Lemma A.4 — Within-row vs. cross-row filtration nesting in Hall–Heyde Corollary 3.1.**
   - *Printed statement*: States a martingale difference array CLT assuming within-row filtration nesting $\mathcal{F}_{n,i} \subseteq \mathcal{F}_{n,i+1}$ and a random conditional variance limit $\eta^2$, omitting Hall–Heyde's cross-row nesting condition $\mathcal{F}_{n,i} \subseteq \mathcal{F}_{n+1,i}$.
   - *Diagnosis*: In Hall & Heyde (1980, Corollary 3.1), when the limiting conditional variance $\eta^2$ is random, cross-row nesting $\mathcal{F}_{n,i} \subseteq \mathcal{F}_{n+1,i}$ is required for convergence to a mixed Gaussian $\mathcal{N}(0, \eta^2)$; within-row nesting alone is insufficient and permits asymmetric non-mixed-Gaussian limits. In the paper's sole application (Lemma D.2, where $\mathcal{F}_{n,i} := \mathcal{F}_i$), $\eta^2 = t^\top \Sigma^\star t$ is deterministic and cross-row nesting holds trivially.
   - *Compiled counterexample*: `exists_non_row_nested_martingale_array_counterexample` (`MartingaleArrayCLT.lean`) constructs an explicit martingale difference array satisfying within-row nesting, conditional centering, conditional Lindeberg, and $\sum_i \mathbb{E}[Z_{n,i}^2 \mid \mathcal{F}_{n,i-1}] \to \eta^2$ with random $\eta^2 = 1 + \mathbf{1}_{\{\omega_0 > 0\}}$, whose row sums converge to the asymmetric limit $\omega_0 + \mathbf{1}_{\{\omega_0 > 0\}}\omega_1$.
   - *Compiled repair*: `martingale_array_clt_deterministic` (`MartingaleArrayCLT.lean`) proves the martingale difference array CLT for deterministic asymptotic variance $\eta^2 \ge 0$, which suffices for Lemma D.2 and all downstream theorems.

6. **Appendix A.1, Lemma A.7 — Symmetric-only $Q^\dagger S Q^\dagger$ covariance without symmetry of $H$.**
   - *Printed statement*: Assumes $(x - x^\star)^\top H(x - x^\star) \ge \lambda \|x - x^\star\|_2^2$ on $L$ without requiring $H = H^\top$, yet writes asymptotic covariance $Q^\dagger S Q^\dagger$ where $Q = \mathrm{P}_L H \mathrm{P}_L$.
   - *Diagnosis*: When $H$ is coercive on $L$ ($L = \mathbb{R}^2$) but non-symmetric, $Q^\dagger S Q^\dagger$ need not even be symmetric or positive semidefinite; the general Polyak–Juditsky / Duchi–Ruan covariance is $Q^\dagger S (Q^\dagger)^\top$, which simplifies to $Q^\dagger S Q^\dagger$ when $H = H^\top$ (as holds for all Hessians $\nabla^2 f(\theta^\star)$ and $\nabla_{\mu\mu}^2 v(\theta^\star, \mu^\star)$ in Section 5.3).
   - *Compiled counterexample*: `exists_nonsymmetric_coercive_not_posSemidef` (`SubspaceCLT.lean`) exhibits a coercive $2 \times 2$ matrix $H$ with $S = \mathrm{diag}(1, 0)$ for which $(H^\dagger S H^\dagger)^\top \ne H^\dagger S H^\dagger$ and $\neg (H^\dagger S H^\dagger).\mathrm{PosSemidef}$.
   - *Compiled repair*: `duchi_subspace_clt_general` (`SubspaceCLT.lean`) proves the general covariance $Q^\dagger S (Q^\dagger)^\top$ without symmetry of $H$, and `duchi_subspace_clt` / `duchi_subspace_clt_iterates` specialize to $Q^\dagger S Q^\dagger$ under `hH_symm : H.IsSymm`.

7. **Appendix D, Proof of Lemma D.1 — Divergent harmonic-root series in intermediate telescopic bound.**
   - *Printed proof step*: Claims $\sum_{k=1}^\infty \frac{1}{\alpha_{k+1}\sqrt{k}} < \infty$ for $\alpha_n = \alpha / n^\gamma$ with $\gamma \in (1/2, 1)$ after rearranging the single-step Lyapunov recursion.
   - *Diagnosis*: Since $\frac{1}{\alpha_{k+1}\sqrt{k}} = \frac{(k+1)^\gamma}{\alpha\sqrt{k}} \asymp k^{\gamma - 1/2} \to +\infty$ for $\gamma > 1/2$, the series diverges to $+\infty$. Nevertheless, the statement of Lemma D.1—namely $n^{-1/2} \sum_{k < n} (\|\theta_k - \theta^\star\|_2^2 + \|\mu_k - \mu^\star\|_2^2) \xrightarrow{\mathrm{a.s.}} 0$—holds verbatim: restricting to adapted stopped active-face events (Proposition 5.5), Chung's $O(n^{-\gamma})$ expectation decay rate combines with Borel–Cantelli and Kronecker's lemma to yield the claimed almost-sure decay without using the divergent series.
   - *Compiled counterexample*: `not_summable_inv_ndaStepSize_mul_sqrt` (`MartingalePreliminaries.lean`) proves $\neg\,\mathrm{Summable}\,(fun\;k \mapsto (\alpha_{k+1}\sqrt{k})^{-1})$ for all $\alpha > 0$ and $\gamma > 1/2$.
   - *Compiled repair*: `lemma_assump_conv_CLT` (`SquaredErrorDecayCLT.lean`) proves the exact statement of Lemma D.1 at full generality without adding any extra hypotheses.

## Source & Attribution

- **Title**: *Stochastic Optimization with Optimal Importance Sampling*
- **Author(s)**: Liviu Aolaritei, Bart P. G. Van Parys, Henry Lam, Michael I. Jordan
- **Copyright**: Copyright © 2026 Liviu Aolaritei, Bart P. G. Van Parys, Henry Lam, Michael I. Jordan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.03560 (`arXiv:2504.03560v3`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper studies constrained stochastic optimization $\min_{\theta \in \Theta} \{ f(\theta) := \mathbb{E}_{X \sim \mathbb{P}_0}[F(\theta, X)] \}$ over a polyhedron $\Theta = \{ \theta \in \mathbb{R}^s : A \theta \le b \}$ coupled with online importance sampling over a parametric dominating family $\{ \mathbb{P}_{\mu} \}_{\mu \in \mathcal{M}}$ constrained to $\mathcal{M} = \{ \mu \in \mathbb{R}^m : C \mu \le d \}$. Minimizing the trace of the optimal Polyak–Ruppert / Nesterov Dual Averaging (NDA) asymptotic covariance $\mathrm{tr}(Q^\dagger \mathrm{Var}_{\mathbb{P}_\mu}[G_\mu(\theta^\star, X)] Q^\dagger)$ motivates minimizing the convex variance surrogate
$$v(\theta, \mu) := \mathbb{E}_{X \sim \mathbb{P}_0}\bigl[\|\mathrm{P}_{A_a^\theta} G(\theta, X)\|_2^2 \, \ell(X, \mu)\bigr]$$
jointly with $f(\theta)$ via a single-timescale coupled Nesterov Dual Averaging scheme (Algorithm 1, plus secondary importance sampling in Section 4.1). Under polyhedral regularity, strict complementarity, and martingale difference conditions, the formalization proves:

1. **Almost-sure convergence (Theorem 5.2)**: $(\theta_n, \mu_n) \to (\theta^\star, \mu^\star)$ and $(\bar{\theta}_n, \bar{\mu}_n) \to (\theta^\star, \mu^\star)$ almost surely without two-timescale step-size separation ($\alpha_n = \alpha / n^\gamma$, $\gamma \in (1/2, 1)$).
2. **Finite-time active-set identification (Proposition 5.5)**: almost surely there exists a random $N < \infty$ such that for all $n \ge N$, the active and strictly inactive constraint sets at $(\theta_n, \mu_n)$ coincide with those at $(\theta^\star, \mu^\star)$.
3. **Asymptotic optimality I & II (Theorem 5.9 & Corollary 5.10)**: $\sqrt{n}((\bar{\theta}_n, \bar{\mu}_n) - (\theta^\star, \mu^\star))$ converges in distribution to a block-diagonal centered Gaussian $\mathcal{N}(0, \mathrm{diag}(\Sigma_G^\star, \Sigma_H^\star))$ matching the oracle constrained Cramer–Rao / Duchi–Ruan covariance at $\mathbb{P}_{\mu^\star}$, and $\sqrt{n}\,\mathrm{P}_{A_a^\star}\nabla f(\bar{\theta}_n) \xrightarrow{d} \mathcal{N}(0, \mathrm{Var}_{\mathbb{P}_{\mu^\star}}[\mathrm{P}_{A_a^\star} G_{\mu^\star}(\theta^\star, X)])$ achieves minimal asymptotic covariance trace across $\mu \in \mathcal{M}$.
4. **Joint non-vacuity (`exists_joint_coupled_nda_instance`)**: an explicit probability space `(BoxOmega, boxFiltration, boxMeasure)` built via `Measure.infinitePi` and an asymmetric 3-atom exponential-tilting box problem (`s = 2, m = 1, r = 1, p = 4, q = 2`) simultaneously witness all eight assumption structures, non-trivial active/inactive faces, strict variance reduction over nominal sampling, and all main convergence/CLT theorems.

Minor formula/statement discrepancies in `main.tex` discovered during formalization are documented with compiled counterexample and repaired theorems in `## Formalization Notes` above.

## TeX-to-Lean Correspondence

| Paper Item | Paper Reference | Lean Declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| Polyhedron, active/inactive sets, nullspace projector | Sec. 2, Problem (SO), Sec. 2.2 | `polyhedron`, `activeFinset`, `activeProjector` | `PolyhedralOptimality.lean` |
| Assumption 2.1 (Stochastic Optimization) | Sec. 2, Assumption 2.1 | `AssumptionSO` | `PolyhedralOptimality.lean` |
| Fact 2.2 (Polyhedral KKT & nullspace stationarity) | Sec. 2.2, Eqs. (6)–(7) | `isMinOn_polyhedron_iff_exists_kkt`, `fact_optimality_conditions` | `PolyhedralOptimality.lean` |
| RM-SA, PR-SA, and Nesterov Dual Averaging (NDA) | Eqs. (2), (3), (9) | `rmSAIter`, `prSAIter`, `ndaIter` | `PolyhedralOptimality.lean` |
| NDA = PR-SA when $A = 0, b \ge 0$ | Eq. (9) | `ndaIter_univ_eq_prSAIter` | `PolyhedralOptimality.lean` |
| Lemma 2.4 (Projected gradient CLT) | Sec. 2.2, Eq. (10) | `projected_gradient_clt`, `AssumptionSO.projected_gradient_clt` | `PolyhedralOptimality.lean` |
| Oracle minimum-trace IS distribution | Sec. 3, Eq. (14) | `oracleISMeasure_unsquared_isMin_trace`, `exists_squaredNorm_oracleIS_not_optimal_counterexample` | `ImportanceSampling.lean` |
| Parametric IS family & Assumption 3.1 (IS Class) | Sec. 3, Assumption 3.1 | `IsParametricISFamily`, `AssumptionISClass` | `ImportanceSampling.lean` |
| Lemma 3.2 (Exponential tilting satisfies Assumption 3.1) | Sec. 3.1, Eq. (15) | `isParametricISFamily_expTilt`, `expTilt_assumptionISClass` | `ImportanceSampling.lean` |
| Example 3.3 (Normal quantile estimation via tilting) | Sec. 3.1, Example 3.3 | `nqe_tilted_second_moment_and_var_le`, `nqe_tilted_asymptotic_var_gt_half_counterexample` | `ImportanceSampling.lean` |
| Lemma 3.4 (Mean translation satisfies Assumption 3.1) | Sec. 3.2, Eq. (16) | `meanTrans_assumptionISClass`, `hasGradientAt_meanTransRatio`, `gradient_meanTransRatio` | `TranslationMixtureIS.lean` |
| Example 3.5 (Laplace quantile estimation via translation) | Sec. 3.2, Example 3.5 | `eqe_unique_minimizer_hessian_and_nominal_var`, `eqe_meanTrans_var_bound_and_min`, `laplace_typo_obj_no_minimizer_counterexample` | `TranslationMixtureIS.lean` |
| Lemma 3.6 (Mixture models satisfy Assumption 3.1) | Sec. 3.3, Eq. (17) | `mixture_assumptionISClass_probSimplex`, `mixture_assumptionISClass_posOrthant` | `TranslationMixtureIS.lean` |
| Variance surrogate $v(\theta, \mu)$ & trace identity at $\theta^\star$ | Sec. 4 | `isVarObj`, `isVarStochGrad`, `projISVarTrace_eq_isVarObj_at_opt` | `AdaptiveVarianceObj.lean` |
| Assumption 4.1 (Importance Sampling II) | Sec. 4, Assumption 4.1 | `AssumptionIS` | `AdaptiveVarianceObj.lean` |
| Lemma 4.2 (Convexity and differentiability of $v$) | Sec. 4, Lemma 4.2 | `convexOn_and_hasGradientAt_isVarObj`, `gradient_isVarObj` | `AdaptiveVarianceObj.lean` |
| Algorithm 1 (Coupled single-timescale NDA) | Sec. 4 | `coupledNDATheta`, `coupledNDAMu`, `coupledNDA_eq_prod_ndaStep` | `CoupledDualAveraging.lean` |
| Adaptive filtration & conditional moment/uncorrelatedness laws | Sec. 4 | `IsAdaptiveISSampling`, `condExp_coupledGSeq`, `condExp_cross_coupledNoise_eq_zero` | `AdaptiveSamplingLaw.lean` |
| Secondary IS estimator & extended coupled NDA | Sec. 4.1 | `secondaryISStochGrad`, `integral_secondaryISStochGrad_eq_gradient_isVarObj`, `extCoupledNDA_eq_coupledNDA_of_one` | `SecondaryIS.lean` |
| Assumption 5.1 (Regularity assumptions I) | Sec. 5.1, Assumption 5.1 | `AssumptionRegI` | `MoreauConjugateBounds.lean` |
| Theorem 5.2 (Almost sure convergence) | Sec. 5.1, Theorem 5.2 | `thm_as_conv` | `AlmostSureConvergence.lean` |
| Remark 5.3 (No time-scale separation via active face) | Sec. 5.1, Remark 5.3 | `remark_no_timescale_separation` | `AlmostSureConvergence.lean` |
| Assumption 5.4 (Regularity assumptions II) | Sec. 5.2, Assumption 5.4 | `AssumptionRegII` | `ActiveSetIdentification.lean` |
| Proposition 5.5 (Finite-time active-set identification) | Sec. 5.2, Proposition 5.5 | `prop_fin_time_ident` | `ActiveSetIdentification.lean` |
| Assumption 5.6 (Regularity assumptions III) | Sec. 5.3, Assumption 5.6 | `AssumptionRegIII` | `NoiseArrayCLT.lean` |
| Assumption 5.7 (Regularity assumptions IV) | Sec. 5.3, Assumption 5.7 | `AssumptionRegIV` | `NoiseArrayCLT.lean` |
| Remark 5.8 (Block decomposition of conditional covariance) | Sec. 5.3, Remark 5.8 | `assumptionRegIV_condVar_iff_decoupled` | `NoiseArrayCLT.lean` |
| Theorem 5.9 (Asymptotic optimality I: joint & marginal CLT) | Sec. 5.3, Theorem 5.9 | `thm_asymp_norm` | `AsymptoticNormality.lean` |
| Corollary 5.10 (Asymptotic optimality II: projected gradient CLT) | Sec. 5.3, Corollary 5.10 | `cor_asymp_norm` | `AsymptoticNormality.lean` |
| Lemma A.1 (Robbins–Siegmund almost-sure supermartingale convergence) | App. A, Lemma A.1 | `robbins_siegmund_ae_tendsto` | `MartingalePreliminaries.lean` |
| Lemma A.2 (Duchi–Ruan deterministic active-face identification) | App. A, Lemma A.2 | `duchi_active_constraint_identification` | `MartingalePreliminaries.lean` |
| Lemma A.3 (Kronecker weighted martingale SLLN) | App. A, Lemma A.3 | `martingale_inv_smul_ae_tendsto_zero` | `MartingalePreliminaries.lean` |
| Lemma A.4 (Martingale difference array CLT) | App. A, Lemma A.4 | `martingale_array_clt_deterministic`, `exists_non_row_nested_martingale_array_counterexample` | `MartingaleArrayCLT.lean` |
| Assumptions A.5 & A.6 (Generic subspace CLT I & II) | App. A.1 | `AssumptionGenericCLTI`, `AssumptionGenericCLTII` | `SubspaceProjectionBounds.lean` |
| Lemma A.7 (Subspace Polyak–Ruppert / Duchi–Ruan CLT) | App. A.1, Lemma A.7 | `duchi_subspace_clt`, `duchi_subspace_clt_general`, `duchi_subspace_clt_iterates` | `SubspaceCLT.lean` |
| Lemma B.1 ($\theta_n \to \theta^\star$, summability & $\theta^\star$-face identification) | App. B, Lemma B.1 | `lemma_as_conv_theta`, `coupledNDATheta_lemma_as_conv_theta` | `MoreauConjugateBounds.lean` |
| Lemma B.2 (Weighted martingale noise convergence for $\mu_n$) | App. B, Lemma B.2 | `lemma_noise_convergence` | `AlmostSureConvergence.lean` |
| Lemma B.3 (Cross-coupling gradient error bound) | App. B, Lemma B.3 | `lemma_gradients_error_bound` | `AlmostSureConvergence.lean` |
| Lemma C.1 (Clock-averaged stochastic gradient convergence) | App. C, Lemma C.1 | `lemma_conv_gradients` | `ActiveSetIdentification.lean` |
| Lemma D.1 ($n^{-1/2} \sum (\|\theta_k - \theta^\star\|^2 + \|\mu_k - \mu^\star\|^2) \to 0$ a.s.) | App. D, Lemma D.1 | `lemma_assump_conv_CLT` | `SquaredErrorDecayCLT.lean` |
| Lemma D.2 (Martingale array CLT for joint noise $\xi_k$) | App. D, Lemma D.2 | `lemma_CLT_gradient_error` | `NoiseArrayCLT.lean` |
| Joint non-vacuity witness across all assumptions & main theorems | Secs. 2–5 | `tiltedBox_deterministic_assumptions`, `exists_joint_coupled_nda_instance` | `TiltedBoxModel.lean`, `TiltedBoxInstance.lean` |

## Module Structure

- `Papers/arxiv_2504_03560.lean`: Root umbrella module re-exporting all 19 leaf modules.
- `Papers/arxiv_2504_03560/PolyhedralOptimality.lean`: Polyhedral geometry, `AssumptionSO`, Fact 2.2 (Farkas/KKT equivalence), RM-SA/PR-SA/NDA definitions, and Lemma 2.4 (`projected_gradient_clt`).
- `Papers/arxiv_2504_03560/ImportanceSampling.lean`: Radon–Nikodym and parametric importance sampling, Eq. (14) oracle IS optimality & squared-norm counterexample, Lemma 3.2 (exponential tilting), and Example 3.3 (normal quantile estimation).
- `Papers/arxiv_2504_03560/TranslationMixtureIS.lean`: Lemma 3.4 (mean translation), Example 3.5 (Laplace quantile estimation), and Lemma 3.6 (convex mixture models).
- `Papers/arxiv_2504_03560/AdaptiveVarianceObj.lean`: Projected variance surrogate $v(\theta, \mu)$, trace identity at $\theta^\star$, `AssumptionIS`, and Lemma 4.2 (`convexOn_and_hasGradientAt_isVarObj`).
- `Papers/arxiv_2504_03560/CoupledDualAveraging.lean`: Joint product geometry on $\mathbb{R}^{s+m}$, Algorithm 1 (`coupledNDATheta`, `coupledNDAMu`), and adaptedness (`stronglyMeasurable_coupledNDA`).
- `Papers/arxiv_2504_03560/AdaptiveSamplingLaw.lean`: Kernel-based adaptive IS sampling (`IsAdaptiveISSampling`), conditional unbiasedness, conditional second-moment bounds, and conditional uncorrelatedness of primal and IS noise.
- `Papers/arxiv_2504_03560/SecondaryIS.lean`: Section 4.1 secondary importance sampling (`secondaryISStochGrad`) and extended coupled NDA (`extCoupledNDATheta`, `extCoupledNDAMu`).
- `Papers/arxiv_2504_03560/MartingalePreliminaries.lean`: Step-size schedule $\alpha_n = \alpha / n^\gamma$ and clock $b_n$, Lemma A.1 (Robbins–Siegmund), Lemma A.2 (active-face identification), and Lemma A.3 (weighted martingale SLLN).
- `Papers/arxiv_2504_03560/MartingaleArrayCLT.lean`: Characteristic-function proof of Lemma A.4 (`martingale_array_clt_deterministic`) and non-row-nested filtration counterexample.
- `Papers/arxiv_2504_03560/SubspaceProjectionBounds.lean`: `AssumptionGenericCLTI`/`II`, subspace restriction isometries, Moore–Penrose covariance congruence, and Polyak–Juditsky matrix product Cesàro bounds.
- `Papers/arxiv_2504_03560/SubspaceCLT.lean`: Lemma A.7 (`duchi_subspace_clt`, `duchi_subspace_clt_general`) and non-symmetric coercive Hessian counterexample.
- `Papers/arxiv_2504_03560/MoreauConjugateBounds.lean`: `ndaConj` 1-smoothness, `ndaLyapunov` recursion, `AssumptionRegI`, and Lemma B.1 (`lemma_as_conv_theta`).
- `Papers/arxiv_2504_03560/AlmostSureConvergence.lean`: Sharp $2 H_M$ Lipschitz/boundedness estimates, unrooted $2 H_M^2$ counterexample, Lemma B.2, Lemma B.3, Remark 5.3, and Theorem 5.2 (`thm_as_conv`).
- `Papers/arxiv_2504_03560/ActiveSetIdentification.lean`: `AssumptionRegII`, Lemma C.1 (`lemma_conv_gradients`), and Proposition 5.5 (`prop_fin_time_ident`).
- `Papers/arxiv_2504_03560/NoiseArrayCLT.lean`: Block-diagonal Gaussian marginals, `AssumptionRegIII`, `AssumptionRegIV`, Remark 5.8 (`assumptionRegIV_condVar_iff_decoupled`), and Lemma D.2 (`lemma_CLT_gradient_error`).
- `Papers/arxiv_2504_03560/SquaredErrorDecayCLT.lean`: Active-face projected dual-averaging step and complete Chung's rate + Borel–Cantelli + Kronecker proof of Lemma D.1 (`lemma_assump_conv_CLT`).
- `Papers/arxiv_2504_03560/AsymptoticNormality.lean`: Theorem 5.9 (`thm_asymp_norm`) and Corollary 5.10 (`cor_asymp_norm`).
- `Papers/arxiv_2504_03560/TiltedBoxModel.lean`: Explicit 3-atom exponential-tilting box model and deterministic verification of `AssumptionSO`, `IsParametricISFamily`, `AssumptionIS`, `AssumptionRegI`–`III`, and strict variance reduction.
- `Papers/arxiv_2504_03560/TiltedBoxInstance.lean`: Canonical `Measure.infinitePi` probability space, verification of `IsAdaptiveISSampling` and `AssumptionRegIV`, and master joint non-vacuity witness `exists_joint_coupled_nda_instance`.
