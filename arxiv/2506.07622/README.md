# Set-Valued Regression and Cautious Suboptimization: From Noisy Data to Optimality (`arXiv:2506.07622v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Jaap Eising and Jorge Cortés**, *"Set-valued regression and cautious
suboptimization: From noisy data to optimality"*, `arXiv:2506.07622v1`
(https://arxiv.org/abs/2506.07622).

## Formalization Notes

Jaap Eising and Jorge Cortés, *Set-valued regression and cautious suboptimization: From noisy data
to optimality*, `arXiv:2506.07622v1` (https://arxiv.org/abs/2506.07622).

None.

## Source & Attribution

- **Title**: *Set-valued regression and cautious suboptimization: From noisy data to optimality*
- **Author(s)**: Jaap Eising, Jorge Cortes
- **Copyright**: Copyright © 2025 Jaap Eising, Jorge Cortes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.07622 (`arXiv:2506.07622v1`, formalized version `arXiv:2506.07622v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, corollaries, remarks, and analytical simulation properties in
Sections II–V of `arXiv:2506.07622v1` are formalized inside `namespace Papers.arxiv_2506_07622`
and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
external `megatheorem` axioms and zero conditional conjecture hypotheses.

Numerical floating-point sample realizations and plotted trajectories in Section V (the rounded
least-squares table at a single random draw and the empirical curves in Figures 1–3) are
accompanied by exact symbolic theorems on the paper's benchmark `(simBasis, simStencil,
simNoiseMatrix, simTrueParam, simInitPoint)`: uniform full row rank (`det = 4`), interior stencil
containment `0 ∈ interior (conv F)`, strict convexity over the initial consistent parameter set,
expected parameter/uncertainty/optimality-gap convergence under i.i.d. uniform noise
(`sim_stochastic_convergence`, corresponding to Figures 1–2), and suboptimal limit with persistent
positive uncertainty under constant adversarial noise (`sim_adversarial_noise_nonconvergence`,
corresponding to Figure 3).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2506_07622.lean` | Top-level umbrella exporting all modules for `arXiv:2506.07622v1`. |
| `Papers/arxiv_2506_07622/SetValuedRegression.lean` | Section II & Sections III-A/III-B: linearly parameterized functions `paramFun`, quadratic sets `quadSet`, noise model `IsNoiseMatrix` (Assumption II.1), `consistentParams` and `regressionMatrix`, excitation rank criterion (Remark II.2), least-squares estimator `lseParam` / `phiLSE` (Remark II.3), cautious suboptimization `IsInformativeForSubopt` (Problem 1), closed-form worst-case envelopes `phiUpper_consistentParams` / `phiLower_consistentParams` (Theorem III.1), gradients `gradient_phiUpper_consistentParams` / `gradient_phiLower_consistentParams` (Corollary III.2), and closed-form `uncertainty_consistentParams` / `phiUpper_consistentParams_add_mul_uncertainty` (Lemma III.3). |
| `Papers/arxiv_2506_07622/Convexity.lean` | Section III-C: S-procedure characterization of elementwise positivity `quadSet_subset_nonneg_iff` and `consistentParams_subset_nonneg_iff` (Lemma III.4), convexity and strict convexity of `paramFun` and `phiUpper` (Corollary III.5), and convexity of `uncertainty` (Corollary III.6), together with concrete quadratic regression benchmarks. |
| `Papers/arxiv_2506_07622/OnlineOptimization.lean` | Section IV (deterministic) & Section V: local measurement matrices `localFeatureMatrix`, local search sets `localSearchSet`, `smallestSingularValue`, online cautious optimization runs `IsOnlineOptimizationRun` and canonical `onlineTrajectory`, online gradient descent `online_gradient_descent` (Theorem IV.1), stopping criteria and global optimality `stopping_criterion_of_isCompact` / `global_min_of_uncertainty_eq_zero_of_mem_interior` (Lemma IV.2), and Section V simulation setup + Figure 3 constant-noise non-convergence `sim_adversarial_noise_nonconvergence`. |
| `Papers/arxiv_2506_07622/EllipsoidMeasure.lean` | Ellipsoidal noise geometry and uniform conditional probability `volume[\|quadSet P]`: affine normalization to the Euclidean unit ball, strict overlap contraction `quadSetOverlapRatio_lt_one`, single-step consistency bound `prob_mem_consistentParams_le_quadSetOverlapRatio`, support function `supportFun`, ball-averaged `meanWidth`, deterministic radius bound `norm_sub_le_paramRadiusBound`, and one-step SVD directional contraction `exists_good_event_meanWidth_drop`. |
| `Papers/arxiv_2506_07622/HistoryRegularity.lean` | Automatic basis continuity `continuous_basis_of_schurComp_pos`, degenerate-noise collapse `uncertainty_cumConsistentParams_eq_zero_of_schurComp_nonpos`, and joint continuity of online trajectories, `phiUpper`, `phiLower`, `uncertainty`, and `meanWidth` over open noise histories `openHistorySet`. |
| `Papers/arxiv_2506_07622/TrajectoryConcentration.lean` | Finite-prefix product probability laws, adaptive multi-step consistency tail bounds `prob_mem_cumConsistentParams_le_pow` / `prob_mem_cumConsistentParams_tendsto_zero`, convergence in probability of ball containment `prob_cumConsistentParams_subset_closedBall_tendsto_one`, and almost-sure parameter collapse `ae_iInter_cumConsistentParams_eq_singleton`. |
| `Papers/arxiv_2506_07622/StochasticConvergence.lean` | Section IV (stochastic) & Section V: pathwise and expected uncertainty monotonicity, expected uncertainty convergence `uncertainty_under_repeated_measurements` (Theorem IV.3), expected compact-set optimality-gap convergence `tendsto_integral_optimalityGap_zero`, canonical infinite product law `uniformNoiseMeasure` / `uniformNoiseProcess`, joint non-vacuity benchmark `exists_global_stochastic_convergence_benchmark`, and Section V stochastic convergence `sim_stochastic_convergence`. |
