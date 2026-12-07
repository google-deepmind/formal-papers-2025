# A Robust $\widetilde{\mathcal{O}}(1/\sqrt{T})$ Rate for Unprojected TD Learning with Linear Function Approximation

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Robust $\widetilde{\mathcal{O}}(1/\sqrt{T})$ Rate for Unprojected TD Learning with Linear Function Approximation*
- **Author(s)**: Wei-Cheng Lee, Francesco Orabona
- **Copyright**: Copyright © 2026 Wei-Cheng Lee, Francesco Orabona (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.01052 (`arXiv:2506.01052v3`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Formalized Scope

This directory formalizes the mathematical definitions, lemmas, propositions, theorems, and corollaries of Wei-Cheng Lee and Francesco Orabona (`arXiv:2506.01052v3`, `arxiv.tex`, superseding earlier preprint revisions) for projection-free $\mathrm{TD}(0)$ with linear function approximation under Markovian sampling and without strong convexity assumptions.

- **Scope & exclusions**: Sections 1, 2, 6, Appendix A (literature quotes), Appendix B (stepsize input discussion), and Appendix J (`\label{sec:doubling_trick}`, prose doubling-trick discussion) contain narrative context without formal theorem statements; Appendix H (`\label{sec:exp}`, Figures 1–2) describes empirical numerical experiments and plots, which are out of scope.
- **Expectation operator in Corollary 4.3**: Corollary 4.3 (`arxiv.tex:479`) writes $f(\bar{\theta}_T) - f(\theta^*)$ on the left-hand side without $\mathbb{E}[\cdot]$, whereas the abstract (`arxiv.tex:221`) and proof (`arxiv.tex:869, 915`) establish the expectation bound $\mathbb{E}[f(\bar{\theta}_T) - f(\theta^*)]$; see [Formalization Notes](#formalization-notes) and `Witnesses.lean`.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2506_01052.lean` | Top-level export module importing `MainResults` and `Witnesses`. |
| `Papers/arxiv_2506_01052/Defs.lean` | Discounted MDPs, stationary policies, induced Markov chains, Bellman operator, policy value $V^\mu$, mixing time $\tau(\varepsilon)$, $L^2(\pi)$ and Dirichlet seminorms, linear features, projected Bellman fixed point $\theta^*$, TD(0) semi-gradient, potential $f(\theta)$, stepsizes $\eta_t$, iterates $\theta_t$, weighted average $\bar{\theta}_T$, $\rho_c$, and burn-in predicate. |
| `Papers/arxiv_2506_01052/BasicProperties.lean` | Geometric mixing for ergodic chains (`thm:markov_chain_mixing_0`), total-variation bridge to `MeasureTheory.tvDist`, Bellman fixed point characterization of $V^\mu$, gradient splitting (`lem:gradient_splitting`), semi-gradient bounds (`lem:gradient_bound`, `lem:2lipschitz`), drift Lipschitz bound (`lem:lipschitz_TD`), potential convexity, and mixing-time bound (Appendix I, `sec:mixing_discussion`). |
| `Papers/arxiv_2506_01052/TechnicalLemmas.lean` | Harmonic-logarithmic sum inequalities (Appendix E, Lemmas E.1–E.3), horizon burn-in bound (`lem:large_T`, Lemma E.4), stepsize sum lower bounds ($2(\sqrt{T+1}-1)$), and monotonicity, limit, fixed-point, and asymptotic divergence rate $\mathcal{O}(1/(c-c_0))$ of $\rho_c$ (Theorem 4.2, Appendix G). |
| `Papers/arxiv_2506_01052/Curvature.lean` | Hessian identity $\nabla^2 f(\theta) = 2\Phi^\top[(1-\gamma)D + \gamma L]\Phi$, arbitrarily small minimum-eigenvalue construction, feature covariance $\Phi^\top D \Phi$ positive definiteness, `lem:eigenvalue`, and §4.1 2-state comparison chain and feature matrix ($\omega = \varepsilon^2$). |
| `Papers/arxiv_2506_01052/MarkovTrajectory.lean` | Finite-horizon Markov chain trajectory law (`TauCeti.Probability.markovChainLaw`), `policyValue` trajectory expectations, conditional expectations, factor-2 delayed mixing coupling (`lem:go_back`, Appendix D), conditional scalar bias Lipschitz bound (`lem:lipschitz_TD`, Appendix D), and martingale orthogonality. |
| `Papers/arxiv_2506_01052/BiasVariance.lean` | Delay horizon $u_t$ bounds (`lem:large_T`, Appendix E) and variance sums $B_{t-1}$ (`lem:variance`, Appendix F). |
| `Papers/arxiv_2506_01052/BiasBound.lean` | Delayed-drift and gradient-bias sum bounds (`lem:bias`, Appendix F, both induction-ready `min t (u_t + 1)` and literal `u_t + 1` forms). |
| `Papers/arxiv_2506_01052/CrossTerms.lean` | AM–GM cross-term second-moment bounds (`lem:cross_terms`, Appendix E), trajectory integrability, and scaling helpers. |
| `Papers/arxiv_2506_01052/BiasEvaluation.lean` | Quantitative evaluation of the bias and variance sums under inductive iterate second-moment bounds (Appendix G, `thm:bounded_iterates_formal`). |
| `Papers/arxiv_2506_01052/MainResults.lean` | Bounded iterates (`thm:stability`, `thm:bounded_iterates_formal`), bias and squared-sum control, and expectation convergence rates (`cor:rate`) with both sharp constant and $\rho_c^2$ bounds. |
| `Papers/arxiv_2506_01052/Witnesses.lean` | Non-degenerate joint satisfiability witnesses for projection-free TD(0) (`exists_valid_projectionFreeTD_instance`) and the §4.1 comparison example (`exists_valid_comparison_instance`), plus the pointwise counterexample `cor_rate_pointwise_counterexample` for `cor:rate`. |

## Source Correspondence (`arXiv:2506.01052v3`)

| Source item | Location | Lean declaration(s) |
| :--- | :--- | :--- |
| MDP, induced chain, $\bar{r}$, $V^\mu$, Bellman operator $T^\mu$ | `arxiv.tex:309–332` | `DiscountedMDP`, `IsValidMDP`, `StationaryPolicy`, `IsValidPolicy`, `inducedMatrix`, `inducedReward`, `IsRewardBounded`, `expectedStepReward`, `policyValue`, `bellmanOp` (`Defs.lean`), `bellmanOp_policyValue_eq` (`BasicProperties.lean`), `policyValue_eq_tsum_integral`, `policyValue_eq_integral_tsum` (`MarkovTrajectory.lean`) |
| Ergodic Markov chain assumption (Assumption 1) | `arxiv.tex:334–336` | `IsErgodicChain` (`Defs.lean`) |
| Geometric TV mixing (Theorem 3.3) & mixing time $\tau(\varepsilon)$ | `arxiv.tex:338–347` | `mixingTime` (`Defs.lean`), `exists_ergodic_geometric_mixing`, `half_tvDist_toMeasure_eq` (`BasicProperties.lean`) |
| Independent bounded features (Assumption 2), $g(\theta, z)$, $\bar{g}$, $D$/Dirichlet norms | `arxiv.tex:349–413` | `featureMatrix`, `linearValue`, `HasIndependentFeatures`, `tdSemiGrad`, `stationarySemiGrad`, `IsProjectedBellmanFixedPoint`, `dInner`, `dNormSq`, `dirichletNormSq` (`Defs.lean`), `existsUnique_projectedBellmanFixedPoint` (`BasicProperties.lean`) |
| Projection-free TD(0) algorithm (Algorithm 1) | `arxiv.tex:416–437` | `tdStepsize`, `tdIterate`, `tdAvgIterate` (`Defs.lean`) |
| Liu–Olshevsky potential $f$ & gradient splitting | `arxiv.tex:449–465` | `tdPotential` (`Defs.lean`), `tdPotential_nonneg`, `tdPotential_self`, `tdPotential_convex`, `gradient_splitting` (`BasicProperties.lean`) |
| Iterate boundedness & $\rho_c$ asymptotics (Theorem 4.2 & Appendix G Prop.) | `arxiv.tex:467–476, 1565–1676` | `rhoConst`, `IsValidHorizon` (`Defs.lean`), `rhoConst_gt_two_and_fixedPoint`, `strictAntiOn_rhoConst`, `tendsto_rhoConst_atTop`, `tendsto_rhoConst_nhdsGT`, `rhoConst_isBigO_inv_sub` (`TechnicalLemmas.lean`), `two_mul_integral_biasSum_le_of_iter`, `varianceBoundSeq_le_of_iter` (`BiasEvaluation.lean`), `integral_tdIterate_sq_le`, `integral_biasSum_bounded_le`, `integral_sq_sums_bounded_le` (`MainResults.lean`) |
| Convergence rate of $\bar{\theta}_T$ in expectation (Corollary 4.3, repaired) | `arxiv.tex:221, 479, 850–874, 900–920` | `integral_tdPotential_tdAvgIterate_le`, `integral_tdPotential_tdAvgIterate_le_rhoSq` (`MainResults.lean`), `sum_tdStepsize_ge_succ` (`TechnicalLemmas.lean`); see `cor_rate_pointwise_counterexample` (`Witnesses.lean`) |
| Two-state small-curvature comparison example (§4.1) | `arxiv.tex:554–574` | `comparisonChain`, `comparisonFeatures`, `isStochasticMatrix_comparisonChain`, `isErgodicChain_comparisonChain`, `isStationaryMeasure_comparisonChain`, `hasIndependentFeatures_comparisonFeatures`, `featureCovMatrix_comparisonFeatures`, `minEigenvalue_featureCovMatrix_comparisonFeatures` (`Curvature.lean`), `exists_valid_comparison_instance` (`Witnesses.lean`) |
| Curvature contraction lemma | `arxiv.tex:597–602` | `featureCovMatrix`, `featureCovMatrix_posDef`, `minEigenvalue_featureCovMatrix_pos`, `stationarySemiGrad_inner_le_neg_omega` (`Curvature.lean`) |
| Semi-gradient norm bound | `arxiv.tex:618–626` | `tdGradBoundSeq` (`Defs.lean`), `norm_tdSemiGrad_le` (`BasicProperties.lean`) |
| Delayed Markovian mixing coupling (Appendix D) | `arxiv.tex:676–683, 987–1192` | `norm_condSemiGrad_pow_sub_stationarySemiGrad_le`, `norm_condExp_tdSemiGrad_sub_stationarySemiGrad_ae_le`, `integral_delayed_bias_inner_le` (`MarkovTrajectory.lean`) |
| Delayed bias Lipschitz bound (Appendix D) | `arxiv.tex:792–800, 1193–1228` | `abs_biasInner_sub_le` (`BasicProperties.lean`), `abs_biasXi_sub_le`, `abs_condExp_biasXi_sub_ae_le` (`MarkovTrajectory.lean`) |
| Harmonic–logarithmic sum lemmas (Appendix E, Lemmas E.1–E.3) | `arxiv.tex:1231–1363` | `sum_inv_log_sq_sqrt_le`, `sum_inv_log_sqrt_le`, `sum_inv_log_sq_mul_le` (`TechnicalLemmas.lean`) |
| Horizon burn-in inequality (Appendix E, Lemma E.4) | `arxiv.tex:1364–1428` | `two_le_of_isValidHorizon`, `rpow_three_halves_delayHorizon_le_log_sq` (`TechnicalLemmas.lean`), `delayHorizon_bounds` (`BiasVariance.lean`) |
| Global Lipschitz TD maps (Appendix E, Lemma E.5) | `arxiv.tex:1431–1438` | `norm_tdSemiGrad_sub_le`, `norm_stationarySemiGrad_sub_le` (`BasicProperties.lean`) |
| Cross-term second-moment bounds (Appendix E, Lemma E.6) | `arxiv.tex:1441–1468` | `integral_tdGradBoundSeq_mul_le`, `integral_distStar_mul_tdGradBoundSeq_le` (`CrossTerms.lean`) |
| Bias sum bound (Appendix F, Lemma F.1) | `arxiv.tex:1492–1540` | `integral_biasSum_le`, `integral_biasSum_le_arxiv` (`BiasBound.lean`) |
| Variance sum bounds (Appendix F, Lemma F.2) | `arxiv.tex:1542–1561` | `varianceBoundSeq`, `integral_martingaleDiff_sq_sum_le`, `integral_biasVec_sq_sum_le`, `integral_stationarySemiGrad_sq_sum_le`, `integral_tdSemiGrad_sq_sum_le` (`BiasVariance.lean`) |
| Mixing-time bound in prior algorithms (Appendix I) | `arxiv.tex:1728–1747` | `mixingTime_le_log_sq_add_one` (`BasicProperties.lean`) |
| Joint non-vacuity & `cor:rate` counterexample | `arxiv.tex:467–479` | `exists_valid_projectionFreeTD_instance`, `cor_rate_pointwise_counterexample`, `exists_valid_comparison_instance` (`Witnesses.lean`) |

## Formalization Notes

### Missing Expectation Operator in Corollary 4.3 (`arxiv.tex:479`, `arXiv:2506.01052v3`)

- **Compiled statement**: Corollary 4.3 (`arxiv.tex:479`) states the convergence rate without an expectation on the left-hand side:
  $$f(\bar{\theta}_T) - f(\theta^*) = \widetilde{\mathcal{O}}\!\left(\frac{c\,\rho_c^2 \max\{r_\infty^2, \phi_\infty^2 \|\theta^*\|^2\}}{\sqrt{T}}\right).$$
- **Source proof vs. literal statement**: Both the abstract (`arxiv.tex:221`) and the proof (`arxiv.tex:869, 915`) establish the bound for the expected suboptimality $\mathbb{E}[f(\bar{\theta}_T) - f(\theta^*)]$, using Jensen/convexity after taking expectations over the Markov trajectory. Pointwise along trajectories that remain in a single state with positive probability, the averaged iterate $\bar{\theta}_T$ misses components of $\theta^*$ supported on unvisited states, so $f(\bar{\theta}_T) - f(\theta^*)$ stays bounded below by a positive constant with nonzero probability for every $T \ge 1$.
- **Formalization & counterexample**: `Papers.arxiv_2506_01052.integral_tdPotential_tdAvgIterate_le` and `Papers.arxiv_2506_01052.integral_tdPotential_tdAvgIterate_le_rhoSq` (`Papers/arxiv_2506_01052/MainResults.lean`) formalize the repaired expectation bound proved in `arxiv.tex:869, 915`. Under all standing hypotheses of Theorem 4.2 and Corollary 4.3 (on a valid 2-state symmetric ergodic MDP with $r_\infty = 1$, $\theta^* = (2, 2) \neq 0$, $C = 2$, $\alpha = 1/2$, $c = 45 > 15 + 18\sqrt{2}$, and valid horizon $T = 1024$), `Papers.arxiv_2506_01052.cor_rate_pointwise_counterexample` (`Papers/arxiv_2506_01052/Witnesses.lean`) proves that $f(\bar{\theta}_T) - f(\theta^*) \ge 1$ along the constant trajectory $s_t \equiv 0$ (so $f(\bar{\theta}_T) - f(\theta^*) \not\to 0$ as $T \to \infty$) and that the event $\{f(\bar{\theta}_T) - f(\theta^*) \ge 1\}$ has strictly positive probability $\ge (1/2)^T > 0$ for every $T \ge 1$.
