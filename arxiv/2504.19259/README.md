# Convergence Properties of Natural Gradient Descent for Minimizing KL Divergence

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2504.19259v2` in `namespace Papers.arxiv_2504_19259`.

## Formalization Notes

The notes below record four statement discrepancies encountered while formalizing the compiled TeX
source of Adwait Datar and Nihat Ay, *"Convergence Properties of Natural Gradient Descent for
Minimizing KL Divergence"* (`arXiv:2504.19259v2`, main file `tmlr.tex`), together with the
corresponding machine-checked counterexamples and adjusted formulations proved in
`namespace Papers.arxiv_2504_19259` under standard Lean axioms.

### 1. Sublevel-Set Convexity in Proposition 1

- **Source location**: Section 3.1, Proposition 1 (`conv_analysis.tex`, lines 4–23), and Appendix C,
  Proof of Proposition 1 (`proofs.tex`, lines 1–30).
- **Note**: Proposition 1 assumes an open neighborhood $U \subset \mathbb{R}^n$ of
  $x_0$, a smooth function $f : U \to \mathbb{R}$ with a unique minimizer $x_* \in U$ satisfying
  $\nabla f(x_*) = 0$ (verified in `proofs.tex:103–104, 130` and `gradient_flow_of_L_star.tex:36` as
  unique global minimization $f(x_*) < f(x)$ for $x \neq x_*$), and positive constants $m, L$ such
  that $m I \preceq \nabla^2 f(x) \preceq L I$ on $S := \{x \in U \mid f(x) \le f(x_0)\}$. In
  `proofs.tex:10–14`, the proof cites Section 2.1 of Nesterov (2018) to conclude
  $2m(f(x) - f(x_*)) \le \lVert \nabla f(x) \rVert^2 \le 2L(f(x) - f(x_*))$ on $S$. Integrating the
  Hessian bounds along segments $[x_*, x]$ requires $S$ to be convex: without convexity of $S$, the
  sublevel set $S$ may be disconnected even on $U = \mathbb{R}^1$, allowing a strict local minimum
  in a second component of $S$ where $\nabla f(x_0) = 0$ and $m I \preceq \nabla^2 f \preceq L I$
  throughout $S$.
- **Counterexample**: `Papers.arxiv_2504_19259.prop1_literal_counterexample`
  (`ContinuousFlow.lean`), using `prop1CounterFun`, $f(s) = s^4 - \frac{301}{50}s^3 + \frac{909}{100}s^2$,
  on $U = \mathbb{R}^1$ with $x_* = 0$, $x_0 = 3$ ($f(x_0) = 27/100$), and stationary gradient-flow
  trajectory $x(t) \equiv 3$, where $\frac{1}{2} I \preceq \nabla^2 f(x) \preceq 45 I$ holds at
  every $x \in S$ while $f(x(t)) - f(0) = 27/100$ does not decay to $0$.
- **Formalization**: `Papers.arxiv_2504_19259.prop_exp_decay_rate_gen` (`ContinuousFlow.lean`) includes
  `Convex ℝ (sublevelOn U f (f x₀))`. Every objective to which Proposition 1 is applied in the paper
  (`lossLqEta`, `lossLqTheta`, `lossLqEtaAffine`, `lossLqThetaAffine`, `lossLStarEta`, and
  `lossLStarTheta` on localized sublevel sets near `phiE p`) satisfies sublevel convexity, so all
  downstream convergence theorems (`theom_conv_analysis`, `thm_optimally_conditioned_coordinates`,
  `thm_conv_analysis_L_star`) hold unconditionally.

### 2. Swapped Congruence Factors in Intermediate Affine Hessian Equations (22)–(23)

- **Source location**: Section 3.2, equations (22)–(23) (`conv_analysis.tex`, lines 110–113), and
  Appendix C, Proof of Theorem 4 (`proofs.tex`, lines 175–176).
- **Note**: Under the affine reparameterization $\theta = A\bar{\theta} + b$ with
  $\bar{\psi}(\bar{\theta}) = \psi(A\bar{\theta} + b)$ and dual mixture coordinate
  $\bar{\eta} = A^\top \eta$, `conv_analysis.tex:101` derives
  $\nabla^2 \bar{\psi}(\bar{\theta}) = A^\top \nabla^2 \psi(\theta) A$. In display equations (22)–(23)
  (`conv_analysis.tex:111–112`), however, the two congruence factors $A^\top (\cdot) A$ and
  $A^{-1} (\cdot) A^{-\top}$ are interchanged: equation (22) writes
  $\nabla^2 \mathcal{L}_q(\bar{\eta}_q) = A^\top \nabla^2 \varphi(\eta_q) A$ instead of
  $A^{-1} \nabla^2 \varphi(\eta_q) A^{-\top}$, and equation (23) writes
  $\nabla^2 \mathcal{L}_q(\bar{\theta}_q) = A^{-1} \nabla^2 \psi(\theta_q) A^{-\top}$ instead of
  $A^\top \nabla^2 \psi(\theta_q) A$. Correspondingly, in `proofs.tex:176`, setting
  $A = (1 / \sqrt{c}) D_q^{-1}$ (where $D_q = (\nabla^2 \psi(\theta_q))^{1/2}$) rather than
  $A = \sqrt{c} D_q$ yields equation (24)
  ($\nabla^2 \mathcal{L}_q(\bar{\eta}_q) = [\nabla^2 \mathcal{L}_q(\bar{\theta}_q)]^{-1} = c I$).
- **Counterexample**: `Papers.arxiv_2504_19259.eq7_eq8_swapped_factors_counterexample`
  (`AffineDuality.lean`) on `openSimplex 1` with $q = \mathrm{uniformDist}\,1$ and $A = 2 I$.
- **Formalization**: `Papers.arxiv_2504_19259.hessianMat_lossLqEtaAffine_at_opt`,
  `hessianMat_lossLqThetaAffine_at_opt`, `optAffineMatrix`, `hessianMat_optAffineMatrix`, and
  `thm_optimally_conditioned_coordinates` (`AffineDuality.lean`), proving Theorem 4 as stated.

### 3. Order-Reversal in the Weyl Condition-Number Bound of Lemma 6

- **Source location**: Section 4.1, Lemma 6 (`Discrete-time_analsyis.tex`, lines 54–60), and
  Appendix C, Proof of Lemma 6 (`proofs.tex`, lines 185–210).
- **Note**: Lemma 6 states
  $1 < \kappa_q \le \mathrm{cond}(\nabla^2 \mathcal{L}_q(\eta_q)) = \mathrm{cond}(\nabla^2 \mathcal{L}_q(\theta_q))$
  with $\kappa_q = \eta_{\min,2} / \eta_{\min}$, where $\eta_{\min}$ and $\eta_{\min,2}$ are the
  smallest and second-smallest entries of $\{[\eta_q]_1, \dots, [\eta_q]_n\}$ ($n \ge 2$). Two
  issues arise in `proofs.tex:207`:
  1. When $[\eta_q]_1 = \dots = [\eta_q]_n$ (for instance at $q = (1/3, 1/3, 1/3) \in S_2$),
     $\kappa_q = 1$, so $1 < \kappa_q$ does not hold because `proofs.tex:207` drops the positive
     $(1 / q_{n+1}) \mathbf{1}\mathbf{1}^\top$ contribution $1 / q_{n+1}$ to
     $\lambda_{\max}(\nabla^2 \varphi(\eta_q))$.
  2. Because $t \mapsto 1 / t$ reverses order on $(0, 1)$, the second-smallest diagonal entry of
     $\mathrm{diag}(1 / [\eta_q]_i)$ is $1 / \eta_{\max,2}$ (where $\eta_{\max,2}$ is the
     second-largest entry of $\eta_q$) rather than $1 / \eta_{\min,2}$. Applying Weyl's rank-one
     interlacing bound to $\nabla^2 \varphi(\eta_q) = \mathrm{diag}(1 / [\eta_q]_i) + (1 / q_{n+1}) \mathbf{1}\mathbf{1}^\top$
     therefore yields $\lambda_{\min}(\nabla^2 \varphi(\eta_q)) \le 1 / \eta_{\max,2}$ rather than
     $1 / \eta_{\min,2}$. At $q = (1/7, 3/7, 3/7) \in S_2$, $\kappa_q = 3$ whereas
     $\mathrm{cond}(\nabla^2 \mathcal{L}_q(\eta_q)) = (11 + 6\sqrt{2}) / 7 < 3$.
- **Counterexamples**: `Papers.arxiv_2504_19259.lemma6_counterexample` and
  `Papers.arxiv_2504_19259.kappaQ_uniformDist_two` (`DiscreteGradient.lean`).
- **Formalization**: `Papers.arxiv_2504_19259.lem_hessian_cond_number` and
  `one_lt_l2CondNumber_hessianMat_lossLq` (`DiscreteGradient.lean`) prove for all $n \ge 2$ and
  $q \in S_n$ that
  $$1 < 1 + \frac{\eta_{\min}}{q_{n+1}} \le \frac{\eta_{\max,2}}{\eta_{\min}}\left(1 + \frac{\eta_{\min}}{q_{n+1}}\right) \le \mathrm{cond}(\nabla^2 \mathcal{L}_q(\eta_q)) = \mathrm{cond}(\nabla^2 \mathcal{L}_q(\theta_q)),$$
  confirming $1 < \mathrm{cond}(\nabla^2 \mathcal{L}_q(\eta_q))$ for every $q \in S_n$ ($n \ge 2$).

### 4. Initial Iteration $k = 0$ in Theorem 8(iii)

- **Source location**: Section 4.3, Theorem 8 and its additive-noise natural-gradient update
  (`Discrete-time_analsyis.tex`, lines 106 and 116), and Appendix C, Proof of Theorem 8
  (`proofs.tex`, lines 280–301).
- **Note**: Item (iii) of Theorem 8 states
  $\mathbb{E}[(\eta_{ng}(k) - \eta_q)(\eta_{ng}(k) - \eta_q)^\top] = I$ for all $k \ge 0$. Under
  the additive-noise natural-gradient update, however, $\eta_{ng}(0) = \eta_{p_0}$ is deterministic,
  so at $k = 0$ the error second-moment matrix equals the rank-$\le 1$ outer product
  $(\eta_{p_0} - \eta_q)(\eta_{p_0} - \eta_q)^\top$, which has determinant $0 \neq 1 = \det(I)$ for
  all $q, p_0 \in S_n$ whenever $n \ge 2$ (and vanishes when $p_0 = q$ for any $n \ge 1$). In
  `proofs.tex:300`, substituting $Q = I$ and $\alpha_{ng} = 1$ into the Lyapunov recursion
  $P(k + 1) = (I - \alpha Q) P(k) (I - \alpha Q) + I$ yields $P(k + 1) = I$ for all $k \ge 0$, i.e.,
  $P(k) = I$ for all $k \ge 1$. (Separately, `proofs.tex:298` contains an algebraic typo
  $(\kappa + 1)^2 / (2\kappa)$ in the proof text, whereas the statement of Theorem 8 in
  `Discrete-time_analsyis.tex:114–118` gives the exact constant $(\kappa + 1)^2 / (4\kappa)$.)
- **Counterexample**: `Papers.arxiv_2504_19259.thm8_k_zero_counterexample` (`NoiseRobustness.lean`)
  on `openSimplex 2` under the i.i.d. standard Gaussian process
  `(stdGaussianIIDMeasure 2, stdGaussianIIDSeq 2)`.
- **Formalization**: `Papers.arxiv_2504_19259.thm_robustness_additive` (`NoiseRobustness.lean`) proves
  both the exact $k = 0$ outer-product formula and
  $\mathbb{E}[(\eta_{ng}(k) - \eta_q)(\eta_{ng}(k) - \eta_q)^\top] = I$ for all $k \ge 1$.

## Source & Attribution

- **Title**: *Convergence Properties of Natural Gradient Descent for Minimizing KL Divergence*
- **Author(s)**: Adwait Datar, Nihat Ay
- **Copyright**: Copyright © 2025 Adwait Datar, Nihat Ay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.19259 (`arXiv:2504.19259v2`); arXiv cs.LG (2025); accepted in *Transactions on Machine Learning Research* (TMLR, 2025), https://openreview.net/forum?id=h6hjjAF5Bj
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2504.19259v2` (staged TeX source with main file `tmlr.tex`).
- **Coverage & empirical boundary**: Every mathematical definition, chart, dual potential, Bregman–KL identity, Fisher–Rao metric representation, continuous-time gradient flow ODE (including global existence and uniqueness on `[0, ∞)`), proposition, lemma, and theorem across Sections 2–4 and Appendices A–C is formalized. For the numerical experiments in Sections 3 and 5 (`Figures 3–4, 6–12` and `Tables 1–3`), the underlying empirical relative-frequency distribution (`empiricalDist`), empirical KL divergence (`empiricalKL`), full-batch discrete-time iterations, and Robbins–Monro mini-batch stochastic gradient descent recurrences (`sgdStepRate`, `sgdEtaTraj`, `sgdThetaTraj`, `sgdNatGradTrajEta`) are formalized, as are the analytic geometric properties depicted in `Figure 1` (`phiMHomeomorph`, `phiEHomeomorph`), `Figure 2` (`not_convex_sublevel_lossLStarTheta_fig2`, `not_convexOn_lossLStarTheta_fig2`), and `Figure 5` (`local_curvature_sandwich_at_opt`), while randomized simulation plots and empirical convergence-time sweep tables remain numerical illustrations.
- **Standing non-degeneracy conventions**: Results requiring a non-singleton sample space (`S_n` with `n ≥ 1`, so mixture coordinates live in `ℝ^n` with strict interior bounds `(0, 1)`) assume `[NeZero n]`; order-statistic condition-number bounds indexing the second-smallest or second-largest mixture coordinate assume `2 ≤ n`; and theorems asserting strictly positive exponential-decay prefactors `0 < c` (`D(q ‖ p₀) > 0`) assume non-equilibrium initialization `p₀ ≠ q` (respectively `q₀ ≠ p`). Four differences from the source statements verified with compiling counterexamples on canonical carriers are documented in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2504_19259/Defs.lean` | Section 2.1–2.2: `openSimplex n`, `simplexMeasure`, global charts `phiM` / `phiMHomeomorph` and `phiE` / `phiEHomeomorph`, dual potentials `psi` and `varphi`, closed-form Hessians, strict convexity, Legendre conjugacy, and `∇²φ(η_p) = (∇²ψ(θ_p))⁻¹`. |
| `Papers/arxiv_2504_19259/DivergenceAndHessian.lean` | Section 2.2–2.3, Section 3.1 (Lemma 2 & Figure 2), Section 5 (empirical KL): `bregmanPsi`, `bregmanVarphi`, `simplexKL` bridged to `InformationTheory.klDiv`, Pinsker bounds, `empiricalDist`, `empiricalKL`, `fisherMetric`, natural gradients, Lemma 2 Hessian Loewner bounds, and non-convexity of `L^*_p(θ)` (`n = 2`). |
| `Papers/arxiv_2504_19259/ContinuousFlow.lean` | Section 3.1 & Figure 5: `IsGradFlowOn`, Proposition 1 (`prop_exp_decay_rate_gen`) + counterexample (`prop1_literal_counterexample`), compact-sublevel global ODE existence/uniqueness, `etaGradFlow`, `thetaGradFlow`, `natGradFlowEta`, local curvature sandwich (`local_curvature_sandwich_at_opt`), and Theorem 3 (`theom_conv_analysis`). |
| `Papers/arxiv_2504_19259/AffineDuality.lean` | Section 3.2: affine dual potentials and charts (`psiAffine`, `varphiAffine`, `phiEAffine`, `phiMAffine`), five-way Bregman–KL invariance, natural-gradient coordinate invariance, matrix square root `posDefSqrt`, optimal conditioning matrix `optAffineMatrix`, counterexample `eq7_eq8_swapped_factors_counterexample`, and Theorem 4 (`thm_optimally_conditioned_coordinates`). |
| `Papers/arxiv_2504_19259/DiscreteGradient.lean` | Section 4.1, Section 5, Appendix B: nonlinear/empirical/SGD discrete-time updates, linearized quadratic updates, `θ`-coordinate natural-gradient linearization (`hasFDerivAt_natGradLqTheta_phiE`), Theorem 5 (`thm_nesterov_convex_quadratics`), and Lemma 6 (`lem_hessian_cond_number` + `lemma6_counterexample`). |
| `Papers/arxiv_2504_19259/NoiseRobustness.lean` | Section 4.2–4.3: multiplicative deterministic noise stability and `1 / κ` destabilization (`thm_robustness`), i.i.d. zero-mean unit-covariance noise (`IsZeroMeanUnitCovIID`, `stdGaussianIIDMeasure`), discrete Lyapunov/Stein covariance limits (`sigmaEta`, `sigmaTheta`), and Theorem 8 (`thm_robustness_additive` + `thm8_k_zero_counterexample`). |
| `Papers/arxiv_2504_19259/DualGradientFlow.lean` | Appendix A & paper-wide non-vacuity: local sublevel compactness/convexity for `L^*_p`, dual flows `etaGradFlowLStar`, `thetaGradFlowLStar`, `natGradFlowThetaLStar`, Theorem 9 (`thm_conv_analysis_L_star`), and end-to-end joint witness `paper_joint_nonvacuity`. |

## Source-to-Lean Correspondence

| Source item (`arXiv:2504.19259v2`) | Lean declaration(s) |
|:--- |:--- |
| Sec. 2.1–2.2 simplex, charts `φ_m, φ_e`, dual potentials `ψ, φ`, eq. (1) (`intro_inf_geom.tex:3–79`) | `openSimplex`, `simplexMeasure`, `phiMHomeomorph`, `phiEHomeomorph`, `psi`, `varphi`, `varphi_eq_max_legendre`, `psi_eq_max_legendre`, `hessianMat_varphi_eq_inv_hessianMat_psi` |
| Sec. 2.2–2.3 Bregman–KL identity eqs. (2)–(4), coordinate gradients, Fisher–Rao metric, natural gradients (`intro_inf_geom.tex:80–148`) | `bregmanPsi_phiE_eq_simplexKL`, `bregmanVarphi_phiM_eq_simplexKL`, `klDiv_simplexMeasure_eq_ofReal_simplexKL`, `gradient_lossLqEta`, `gradient_lossLqTheta`, `fisherMetric_fderiv_phiMInv`, `fisherMetric_fderiv_phiEInv`, `natGradLqEta_eq_sub`, `natGradLStarTheta_eq_sub` |
| Proposition 1 (Sec. 3.1, `conv_analysis.tex:4–23`) | `prop_exp_decay_rate_gen`, `prop1_literal_counterexample` |
| Lemma 2 (Sec. 3.1, `lemma_bounds_hessian_new.tex:1–17`) & Fig. 2 (`conv_analysis.tex:33–45`) | `posDef_hessianMat_lossLqTheta`, `posDef_one_sub_hessianMat_lossLqTheta`, `posDef_hessianMat_lossLStarEta_sub_one`, `posDef_hessianMat_lossLqEta`, `posDef_hessianMat_lossLqEta_at_opt_sub_one`, `hessianMat_lossLqEta_at_opt_eq_inv`, `posDef_hessianMat_lossLStarEta_at_opt_sub_one`, `hessianMat_lossLStarEta_at_opt_eq_inv`, `not_convex_sublevel_lossLStarTheta_fig2`, `not_convexOn_lossLStarTheta_fig2` |
| Theorem 3 (Sec. 3.1, `conv_analysis.tex:49–72`) & Fig. 5 (`num_exp.tex:43–69`) | `etaGradFlow_isGradFlowOn`, `thetaGradFlow_isGradFlowOn`, `hasDerivAt_natGradFlowEta`, `conv_analysis_eta`, `conv_analysis_eta_local`, `conv_analysis_theta`, `conv_analysis_natGrad`, `theom_conv_analysis`, `local_curvature_sandwich_at_opt` |
| Sec. 3.2 & Theorem 4 (`conv_analysis.tex:92–134`) | `bregman_kl_invariance`, `hessianMat_lossLqEtaAffine_at_opt`, `hessianMat_lossLqThetaAffine_at_opt`, `eq7_eq8_swapped_factors_counterexample`, `natGradFlowEtaAffine_invariance`, `optAffineMatrix`, `thm_optimally_conditioned_coordinates`, `thm_optimally_conditioned_coordinates_unit` |
| Sec. 4.1, Sec. 5, App. B & Theorem 5 (`Discrete-time_analsyis.tex:1–48`) | `etaGDTraj`, `thetaGDTraj`, `natGradTrajEta`, `empiricalKL`, `sgdStepRate`, `hasFDerivAt_natGradLqTheta_phiE`, `affine_map_quadGDTraj_one`, `thm_nesterov_convex_quadratics`, `convergesDiscreteRate_natGradLinTrajEta` |
| Lemma 6 (Sec. 4.1, `Discrete-time_analsyis.tex:54–60`) | `lem_hessian_cond_number`, `one_lt_l2CondNumber_hessianMat_lossLq`, `lemma6_counterexample`, `kappaQ_uniformDist_two` |
| Theorem 7 (Sec. 4.2, `Discrete-time_analsyis.tex:83–91`) | `tendsto_quadRelPerturbedTraj_of_opNorm_lt`, `thm_robustness_natGrad_stable`, `thm_robustness_destabilize`, `thm_robustness` |
| Theorem 8 (Sec. 4.3, `Discrete-time_analsyis.tex:110–119`) | `secondMomentMatrix_quadAddNoiseTraj_succ`, `tendsto_secondMomentMatrix_quadAddNoiseTraj`, `thm_robustness_additive`, `sigmaEta_eq_smul_one_fin_two`, `sigmaTheta_eq_smul_one_fin_two`, `isZeroMeanUnitCovIID_stdGaussian`, `thm8_k_zero_counterexample` |
| Appendix A, Theorem 9 (`gradient_flow_of_L_star.tex:8–31`) | `thm_conv_analysis_L_star`, `thm_conv_analysis_L_star_flows`, `paper_joint_nonvacuity` |
