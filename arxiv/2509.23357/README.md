# Landing with the Score: Riemannian Optimization through Denoising

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andrey Kharitenko, Zebang Shen, Riccardo de Santi, Niao He, and Florian
Doerfler, *Landing with the Score: Riemannian Optimization through Denoising* (`arXiv:2509.23357v2`,
`iclr2026_conference_camera.tex`).

All declarations live strictly inside `namespace Papers.arxiv_2509_23357` across the 23 standalone
submodules in `Papers/arxiv_2509_23357/`.

## Module Overview

| Module | Summary |
|---|---|
| `Papers/arxiv_2509_23357/Defs.lean` | Core definitions (`tangentSubspace`, `normalSubspace`, `tangentProj`, `normalProj`, `sqDist`, `tubularNhbd`, `invReach`, `projJacobian`, `riemannianGrad`, `mongeChart`, `InManifoldClass`, `manifoldVolume`, `HasSmoothManifoldDensity`, `gaussianKernel`, `blurredDensity`, `posteriorMeasure`, `posteriorMean`, `posteriorCov`, `smoothedSqDist`, `linkFunction`, `steinScore`, `tweedieScore`, `scoreProjector`, `gaussianTailG0`, `gaussianTailG2`, `csmLoss`, `ScoreUniformApprox`, `ProjUniformApprox`, `landingField`, `drgdIterates`, `brockettCost`, `ioBehaviorSet`, `trackingObjective`, `unitCircle`). |
| `Papers/arxiv_2509_23357/SteinScore.lean` | Orthogonal vector norm bounds (App. G.3.1 Lemma 25), positivity and smoothness of $p_\sigma$, Stein–Tweedie and link-function identities (Sec. 1 eq. (3), Sec. 2.2 eq. (4), App. C Lemma 14), conditional score-matching unique minimizer (App. D), and tubular approximation bounds (App. E.5 Corollary 19). |
| `Papers/arxiv_2509_23357/SubmanifoldReach.lean` | Bilateral tangent/normal cones, positive Federer reach of compact $C^2$ embedded submanifolds, closest-point projection $\pi$ and $\nabla\mathrm{d}(x) = x - \pi(x)$ on $\mathcal{T}(\tau_{\mathcal{M}})$, normal-bundle parameterization, local Monge graphs, and tubular separation (App. B.1 Lemma 13). |
| `Papers/arxiv_2509_23357/MongeChart.lean` | Monge chart continuation, Divol's Lemma A.1 (App. B Lemma 9, `lem:divolManifold`, parts 1–3), second fundamental form identification $\psi_p''(0) = \mathrm{II}_p$, and $C^{r-1}$ surface area factor `mongeAreaFactor`. |
| `Papers/arxiv_2509_23357/ManifoldDensity.lean` | Compact submanifold membership in `InManifoldClass`, submanifold volume and smooth-density pullback formulas with $\nabla\tilde{\rho}_p(0) = \mathrm{grad}_{\mathcal{M}}\rho(p)$ (App. B.2), and $\mathbb{S}^1$ witnesses. |
| `Papers/arxiv_2509_23357/TubularCurvature.lean` | Weingarten map $S_p^u$, squared-distance Hessian $H_x = I + S_{\pi(x)}^{\pi(x)-x}$, directional curvature radius $1/\rho(p, u)$, maximal curvature $\kappa_{\mathcal{M}} \le 1/\tau_{\mathcal{M}}$, and $\mathbb{S}^1$ computations. |
| `Papers/arxiv_2509_23357/TubularProjector.lean` | $C^{r-1}$ smoothness of $\pi$ on $\mathcal{T}(\tau_{\mathcal{M}})$, App. B.1 Lemma 10 (`lem:invertibilityHessianSquareDistance`), $\nabla^2\mathrm{d}(x) = I - P_0(x)$, and App. B.1 Lemma 11 (`lem:projectorDifferenceNorm`). |
| `Papers/arxiv_2509_23357/TubularProjectorDeriv.lean` | App. B.1 Lemma 12 (`lem:projectorSecondDerivativeNorm`) pointwise, uniform, and segment-Lipschitz bounds on $\|P_0'(x)\|$, plus the $\mathbb{S}^1$ counterexample to the spectral-norm equality in Lemma 10. |
| `Papers/arxiv_2509_23357/GaussianTail.lean` | Gaussian tail bounds for $\mathrm{G}_0(R)$ and $\mathrm{G}_2(R)$ (App. G.3.2 Lemma 26), first- and second-order Taylor remainders, Euclidean Hessian matrices, minimum eigenvalues, and anisotropic Gaussian whitening lemmas. |
| `Papers/arxiv_2509_23357/LaplaceFirstOrder.lean` | Nonasymptotic first-order Laplace method (App. E.1 Theorem 15), $O(\sigma\lvert\log\sigma\rvert^3)$ rate, and four counterexamples to constant/sign slips in the source display formulas. |
| `Papers/arxiv_2509_23357/LaplaceSecondOrder.lean` | Product-space Hessian, trace coefficient $A_2(f, \bar{h})$, nonasymptotic second-order Laplace method (App. E.1 Theorem 16), $O(\sigma^3\lvert\log\sigma\rvert^3)$ rate, and the complement-square cross-term counterexample. |
| `Papers/arxiv_2509_23357/ChartLaplace.lean` | Chart-level change of variables, exponent Hessian (`eq:Sigma`), Taylor remainder bounds, and trace cancellation $A_2(\bar{f}_2^{jl}, h) = \lambda(0)^2\langle e_j, P_0 e_l\rangle$ for App. E.2. |
| `Papers/arxiv_2509_23357/ScoreProjectionExplicit.lean` | Explicit-constant local score projection and posterior covariance Jacobian bounds (App. E.2 Theorem 17) for all $0 \le k \le d$. |
| `Papers/arxiv_2509_23357/ScoreProjectionLocal.lean` | Existential $O(\sigma\lvert\log\sigma\rvert^3)$ form of App. E.2 Theorem 17 (`localScoreProjectionJacobian`), the ellipse `hsep_V` counterexample (`erratum_localScoreProjection_hsep_V`), and the $\mathbb{S}^1$ joint non-vacuity witness (`localScoreProjectionJacobian_witness_unitCircle`). |
| `Papers/arxiv_2509_23357/ScoreProjectionBounds.lean` | Manifold-parameter Laplace bounds (App. E.3) and two App. E.2 Theorem 17 counterexamples ($k = 0$ scaling and cross-term exponent). |
| `Papers/arxiv_2509_23357/ScoreProjection.lean` | Uniform score projection and Jacobian approximation (Sec. 3 Theorem 1) and pointwise tangent-projector limit $P_\sigma(x) \to \mathrm{P}_{\mathrm{T}_x\mathcal{M}}$ (Sec. 3 Corollary 2). |
| `Papers/arxiv_2509_23357/ScoreProjectionWitness.lean` | Unit-circle uniform-measure non-vacuity witness for Theorem 1 and Corollary 2, plus the $\mathbb{S}^1$ vanishing-density counterexample when $\rho$ vanishes on $\mathcal{M}$. |
| `Papers/arxiv_2509_23357/LandingFlowBase.lean` | Sec. 4 gradient and backpropagation symmetry identities (Remark 4), App. F Lemmas 20–21, exact landing flow Theorem 22 ($\sigma = 0$), and the $\eta = 0$ counterexample. |
| `Papers/arxiv_2509_23357/LandingFlow.lean` | Positive-noise ($\sigma > 0$) denoising landing flow Theorem 3: tubular invariance (`flowSigmaPositive_distance_invariance`, `flowSigmaPositive_scoreUniformApprox_distance_invariance`) and Lyapunov convergence for $C^1$ gradient fields and the Tweedie score (`flowSigmaPositive_gradientField`, `flowSigmaPositive_scoreUniformApprox_gradientField`, `flowSigmaPositive_tweedie`, `flowSigmaPositive_scoreUniformApprox_tweedie`). |
| `Papers/arxiv_2509_23357/LandingFlowErrata.lean` | $\mathbb{S}^1$ counterexamples for Theorem 3: the factor-of-$1/2$ threshold in $\tau_0$ and the periodic-orbit obstruction for general non-gradient vector fields $s$. |
| `Papers/arxiv_2509_23357/GradientDescent.lean` | App. G Lemma 23 (`lem:estimatesFlow`), App. G.1 Theorem 24 (`discretizedLanding_mem_tubularNhbd`), and Sec. 5 Theorem 5 Denoising Riemannian Gradient Descent convergence (`drgd_convergence_of_projUniformApprox`, `drgd_convergence_of_projUniformApproxStrict`, `drgd_convergence_of_scoreUniformApprox`, `drgd_convergence_of_scoreUniformApprox_of_lt_min`). |
| `Papers/arxiv_2509_23357/GradientDescentWitness.lean` | Sec. 5 Theorem 5 counterexamples (closed tube $\overline{\mathcal{T}}(\epsilon)$ vs. $\overline{\mathcal{T}}(\epsilon')$, smoothness constant $L_0$, Lipschitz constant of $f \circ \pi$) and joint $\mathbb{S}^1$ non-vacuity witnesses for Theorem 24 and Theorem 5. |
| `Papers/arxiv_2509_23357/ControlTracking.lean` | Sec. 6.1 orthogonal group $\mathrm{O}(n)$ compactness and Brockett cost smoothness/gradient/Lipschitz bounds; Sec. 6.2 data-driven control behavior submanifold $\mathcal{M}_{\mathrm{IO}}$ ($C^r$ embedded submanifold, closedness, non-compactness for $N_{\mathrm{h}}, n_u \ge 1$) and quadratic tracking objective properties. |

## Theorem and Claim Correspondence

Every original compiled mathematical definition, lemma, proposition, theorem, and corollary in
`iclr2026_conference_camera.tex` (`arXiv:2509.23357v2`) is
formalized inside `namespace Papers.arxiv_2509_23357` (excluding only the quoted background
statement Theorem 8, *Theorem 1 in Alain & Bengio 2014*, Appendix A.1 line 755, which is cited
solely for motivation and comparison with the $k = d$ Euclidean-density setting):

| Paper Item (`iclr2026_conference_camera.tex`) | Lean Declaration(s) |
|---|---|
| Sec. 1 eq. (3) (`eq:linkFunction`, L256–259), Sec. 2.2 eq. (4) & App. C Lemma 14 (`eq:approximateScoreProjection`, L477–480, L1186–1220) | `linkFunction`, `linkFunction_eq_half_norm_sq_sub_smoothedSqDist`, `steinScore_eq`, `tweedieScore_eq_posteriorMean`, `hasGradientAt_linkFunction`, `gradient_linkFunction_eq_posteriorMean`, `tweedieScore_eq_gradient_linkFunction`, `hasFDerivAt_gradient_linkFunction`, `fderiv_gradient_linkFunction_eq_scoreProjector`, `fderiv_gradient_linkFunction_eq_inv_sq_posteriorCov`, `approximateScoreProjection_repr`, `scoreProjector_eq_inv_sq_posteriorCov`, `fderiv_tweedieScore_eq_scoreProjector` |
| App. D Conditional Score Matching (`eq:conditionalScoreMatchingLoss`, L1222–1245) | `csmLossScale_eq_smLossScale_add`, `csmLossScale_ge_steinScore`, `csmLossScale_minimizer_iff`, `csmLoss_ge_steinScore` |
| Sec. 3 Theorem 1 (`thm:uniformScoreProjectionJacobian`, L495–505, App. E.4 L1993–2029) | `uniformScoreProjectionJacobian`, `uniformScoreProjectionJacobian_tweedie`, `unitCircle_uniformScoreProjection_witness` |
| Sec. 3 Corollary 2 (L510–516) | `tendsto_scoreProjector_tangentProj` |
| Sec. 4 Theorem 3 (`thm:flowSigmaPositive`, L565–581, App. F.4 L2289–2351) | `flowSigmaPositive_distance_invariance`, `flowSigmaPositive_scoreUniformApprox_distance_invariance`, `flowSigmaPositive_gradientField`, `flowSigmaPositive_scoreUniformApprox_gradientField`, `flowSigmaPositive_tweedie`, `flowSigmaPositive_scoreUniformApprox_tweedie` |
| Sec. 4 Remark 4 (`rem:computation`, L585–591) | `landingBackpropField_eq_landingField_of_isSymmetric`, `landingBackpropField_tweedieScore`, `landingBackpropField_gradient`, `landingBackpropField_nearestPointProj` |
| Sec. 5 Theorem 5 (`thm:riemannianGradientDescent`, L605–627, App. G.2 L2438–2501) | `drgd_convergence_of_projUniformApprox`, `drgd_convergence_of_projUniformApprox_of_lt_min`, `drgd_convergence_of_projUniformApproxStrict`, `drgd_convergence_of_scoreUniformApprox`, `drgd_convergence_of_scoreUniformApprox_of_lt_min`, `drgd_convergence_witness_unitCircle` |
| Sec. 5 Remark 6 & App. A.3 (`rem:classicalResult`, `sec:classicalComplexityRGD`, L629–632, L869–893) | Complexity-recovery discussion comparing `drgd_convergence_of_projUniformApprox` at $\epsilon, \sigma \to 0$ with classical Riemannian gradient descent (`[Boumal 2023, Cor. 4.9]`). |
| Sec. 5 Remark 7 (`rem:scoreBound`, L634–638) | `projUniformApprox_of_scoreUniformApprox` (plus prose discussion of $L^\infty$ vs. $L^2$ bounds). |
| Sec. 6.1 Orthogonal Group & Brockett Cost (L646–658) | `isCompact_orthogonalGroupEuclid`, `contDiff_brockettCostEuclid`, `hasGradientAt_brockettCostEuclid`, `euclidToMat_gradient_brockettCostEuclid_of_isSymm`, `lipschitzWith_gradient_brockettCostEuclid` |
| Sec. 6.2 Data-Driven Control Behavior Submanifold (`sec:dataDriven`, L667–718) | `isClosed_ioBehaviorSet`, `isEmbeddedSubmanifold_ioBehaviorSet`, `not_isCompact_ioBehaviorSet`, `isCompact_ioBehaviorSet_of_eq_zero`, `trackingObjective_nonneg`, `contDiff_trackingObjectiveEuclid` |
| App. A.1 Theorem 8 (`Theorem 1 in [alain2014regularized]`, L755–769) | Out-of-scope quoted prior-literature theorem cited solely for motivation/comparison in the $k = d$ Euclidean-density regime. |
| App. B Lemma 9 (`lem:divolManifold`, L924–936) | `lem_divolManifold_part1`, `lem_divolManifold_part2`, `lem_divolManifold_part3` |
| App. B.1 Lemma 10 (`lem:invertibilityHessianSquareDistance`, L967–998) | `sqDistHessianEquiv`, `projJacobian_eq_sqDistHessian_inv`, `norm_projJacobian_le_invCurvatureRadius`, `norm_projJacobian_le_maxCurvature_and_invReach`, `norm_projJacobian_eq` |
| App. B.1 Lemma 11 (`lem:projectorDifferenceNorm`, L1002–1034) | `norm_projJacobian_nearestPointProj_sub_le`, `norm_projJacobian_nearestPointProj_sub_le_of_mem_tubularNhbd` |
| App. B.1 Lemma 12 (`lem:projectorSecondDerivativeNorm`, L1039–1096) | `norm_fderiv_projJacobian_le`, `bddAbove_norm_fderiv_projJacobian_tubularNhbd`, `norm_projJacobian_sub_le_of_segment` |
| App. B.1 Lemma 13 (`lem:tubeDistance`, L1114–1141) | `tubeDistance_pointwise`, `tubeDistance_infDist_ge`, `tubeDistance_sInf_ge` |
| App. B.2 Manifold Densities (`eq:densityGradientAtZero`, L1143–1163) | `integral_mongeChart_of_hasSmoothManifoldDensity`, `pullbackDensity_eq_zero_and_grad` |
| App. E.1 Theorem 15 (`thm:laplacefirstOrderNonasymptotic`, L1371–1483) | `laplaceFirstOrder_nonasymptotic`, `laplaceFirstOrder_minEig`, `laplaceFirstOrderError_isBigO` |
| App. E.1 Theorem 16 (`thm:laplaceSecondOrderNonasymptotic`, L1486–1639) | `laplaceSecondOrderCoeff_eq_add_trace`, `laplaceSecondOrder_nonasymptotic`, `laplaceSecondOrder_minEig`, `laplaceSecondOrderError_isBigO` |
| App. E.2 Theorem 17 & Remark 18 (`thm:projectionScoreJacobian`, L1663–1866) | `localScoreProjectionJacobian_at`, `localScoreProjectionJacobian_explicit`, `localScoreProjectionJacobian`, `localScoreProjectionJacobian_witness_unitCircle` |
| App. E.3 Manifold-Parameter Bounds (`sec:manifoldParametersLaplaceBound`, L1868–1989) | `chart_thirdFDeriv_le`, `chart_sqDist_quadraticGrowth`, `chart_sqDist_outer_separation`, `hessianMatrix_chartSqDist_bounds`, `exists_uniform_normDet_bounds`, `exists_uniform_density_ball_bounds` |
| App. E.5 Corollary 19 (`cor:uniformScoreProjectionJacobian`, L2077–2091) | `image_tubularNhbd_subset_of_projUniformApprox`, `norm_sub_lt_two_mul_of_projUniformApprox`, `mapsTo_tubularNhbd_of_projUniformApprox` |
| App. F.1 Lemma 20 (`lem:accumulationPointsFlowPotential`, L2112–2144) | `accumulationPoint_riemannianGrad_le` |
| App. F.2 Lemma 21 (`lem:lieDerivativeDistance`, L2214–2232) | `lieDerivative_sqDist_le` |
| App. F.3 Theorem 22 (`thm:flowSigma0`, L2239–2287) | `flowSigma0_of_hasDerivWithinAt`, `flowSigma0` |
| App. G Lemma 23 (`lem:estimatesFlow`, L2358–2375) | `norm_fderiv_le_of_projUniformApprox`, `norm_landingNegField_le_of_projUniformApprox` |
| App. G.1 Theorem 24 (`sec:projectedFlowDiscretized`, L2389–2436) | `discretizedLanding_mem_tubularNhbd`, `discretizedLanding_tweedie_mem_tubularNhbd`, `discretizedLanding_mem_tubularNhbd_witness_unitCircle` |
| App. G.3.1 Lemma 25 (`lem:orthogonalVectors`, L2618–2629) | `orthogonal_norm_le_of_dist_le`, `orthogonal_norm_le_of_dist_pair_le` |
| App. G.3.2 Lemma 26 (`lem:secondMomentGaussianDecay`, L2635–2653) | `gaussianTailG0_le`, `gaussianTailG2_le` |

Figures 1–5 (`fig:trackingTrajectoriesIntro`, `fig:resultsMain`, `fig:trackingTrajectories`,
`fig:objectiveValueDynamics`, `fig:trackingTrajectoriesMore`) and Appendix H report empirical
numerical simulations (unicycle, double pendulum, and orthogonal-group runs) and contain no
separate mathematical theorems beyond the Section 6 analytical formulations formalized in
`ControlTracking.lean`.

## Formalization Notes

During formalization of `arXiv:2509.23357v2` (`iclr2026_conference_camera.tex`), several minor
constant, sign, and hypothesis refinements were needed so that every statement holds unconditionally
under its stated assumptions. In each case we formalize both a concrete standard-Lean-axioms
counterexample to the literal printed wording and the sharp repaired theorem together with all
downstream consequences:

1. **Lemma 10 spectral norm equality vs. upper bound** (`lem:invertibilityHessianSquareDistance`,
   `iclr2026_conference_camera.tex:967-986` in `arXiv:2509.23357v2`):
   On $\mathbb{S}^1$ at $x = \frac{3}{2} e_1 \in \mathcal{T}(3/4)$ (outward normal),
   $\|P_0(x)\| = 2/3$ whereas $(1 - \|\pi(x) - x\|/\rho(\pi(x), x - \pi(x)))^{-1} = 1$
   (`Papers.arxiv_2509_23357.erratum_norm_projJacobian_unitCircle_ne`). The formalization proves
   the upper bound `Papers.arxiv_2509_23357.norm_projJacobian_le_invCurvatureRadius` and exact
   spectral characterization `Papers.arxiv_2509_23357.norm_projJacobian_eq`.
2. **Appendix E.1 Theorem 15 nonasymptotic first-order Laplace constants**
   (`thm:laplacefirstOrderNonasymptotic`, `iclr2026_conference_camera.tex:1371-1483` in
   `arXiv:2509.23357v2`):
   (a) Line 1477 writes un-absoluted $f(0)$ rather than $\lvert f(0)\rvert$, making the printed
   right-hand side strictly negative for $f \equiv -1$
   (`Papers.arxiv_2509_23357.erratum_laplaceFirstOrder_neg_f0`);
   (b) Lines 1419, 1426, and 1477 write $\lambda_{\min}(\Sigma)$ instead of
   $\sqrt{\lambda_{\min}(\Sigma)}$ under the whitening substitution $u = \Sigma^{1/2} w$
   (`Papers.arxiv_2509_23357.erratum_laplace_sqrt_lambdaMin`);
   (c) Lines 1375, 1458, and 1470 bound $\sigma\lvert\log\sigma\rvert^3$ by $\sigma^{1/2}$ on
   $(0, 1)$, which fails e.g. at $\sigma = e^{-6}$
   (`Papers.arxiv_2509_23357.erratum_laplace_logCube_gt_sqrt`,
   `Papers.arxiv_2509_23357.erratum_laplace_paperSigmaBar_exceeds_log_two`).
   All three are repaired with an explicit valid threshold `laplaceSigmaBar` in
   `Papers.arxiv_2509_23357.laplaceFirstOrder_nonasymptotic` and
   `Papers.arxiv_2509_23357.laplaceFirstOrder_minEig`, preserving the
   $O(\sigma\lvert\log\sigma\rvert^3)$ rate (`laplaceFirstOrderError_isBigO`).
3. **Appendix E.1 Theorem 16 complement-square cross-term**
   (`thm:laplaceSecondOrderNonasymptotic`, `iclr2026_conference_camera.tex:1486-1639` in
   `arXiv:2509.23357v2`):
   Integrating $\|u\|^2$ over $\mathbb{R}^{2n} \setminus (B_R(0) \times B_R(0))$ incurs an extra
   cross-term bounded by $2n\,\mathrm{G}_0(R)$ in addition to $2\,\mathrm{G}_2(R)$ (L1584)
   (`Papers.arxiv_2509_23357.erratum_laplaceSecondOrder_crossTerm`). Repaired in
   `Papers.arxiv_2509_23357.laplaceSecondOrder_nonasymptotic` and
   `Papers.arxiv_2509_23357.laplaceSecondOrder_minEig`, preserving the
   $O(\sigma^3\lvert\log\sigma\rvert^3)$ rate (`laplaceSecondOrderError_isBigO`).
4. **Appendix E.2 Theorem 17 local score projection & covariance Jacobian**
   (`thm:projectionScoreJacobian`, `iclr2026_conference_camera.tex:1663-1866` in
   `arXiv:2509.23357v2`):
   (a) At intrinsic dimension $k = 0$, $P_0 = 0$ while the scaled covariance error remains positive,
   so $\|P_0\|$ cannot multiply the entire tail error (L1685, L1864)
   (`Papers.arxiv_2509_23357.erratum_localScoreProjection_zeroDim`);
   (b) At lines 1838–1839, 1858, and 1864, the off-chart product integral over
   $(\mathcal{M} \times \mathcal{M}) \setminus (\mathcal{U} \times \mathcal{U})$ decays as
   $e^{-\delta/(2\sigma^2)}$ rather than $e^{-\delta/\sigma^2}$ when only one factor lies outside
   $\mathcal{U}$ (`Papers.arxiv_2509_23357.erratum_localScoreProjection_crossTerm`);
   (c) The off-chart separation $\delta = \inf_{y \in \mathcal{M} \setminus \mathcal{U}}
   \|x - y\|^2 - \|x - p\|^2 > 0$ (L1667) does not prevent a second minimizer inside
   $\mathcal{U} \setminus \{\psi(0)\}$: on the compact ellipse $y_0^2/4 + y_1^2 = 1$ with
   $\mathcal{U} = \mathcal{M} \setminus \{(2, 0)\}$, $x = 0$, $p = (0, 1)$, and $\delta = 3$,
   the symmetric minimizer $(0, -1) \in \mathcal{U}$ gives $\mathbb{E}\nu_{0,\sigma} = 0 \neq
   (0, 1)$ for all $\sigma > 0$ (`Papers.arxiv_2509_23357.erratum_localScoreProjection_hsep_V`).
   Adding the within-chart separation hypothesis `hsep_V` (together with the general-chart pullback
   density `localPullbackDensity ψ ρ 0` in the denominator, generalizing the Monge-chart identity
   $\lambda(0) = \rho(p)$ at L1702, and finite second moment $\int \|y - x\|^2\,\mathrm{d}\mu <
   \infty$) yields all three local Theorem 17 results for $0 \le k \le d$ in
   `Papers.arxiv_2509_23357.localScoreProjectionJacobian_explicit`,
   `Papers.arxiv_2509_23357.localScoreProjectionJacobian`, and the $\mathbb{S}^1$ non-vacuity
   witness `Papers.arxiv_2509_23357.localScoreProjectionJacobian_witness_unitCircle`.
5. **Section 3 Theorem 1 and Corollary 2 strict positivity of $\rho$**
   (`thm:uniformScoreProjectionJacobian`, `iclr2026_conference_camera.tex:495-516,2028` in
   `arXiv:2509.23357v2`):
   Assuming $\mathrm{supp}\,\mu = \mathcal{M}$ without strict positivity $\rho(p) > 0$ for all
   $p \in \mathcal{M}$ allows $\rho_0(y) = (2\pi)^{-1}(1 - y_0)$ on $\mathbb{S}^1$, which vanishes at
   $e_1$ and satisfies $\langle e_2, P_\sigma(e_1) e_2\rangle \ge 2 \ne 1$ for all $\sigma > 0$
   (`Papers.arxiv_2509_23357.erratum_uniformScoreProjection_vanishingDensity`). Adding
   $\forall p \in \mathcal{M},\ 0 < \rho(p)$ yields the full uniform theorem and corollary
   (`Papers.arxiv_2509_23357.uniformScoreProjectionJacobian`,
   `Papers.arxiv_2509_23357.uniformScoreProjectionJacobian_tweedie`,
   `Papers.arxiv_2509_23357.tendsto_scoreProjector_tangentProj`).
6. **Appendix F.3 Theorem 22 ($\sigma = 0, \eta = 0$) accumulation-point gradient**
   (`thm:flowSigma0`, `iclr2026_conference_camera.tex:2239-2287` in `arXiv:2509.23357v2`):
   When $\eta = 0$, trajectories need not land on $\mathcal{M}$ and need not satisfy
   $\nabla f(x_*) = 0$ or $\mathrm{P}_{\mathrm{T}_{\pi(x_*)}\mathcal{M}}\nabla f(x_*) = 0$
   (`Papers.arxiv_2509_23357.erratum_flowSigma0_eta_zero`). The repaired theorem
   `Papers.arxiv_2509_23357.flowSigma0` establishes $\mathrm{grad}_{\mathcal{M}} f(\pi(x_*)) = 0$
   for all $\eta \ge 0$ and additionally $x_* \in \mathcal{M}$ whenever $\eta > 0$.
7. **Section 4 Theorem 3 ($\sigma > 0$) tube threshold, gradient-field structure, and gradient bound**
   (`thm:flowSigmaPositive`, `iclr2026_conference_camera.tex:565-581,2289-2351` in
   `arXiv:2509.23357v2`):
   (a) The tube radius $\tau_0 = \frac{1}{2}(C/\eta + 1)\epsilon$ (lines 573, 2326) is missing a
   factor of $2$ and fails on $\mathbb{S}^1$ with $f \equiv 0$
   (`Papers.arxiv_2509_23357.erratum_flowSigmaPositive_tau0_half`); the sharp invariant radius is
   $\tau_{\mathrm{inv}} = (C/\eta + 1)\epsilon'$ under the paper's $C^1$ regularity assumption on
   $s$ (`Papers.arxiv_2509_23357.flowSigmaPositive_distance_invariance`,
   `Papers.arxiv_2509_23357.flowSigmaPositive_scoreUniformApprox_distance_invariance`).
   (b) For an arbitrary non-gradient $C^2$ (hence $C^1$) approximation $s$ satisfying
   `ProjUniformApprox`, there exists a $C^\infty$ periodic orbit on $\mathbb{S}^1$ violating the
   accumulation-point Riemannian gradient bound (lines 578–579, 2345–2351)
   (`Papers.arxiv_2509_23357.erratum_flowSigmaPositive_nonGradient_periodicOrbit`). For any $C^1$
   gradient field $s = \nabla g$ — and in particular the exact Tweedie score $s = \pi_\sigma$ — the
   full Lyapunov convergence and Riemannian gradient bound hold with repaired coefficient
   $2(L + C + \eta) + \frac{2(1 + C/\eta)/\tau_{\mathcal{M}}}{1 - \tau/\tau_{\mathcal{M}}} C$
   (incorporating the factor of $2$ in the reach-curvature term from $\tau_{\mathrm{inv}}$ vs.
   $\tau_0$ and tightening $2\eta$ to $\eta$;
   `Papers.arxiv_2509_23357.flowSigmaPositive_gradientField`,
   `Papers.arxiv_2509_23357.flowSigmaPositive_scoreUniformApprox_gradientField`,
   `Papers.arxiv_2509_23357.flowSigmaPositive_tweedie`,
   `Papers.arxiv_2509_23357.flowSigmaPositive_scoreUniformApprox_tweedie`).
8. **Section 5 Theorem 5 DRGD accumulation tube, smoothness constant, and error term**
   (`thm:riemannianGradientDescent`, `iclr2026_conference_camera.tex:605-627,2438-2501` in
   `arXiv:2509.23357v2`):
   (a) Accumulation points lie in $\overline{\mathcal{T}}(\epsilon')$ (where $\epsilon'$ bounds
   $\|s - \pi\|$ and $\|s' - P_0\|$) rather than $\overline{\mathcal{T}}(\epsilon)$ (line 622),
   witnessed both abstractly (`Papers.arxiv_2509_23357.erratum_drgd_closedTube_eps`) and for an
   exact Tweedie score (`Papers.arxiv_2509_23357.erratum_drgd_closedTube_eps_tweedie`).
   (b) The printed smoothness constant $L_0$ (lines 609, 2472) has $+2L$ instead of $+4L$ (since
   $\|P_0\|^2 \le 4$ on $\mathcal{T}(\tau)$) and underestimates $\mathrm{Lip}(\nabla(f \circ \pi))$
   (`Papers.arxiv_2509_23357.erratum_drgd_smoothnessConst_twoL`), and does not in general bound
   $\mathrm{Lip}(f \circ \pi)$ (line 2481, `Papers.arxiv_2509_23357.erratum_drgd_lip_comp_gt_L0`).
   Using the repaired smoothness constant `drgdSmoothnessConstRepaired` ($+4L$) together with
   $\mathrm{Lip}(f \circ \pi|_{\mathcal{T}(\tau)}) \le 2C$ and
   $\|P_0(x_k)(\nabla f(x_k) - \nabla f(\pi(x_k)))\| \le 2L\epsilon'$ replaces the error term
   $2(2C + L_0\gamma_{\max}(C + L))\epsilon'$ (and stray $\gamma_k$ at line 625) with
   $2(2C + 2C\gamma_{\max}(C + 2L))\epsilon'$ in
   `Papers.arxiv_2509_23357.drgd_convergence_of_projUniformApprox`,
   `Papers.arxiv_2509_23357.drgd_convergence_of_projUniformApprox_of_lt_min`,
   `Papers.arxiv_2509_23357.drgd_convergence_of_projUniformApproxStrict`,
   `Papers.arxiv_2509_23357.drgd_convergence_of_scoreUniformApprox`, and
   `Papers.arxiv_2509_23357.drgd_convergence_of_scoreUniformApprox_of_lt_min`.
9. **Section 6.2 unconstrained behavior manifold non-compactness** (`sec:dataDriven`,
   `iclr2026_conference_camera.tex:667-718` in `arXiv:2509.23357v2`):
   The full input–output rollout graph $\mathcal{M}_{\mathrm{IO}}$ is a closed
   $(N_{\mathrm{h}} n_u)$-dimensional $C^r$ embedded submanifold
   (`Papers.arxiv_2509_23357.isEmbeddedSubmanifold_ioBehaviorSet`), and is unbounded and
   non-compact whenever $N_{\mathrm{h}} \ge 1$ and $n_u \ge 1$
   (`Papers.arxiv_2509_23357.not_isCompact_ioBehaviorSet`, sharp via
   `Papers.arxiv_2509_23357.isCompact_ioBehaviorSet_of_eq_zero`), so compact-manifold
   hypotheses apply when trajectories are restricted to compact regions.

## Source & Attribution

- **Title**: *Landing with the Score: Riemannian Optimization through Denoising*
- **Author(s)**: Andrey Kharitenko, Zebang Shen, Riccardo de Santi, Niao He, Florian Doerfler
- **Copyright**: Copyright © 2026 Andrey Kharitenko, Zebang Shen, Riccardo de Santi, Niao He, Florian Doerfler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.23357 (`arXiv:2509.23357v2`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
