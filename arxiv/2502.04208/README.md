# Supermartingales for One-Sided Tests: Sufficient Monotone Likelihood Ratios are Sufficient

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peter D. Grünwald and Wouter M. Koolen, *Supermartingales for One-Sided Tests: Sufficient Monotone Likelihood Ratios are Sufficient* (`arXiv:2502.04208v2`).

## Formalization Notes

The notes below record two mathematical discrepancies and two minor boundary/domain conventions identified in the compiled LaTeX source `arxivsubmission.tex` (`arXiv:2502.04208v2`, Peter D. Grünwald and Wouter M. Koolen, *Supermartingales for One-Sided Tests: Sufficient Monotone Likelihood Ratios are Sufficient*), together with compiling formal counterexamples and amended statements.

### 1. Stopping-Time GROW Property for Composite One-Sided Alternatives (Section 3, lines 355–358)

#### Compiled Claim

In Section 3 (lines 355–358), the paper states:

> In a similar manner one can show that Theorem 4 also implies that, for any stopping time $\tau$, we have that $p_{\delta^+}^{U^\tau}$ is GROW (growth-rate optimal in the worst case) for the one-sided composite alternative $\mathcal{H}_{\delta \geq \delta^+}$ against $\mathcal{H}_{\delta \leq \delta_0}$, i.e. it achieves (9) with $\mathbf{E}_{U^\tau \sim P_W}$ replaced by $\inf_{\delta \geq \delta^+} \mathbf{E}_{U^\tau \sim P_\delta}$.

#### Note

While Theorem 4 guarantees that $p_{\delta^+}^{U^\tau}$ is an $\mathcal{F}_\tau$-measurable e-variable under $\mathcal{H}_{\delta \leq \delta_0}$ for every stopping time $\tau$, it does not imply worst-case growth-rate optimality (GROW) over $\delta \ge \delta^+$ for general data-dependent stopping times $\tau$. Even when each step satisfies the monotone likelihood ratio property, the stopped expected log-likelihood ratio $\delta \mapsto \mathbf{E}_\delta[\ln p_{\delta^+}^{U^\tau}]$ need not be minimized at $\delta = \delta^+$. Consequently, a convex mixture of stopped likelihood ratios indexed by parameters in $[\delta^+, 1)$ can remain a valid $\mathcal{F}_\tau$-measurable e-variable under $\mathcal{H}_{\delta \leq \delta_0}$ while achieving strictly larger worst-case expected log-growth over $\delta \ge \delta^+$.

#### Counterexample and Formalization

- **Counterexample (`Papers.arxiv_2502_04208.not_isGROW_stopped_bernoulli` in [`Optimality.lean`](Papers/arxiv_2502_04208/Optimality.lean))**: Take i.i.d. $\mathrm{Bernoulli}(\delta)$ observations $U_0, U_1, \dots$ on $\Delta = (0, 1)$ with $\delta_0 = 1/100$, $\delta^+ = 4/5$, and the bounded stopping time $\tau(\omega) = 1$ if $\omega_0 = \mathrm{true}$ and $\tau(\omega) = 3$ if $\omega_0 = \mathrm{false}$ ($\tau \le 3$). The likelihood-ratio process $L_\delta$ satisfies `IsFiltrationLikelihoodRatio` and `HasStepwiseMLRSufficiency`, yet the convex combination
  $$S'(\omega) := \frac{9}{10} L_{4/5,\tau}(\omega) + \frac{1}{10} L_{99/100,\tau}(\omega)$$
  belongs to `stoppedEVariableClass` for $\mathcal{H}_{\delta \le 1/100}$ and satisfies
  $$\inf_{\delta \in [4/5, 1)} \mathbf{E}_\delta[\ln L_{4/5,\tau}] < \inf_{\delta \in [4/5, 1)} \mathbf{E}_\delta[\ln S'].$$
- **Amended Statements (`Optimality.lean`)**:
  - `isGROW_fixedSample_of_sufficient_mlr`: For any fixed sample size $\tau \equiv n$, $\delta \mapsto \mathbf{E}_\delta[\ln p_{\delta^+}^{U^n}]$ is monotone on $\delta \ge \delta^+$ by stochastic dominance of the sufficient statistic $T_n$, so $p_{\delta^+}^{U^n}$ is GROW over $\mathcal{H}_{\delta \ge \delta^+}$.
  - `isGROW_stoppedValue_of_monotone`: For a general stopping time $\tau$, $p_{\delta^+}^{U^\tau}$ is GROW over $\mathcal{H}_{\delta \ge \delta^+}$ whenever $\delta \mapsto \mathbf{E}_\delta[\ln p_{\delta^+}^{U^\tau}]$ is monotone on $\delta \ge \delta^+$ (and integrable).

### 2. Rows vs. Columns of the Orthogonal-Complement Matrix $\mathbf{A}_n$ (Appendix B.2, line 440)

#### Compiled Claim

In Appendix B.2 (lines 439–442), the paper writes:

> where $\mathbf{A}_n$ is an $k \times n$ matrix whose columns form an orthonormal basis for the orthogonal complement of the column space of $\mathbf{Z}_n$. It follows that $\mathbf{A}_n \mathbf{A}_n^\top = \mathbf{I}_k$ and $\mathbf{A}_n^\top \mathbf{A}_n = \mathbf{I}_n - \mathbf{Z}_n(\mathbf{Z}_n^\top\mathbf{Z}_n)^\dagger\mathbf{Z}_n^\top$.

#### Discrepancy and Repair

Because $\mathbf{A}_n$ has dimensions $k \times n$ (with $k = n - r_n$), its $n$ columns lie in $\mathbb{R}^k$ (and cannot be orthonormal whenever $n > k$, i.e., $r_n \ge 1$). Rather, the $k$ *rows* of $\mathbf{A}_n$ (equivalently, the columns of $\mathbf{A}_n^\top$) form an orthonormal basis for $(\mathrm{col}(\mathbf{Z}_n))^\perp \subseteq \mathbb{R}^n$, which is what yields $\mathbf{A}_n \mathbf{A}_n^\top = \mathbf{I}_k$ and $\mathbf{A}_n^\top \mathbf{A}_n = \mathbf{I}_n - \mathbf{Z}_n(\mathbf{Z}_n^\top\mathbf{Z}_n)^\dagger\mathbf{Z}_n^\top$. In [`LinearRegressionGeometry.lean`](Papers/arxiv_2502_04208/LinearRegressionGeometry.lean), `compressionMat` is constructed accordingly so that `compressionMat_mul_transpose`, `transpose_compressionMat_mul_self_toEuclideanLin`, `transpose_compressionMat_mul_self_eq_one_sub_innerInverse`, and `transpose_compressionMat_mul_self_eq_one_sub_pinv` hold unconditionally.

### 3. Strictly Positive Variance Domain in the $\chi^2$-Test (Appendix B.1, Eq. (10))

In Appendix B.1, the concluding sentence states that Eq. (10) is a supermartingale under any generating variance $\sigma^2 \in [0, \sigma_0^2]$, while the section's standing assumption specifies $\sigma^2 > 0$. In [`ChiSquaredTest.lean`](Papers/arxiv_2502_04208/ChiSquaredTest.lean), `isTestSupermartingale_chiSqTest_of_le` is stated for $0 < \sigma \le \sigma_0$, excluding the degenerate boundary point $\sigma = 0$ where the Gaussian and scaled $\chi^2$ densities are not defined.

### 4. Constant-Diagonal Evaluation for Rademacher Observations (Appendix C)

In Appendix C (*No Free For All*, lines 639–650), when the scale-invariant $t$-test likelihood ratio $M_n^\delta$ is evaluated on discrete i.i.d. Rademacher ($\pm 1$) observations, the sample variance vanishes on the positive-probability constant events $Y_1 = \dots = Y_n \in \{+1, -1\}$ (where $t_n(U^n) = \pm\infty$). In [`SubGaussianFailure.lean`](Papers/arxiv_2502_04208/SubGaussianFailure.lean), the formalization uses the continuous spherical/radial-moment ratio `tTestLikRatio`, which agrees identically with the noncentral-$t$ density ratio off the constant diagonal (`tTestLikRatio_eq_noncentralTPDFReal_div`) and equals its continuous $\lim_{t \to \pm\infty}$ boundary values on $u = \pm 1$.

## Source & Attribution

- **Title**: *Supermartingales for One-Sided Tests: Sufficient Monotone Likelihood Ratios are Sufficient*
- **Author(s)**: Peter D. Grünwald, Wouter M. Koolen
- **Copyright**: Copyright © 2025 Peter D. Grünwald, Wouter M. Koolen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.04208 (`arXiv:2502.04208v2`); arXiv math.ST (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, propositions, lemmas, theorems, examples, and counterexamples in `arxivsubmission.tex` (`arXiv:2502.04208v2`) are formalized and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.

Two statement discrepancies and two boundary/domain conventions identified in the source preprint are documented in `## Formalization Notes`, together with compiling formal counterexamples and amended statements:

1. **Section 3 (lines 355–358)**: The assertion that Theorem 4 implies worst-case growth-rate optimality (GROW) of $p_{\delta^+}^{U^\tau}$ for *every* stopping time $\tau$ fails in general for data-dependent stopping times (counterexample in `not_isGROW_stopped_bernoulli`), while holding at fixed sample sizes (`isGROW_fixedSample_of_sufficient_mlr`) and whenever $\delta \mapsto \mathbf{E}_\delta[\ln L_\tau]$ is monotone on $\delta \ge \delta^+$ (`isGROW_stoppedValue_of_monotone`).
2. **Appendix B.2 (line 440)**: The compression matrix $\mathbf{A}_n \in \mathbb{R}^{k \times n}$ has orthonormal *rows* (equivalently, orthonormal columns of $\mathbf{A}_n^\top$) spanning $(\mathrm{col}(\mathbf{Z}_n))^\perp$, rather than orthonormal columns.
3. **Appendix B.1 (Eq. (10))**: The $\chi^2$ variance-test supermartingale is formalized on the non-degenerate variance domain $0 < \sigma \le \sigma_0$ matching the section's standing $\sigma^2 > 0$ assumption.
4. **Appendix C (lines 639–650)**: For discrete i.i.d. Rademacher observations, `tTestLikRatio` extends $M_n^\delta$ continuously to the positive-probability constant events $Y_1 = \dots = Y_n \in \{+1, -1\}$ via its radial-moment representation.

## Module Map

- [`Papers/arxiv_2502_04208.lean`](Papers/arxiv_2502_04208/): Root umbrella importing all 16 modules in `Papers.arxiv_2502_04208`.
- [`MLRFixedSample.lean`](Papers/arxiv_2502_04208/MLRFixedSample.lean): Monotone likelihood ratio property (`HasMLRProperty`, `HasMLRStatistic`, `statLR`), likelihood-ratio dominance, stochastic dominance, and fixed-sample one-sided e-variables (Section 1, Definition 1, Proposition 2, Appendix A).
- [`FiltrationSupermartingale.lean`](Papers/arxiv_2502_04208/FiltrationSupermartingale.lean): Filtration likelihood ratios (`IsFiltrationLikelihoodRatio`), simple-null test martingales (`isTestMartingale_of_filtrationLikelihoodRatio`), and stepwise MLR sufficiency supermartingale engine (`HasStepwiseMLRSufficiency`, `isTestSupermartingale_of_sufficient_mlr`).
- [`MixtureSupermartingale.lean`](Papers/arxiv_2502_04208/MixtureSupermartingale.lean): Prior mixture likelihood ratios (`mixtureStatLR`, `mixtureLR`), simple-null mixture test martingales, and one-sided composite-null mixture test supermartingales (Section 3).
- [`MainTheorem.lean`](Papers/arxiv_2502_04208/MainTheorem.lean): Coordinate elementary conditional-density model (`HasElementaryCondDensities`, `HasNeymanFisherSufficiency`, `HasCoordinateDensityLaw`), conditional MLR reduction (`condLR_eq_condStatLR`, `monotoneOn_condStatLR`), product-to-joint likelihood ratio identity, and main sequential test supermartingale theorems (`isTestSupermartingale_jointLRProcess_of_sufficient_mlr`, `isTestSupermartingale_prodCondStatLRProcess_of_sufficient_mlr`), plus a continuous Gaussian non-vacuity witness (`exists_gaussian_sufficient_mlr_witness`) (Section 2, Eq. (4), Lemma 3, Theorem 4).
- [`NoncentralTRadial.lean`](Papers/arxiv_2502_04208/NoncentralTRadial.lean): Polar integral representation of `TauCeti.Probability.noncentralTPDFReal`, exponential-radial moments `noncentralTRadialMoment`, and Bhowmik–King spherical nuisance-factor cancellation (`bhowmikKingPrefactor_mul_noncentralTPDFReal`).
- [`NoncentralTMLR.lean`](Papers/arxiv_2502_04208/NoncentralTMLR.lean): Proof of Kruskal's (1954) strict monotone likelihood ratio theorem for noncentral Student-$t$ densities (`strictMono_noncentralTPDFReal_div`, `monotone_noncentralTPDFReal_div`) and resulting stochastic dominance.
- [`StudentTTestMLR.lean`](Papers/arxiv_2502_04208/StudentTTestMLR.lean): Maximal scale invariants (`scaleInvariantObs`), scale-invariant $t$-statistic (`scaleInvTStat`), noncentral-$t$ law (`hasLaw_scaleInvTStat_of_iIndepFun`), sample-size-2 conditional likelihood ratio non-monotonicity (`not_monotoneOn_condLR_scaleInv`), and Neyman–Fisher sufficiency / MLR structure (Section 1 Example 1, Eq. (3), Section 2 Example 2).
- [`StudentTTest.lean`](Papers/arxiv_2502_04208/StudentTTest.lean): Exact polar marginal density integration for $U_i = Y_i / |Y_1|$, coordinate-density law compatibility (`hasCoordinateDensityLaw_scaleInv_of_iIndepFun`), sequential test supermartingale (`isTestSupermartingale_scaleInvTTest_of_iIndepFun`), and concrete i.i.d. Gaussian witness (`exists_scaleInvTTest_sufficient_mlr_witness`) (Section 2 Example 2, Eq. (6)).
- [`Optimality.lean`](Papers/arxiv_2502_04208/Optimality.lean): Growth-rate optimality (`IsGRO`), LOAVEV (`IsLOAVEV`), worst-case growth-rate optimality (`IsGROW`), null-enlargement monotonicity (`isGRO_enlarge_null`), mixture LOAVEV (`isLOAVEV_mixtureLR`), repaired GROW theorems (`isGROW_fixedSample_of_sufficient_mlr`, `isGROW_stoppedValue_of_monotone`), and the three-step Bernoulli stopping-time counterexample (`not_isGROW_stopped_bernoulli`) (Section 3, Eq. (9)).
- [`ChiSquaredTest.lean`](Papers/arxiv_2502_04208/ChiSquaredTest.lean): Translation-invariant differenced process `U_i = Y_i - Y_1`, empirical sum of squares `chiSqStat`, central $\chi^2$ law, MLR property, and one-sided test supermartingales in both variance directions (Appendix B.1, Eq. (10)).
- [`LinearRegressionGeometry.lean`](Papers/arxiv_2502_04208/LinearRegressionGeometry.lean): Orthogonal complement compression matrix $\mathbf{A}_n$, nestedness of residual projections across sample sizes, Gaussian decomposition of $\mathbf{A}_n Y^n$, and noncentral-$t$ distribution of $T_n = t_n(U_n)$ (Appendix B.2).
- [`LinearRegressionSpherical.lean`](Papers/arxiv_2502_04208/LinearRegressionSpherical.lean): Spherical polar density factorization on $S^{k_n - 1}$ (`linRegSpherePDFReal`, `map_sphereDirection_multivariateGaussian_eq_withDensity`, `map_linRegObsProcess_eq_withDensity_of_two_le`) and one-dimensional residual regime ($k_n = 1$, `stdNormalPosProb`, `map_linRegObsProcess_eq_of_finrank_one`) (Appendix B.2, Eq. (12)).
- [`LinearRegression.lean`](Papers/arxiv_2502_04208/LinearRegression.lean): Sequential linear-regression likelihood ratio process (`linRegStepLR`, `linRegLRProcess`), stepwise MLR sufficiency (`hasStepwiseMLRSufficiency_linReg`), test martingale at $\delta = \delta_0$, one-sided test supermartingale for $\delta \le \delta_0$, and specialization to the $t$-test at $d = 0, X_i = 1$ (Appendix B.2, Eq. (12)).
- [`AgnosticBernoulliMLR.lean`](Papers/arxiv_2502_04208/AgnosticBernoulliMLR.lean): Label-flip invariant coarsening $U_i = \mathbf{1}_{Y_i = Y_1}$, majority count statistic $T_n$, exact mixed second derivative $\frac{\partial^2}{\partial \theta \partial T_n} \ln f_\theta(u^n)$, and MLR property on $[1/2, 1]$ (Appendix B.3, Eq. (13)).
- [`AgnosticBernoulli.lean`](Papers/arxiv_2502_04208/AgnosticBernoulli.lean): Sequential coarsened Bernoulli law compatibility (`hasCoordinateDensityLaw_agnosticBernoulli`) and one-sided test supermartingales for both $\theta \le \theta_0 \le \theta^+$ and $\theta^+ \le \theta_0 \le \theta$ (Appendix B.3, Eq. (13)).
- [`SubGaussianFailure.lean`](Papers/arxiv_2502_04208/SubGaussianFailure.lean): Rademacher i.i.d. process (`rademacherSeqMeasure`, conditional sub-Gaussianity), spherical $t$-test likelihood ratio `tTestLikRatio`, fourth-order Taylor expansion $\mathbf{E}[M_n^\delta] = 1 + \frac{n-1}{6}\delta^4 + O(\delta^6)$, and proof that $M_n^\delta$ fails to be an e-variable, e-process, or test supermartingale for small $\delta > 0$ (Appendix C).

## Paper-to-Lean Correspondence

| Paper Item (`arXiv:2502.04208v2`) | Lean Declaration(s) (`Papers.arxiv_2502_04208`) |
|:--- |:--- |
| Section 1, Eq. (1)–(2): Past-conditional e-variables and simple-null test martingale | `IsFiltrationLikelihoodRatio`, `isTestMartingale_of_filtrationLikelihoodRatio` |
| Section 1, Definition 1: Monotone Likelihood Ratio Property | `HasMLRProperty`, `HasMLRStatistic`, `statLR` |
| Section 1, Proposition 2 & Appendix A: MLR implies fixed-sample e-variable | `isStochasticallyDominated_of_hasMLRStatistic`, `isEVariable_statLR_of_mlr`, `integral_statLR_le_one_of_mlr` |
| Section 1, Eq. (3): Non-monotonicity of conditional LR in $U_n$ for $t$-test ($n = 2$) | `not_monotoneOn_noncentralTPDFReal_div_scaleInvTStat_fin_two`, `not_monotoneOn_condLR_scaleInv` |
| Section 2, Eq. (4): Neyman–Fisher sufficiency factorization | `HasNeymanFisherSufficiency`, `condLR_eq_statLR_div_jointLR` |
| Section 2, Lemma 3: Conditional LR reduction and conditional MLR | `condLR_eq_condStatLR`, `monotoneOn_condStatLR` |
| Section 2, Theorem 4: Product coincidence and one-sided test supermartingale | `prod_condStatLR_eq_jointLR`, `isTestSupermartingale_jointLRProcess_of_sufficient_mlr`, `isTestSupermartingale_prodCondStatLRProcess_of_sufficient_mlr`, `isTestSupermartingale_of_sufficient_mlr` |
| Section 2, Example 2 (Eq. (5)–(6)): Scale-invariant one-sided Student-$t$ test | `scaleInvariantObs`, `scaleInvTStat`, `hasLaw_scaleInvTStat_of_iIndepFun`, `monotone_noncentralTPDFReal_div`, `isTestSupermartingale_scaleInvTTest_of_iIndepFun` |
| Section 3: Prior mixtures on $\{\delta \ge \delta_0\}$ | `mixtureStatLR`, `mixtureLR`, `isTestMartingale_mixture_of_filtrationLikelihoodRatio`, `isTestSupermartingale_mixture_of_sufficient_mlr` |
| Section 3, Eq. (9): GRO, LOAVEV, and composite-alternative GROW | `IsGRO`, `IsLOAVEV`, `IsGROW`, `isGRO_likelihoodRatio_simpleNull`, `isGRO_enlarge_null`, `isLOAVEV_mixtureLR`, `isGROW_fixedSample_of_sufficient_mlr`, `isGROW_stoppedValue_of_monotone`, `not_isGROW_stopped_bernoulli` |
| Appendix B.1, Eq. (10): Translation-invariant $\chi^2$-test for normal variance | `diffObs`, `chiSqStat`, `hasLaw_chiSqStat_div_sq_of_iIndepFun`, `isTestSupermartingale_chiSqTest_of_le`, `isTestSupermartingale_chiSqTest_of_ge` |
| Appendix B.2, Eq. (11)–(12): Linear regression with nuisance covariates and scale | `compressionMat`, `linRegObsProcess`, `linRegTStat`, `hasLaw_linRegTStat_of_iIndepFun`, `linRegSpherePDFReal`, `linRegLRProcess`, `isTestMartingale_linReg_at_null`, `isTestSupermartingale_linReg_of_le`, `linRegLRProcess_studentT_specialization` |
| Appendix B.3, Eq. (13): Label-agnostic Bernoulli test | `agnosticObs`, `agnosticStat`, `agnosticJointPMF`, `hasMLRProperty_agnosticStatDensity`, `isTestSupermartingale_jointLRProcess_agnosticBernoulli_of_le`, `isTestSupermartingale_prodCondStatLRProcess_agnosticBernoulli_of_le`, `isTestSupermartingale_jointLRProcess_agnosticBernoulli_of_ge`, `isTestSupermartingale_prodCondStatLRProcess_agnosticBernoulli_of_ge` |
| Appendix C (No Free For All): Sub-Gaussian Rademacher failure and fourth-order Taylor expansion | `rademacherSeqMeasure`, `hasCondSubgaussianMGF_rademacherCoord`, `tTestLikRatio`, `integral_tTestLikRatio_rademacher_sub_taylor_isBigO`, `not_isEVariable_tTestLikRatio_rademacher`, `not_isEProcess_tTestLikRatioProcess_rademacher`, `not_isTestSupermartingale_tTestLikRatioProcess_rademacher` |
