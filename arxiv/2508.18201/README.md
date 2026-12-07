# On Asymptotic Analysis of the Two-Stage Approach: Towards Data-Driven Parameter Estimation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean under standard Lean axioms of the definitions, lemmas, theorems, proofs, and
validation models from `arXiv:2508.18201v1`.

## Source & Attribution

- **Title**: *On Asymptotic Analysis of the Two-Stage Approach: Towards Data-Driven Parameter Estimation*
- **Author(s)**: Braghadeesh Lakshminarayanan, Cristian R. Rojas
- **Copyright**: Copyright © 2025 Braghadeesh Lakshminarayanan, Cristian R. Rojas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.18201 (`arXiv:2508.18201v1`); arXiv eess.SY (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2508.18201v1`
- **Mathematical coverage**:
  - **Section 2 (`Overview of the TS Estimator`)**: Decision-theoretic parameter estimation setup under squared Euclidean loss, frequentist risk, Bayes risk, posterior expected loss, posterior-mean Bayes optimality, the Two-Stage (TS) composite estimator framework, and the definitions of strong consistency (Definition 1) and asymptotic normality (Definition 2).
  - **Sections 3.0 & 3.1 (`Asymptotic Analysis of TS Estimator` & `Main Assumptions`)**: `1`-indexed order statistics via `TauCeti.orderStatistic`, empirical $\gamma_k$-quantiles at levels $\gamma_k = \frac{k}{n + 1}$ (Definition 3), first-stage quantile compression map $\boldsymbol{h}_N$, population $\gamma$-quantiles $q^{(\theta)}(\gamma) = \inf\{x \in \mathbb{R} : F_\theta(x) \ge \gamma\}$ (Definition 4) via `MeasureTheory.Measure.quantile` and `ProbabilityTheory.genInvCdf`, linear-in-features second-stage regression $\boldsymbol{g}(\boldsymbol{z}) = \boldsymbol{\beta}^{\top} \boldsymbol{J}(\boldsymbol{z})$, and Assumptions 1–6.
  - **Section 3.2 & Appendices A.1–A.3 (`Consistency of the TS Estimator`)**: Order-statistic counting characterizations, finite-sample Hoeffding exponential tail bounds for sample quantiles, connected-support strict-quantile criteria and Lemma 1 almost-sure convergence of empirical quantiles and the first-stage compression map, Lemma 2 continuous-mapping theorem for almost-sure convergence, second-stage ordinary least-squares estimator $\hat{\boldsymbol{\beta}}$ (Eqs. 15–16) and its normal-equation optimality, Theorem 1 iterated almost-sure convergence $\lim_{m \to \infty} \lim_{N \to \infty} \hat{\boldsymbol{\beta}} = \bar{\boldsymbol{\beta}}$, exact population coefficient recovery $\bar{\boldsymbol{\beta}} = \boldsymbol{\beta}^*$, and Theorem 2 strong consistency $\bar{\theta}_0 \xrightarrow{\mathrm{a.s.}} \theta_0$ in both scalar ($d = 1$) and multivariate ($d \ge 1$) settings, together with an intended-domain joint non-vacuity witness on a location-shifted Gaussian family.
  - **Section 3.3 & Appendix A.4 (`Asymptotic Normality of the TS estimator`)**: Empirical CDF moments and Central Limit Theorem (Eqs. 21–22), bimodal continuous-density counterexample for disconnected-support sample quantiles, Lemma 3 univariate Delta method at rate $N^b$, inverse-CDF derivative rule (Eq. 24), Delta-method asymptotic normality of $F_\theta^{-1}(F_N^{(\theta)}(x))$ (Eq. 25), Lemma 4 almost-sure comparison and Ghosh–Bahadur weak linear representation, unconditional univariate and general-$n$ sample quantile Central Limit Theorems (Eqs. 26–28) under both shared-sample (`tsFullQuantileCov`) and independent-subsample (`tsDiagonalQuantileCov`) regimes, and Theorem 3 / Remark 5 asymptotic normality of the Two-Stage estimator in both scalar and multivariate settings, together with an $n = 2, p = 2, d = 2$ Gaussian location-scale joint non-vacuity witness.
  - **Section 3.4, Section 4 & Appendix B (`Discussion on the Non i.i.d. Case`, `Numerical Validation`, & `Comparative experiment`)**: $\mathrm{ARX}(n_a, n_b)$ least-squares compression and non-i.i.d. consistency/normality transfer theorems, Gaussian signal-to-noise ratio (SNR) log-likelihood, score derivatives, genuine probabilistic Fisher information expectations and Cramér–Rao bound analysis, and Appendix B controlled nonlinear dynamical system, EKF augmented state-space model, positive-definite initial covariance matrices, and PEM objective.
- **Statement discrepancies**: Documented with compiling counterexamples and repaired statements in [Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

| Paper Section (`arXiv:2508.18201v1`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 2 & Sections 3.0–3.1 (Problem Statement, Definitions 1–4, Assumptions 1–6) | `Papers.arxiv_2508_18201.ProblemSetup` | `squaredLoss`, `estimatorRisk`, `posteriorExpectedLoss`, `posteriorMean`, `isMinOn_posteriorExpectedLoss_iff_eq_posteriorMean`, `tsCompositeEstimator`, `IsTSConsistent`, `IsTSAsymptoticallyNormal`, `quantileLevel`, `sampleOrderStat`, `sampleQuantile`, `firstStageCompression`, `populationQuantile`, `targetQuantileVec`, `secondStageModel`, `twoStageEstimator`, `IsLinearlyIdentifiable`, `HasInvertibleFeatureGram`, `HasStrictQuantileAt` |
| Section 3.2.1 & Appendix A.1 (Lemma 1) | `Papers.arxiv_2508_18201.QuantileConvergence` | `sampleOrderStat_le_iff_sum_indicator`, `le_sampleOrderStat_iff_sum_indicator`, `measure_iUnion_abs_sub_gt_le`, `measureReal_sampleQuantile_sub_gt_le_exp`, `measureReal_sampleQuantile_sub_lt_neg_le_exp`, `hasStrictQuantileAt_of_isConnected_support`, `tendsto_sampleQuantile_ae`, `tendsto_sampleQuantile_ae_of_isConnected_support`, `tendsto_firstStageCompression_ae` |
| Section 3.2.2, Part I (Lemma 2, Eqs. 15–16) | `Papers.arxiv_2508_18201.SecondStageOls` | `tendsto_comp_ae_of_continuous`, `tendsto_feature_firstStageCompression_ae`, `tsTrainingObjective`, `tsBetaHat`, `isMinOn_tsTrainingObjective_iff_eq_tsBetaHat`, `tsBetaHat_eq_empirical_inv_mulVec` |
| Section 3.2.2 & Appendix A.2 (Theorem 1, Eq. 19) | `Papers.arxiv_2508_18201.TrainingConvergence` | `tsPopulationGramMatrix`, `tsLimitBeta`, `tsMultivariateLimitBeta`, `tendsto_tsBetaHat_inner_limit_ae`, `tendsto_tsBetaHat_outer_limit_ae`, `tendsto_iterated_tsBetaHat_ae` |
| Section 3.2.2 & Appendix A.3 (Theorem 2) | `Papers.arxiv_2508_18201.Consistency` | `tsLimitBeta_eq_betaStar`, `tsMultivariateLimitBeta_eq_betaStar`, `tendsto_limitingTwoStageEstimator_ae`, `isTSConsistent_limitingTwoStageEstimator`, `tendsto_multivariateLimitingTwoStageEstimator_ae`, `exists_intended_domain_ts_consistency_witness` |
| Section 3.3, Part I (Lemmas 3–4) | `Papers.arxiv_2508_18201.EmpiricalQuantileClt` | `tsEmpiricalCdf`, `tendstoInDistribution_tsEmpiricalCdf`, `bimodalTentMeasure`, `not_tendsto_sampleQuantile_ae_bimodalTentMeasure`, `tendstoInDistribution_pow_mul_sub_of_hasDerivAt`, `hasDerivAt_populationQuantile`, `tendstoInDistribution_invCdf_tsEmpiricalCdf`, `tendsto_sampleQuantile_sub_invCdf_tsEmpiricalCdf_ae` |
| Section 3.3, Part II (Eq. 26) | `Papers.arxiv_2508_18201.BahadurRepresentation` | `tendsto_measureReal_bahadur_remainder`, `tendstoInDistribution_sampleQuantile`, `tendstoInDistribution_sampleQuantile_populationQuantile` |
| Section 3.3 & Appendix A.4, Part III (Eq. 28) | `Papers.arxiv_2508_18201.QuantileCovariance` | `tsDiagonalQuantileCov`, `tsFullQuantileCov`, `posSemidef_tsFullQuantileCov`, `posDef_tsFullQuantileCov`, `tsFullQuantileCov_ne_tsDiagonalQuantileCov_of_two_le`, `shared_sample_empiricalCdf_cov_pos`, `tendstoInDistribution_shared_sample_invCdf_vec`, `tsAsymptoticVariance`, `tsMultivariateAsymptoticCov`, `posDef_tsMultivariateAsymptoticCov`, `tendstoInDistribution_twoStageEstimator_of_firstStage` |
| Section 3.3 & Appendix A.4, Part IV (Eq. 27) | `Papers.arxiv_2508_18201.FirstStageQuantileClt` | `tendsto_measureReal_firstStageCompression_bahadur_remainder`, `tendstoInDistribution_firstStageCompression`, `tendstoInDistribution_firstStageCompression_fin_one`, `indepSubsampleFirstStageCompression`, `tendstoInDistribution_indepSubsampleFirstStageCompression` |
| Section 3.3 & Appendix A.4, Part V (Theorem 3, Remark 5) | `Papers.arxiv_2508_18201.TwoStageNormality` | `tendstoInDistribution_limitingTwoStageEstimator`, `isTSAsymptoticallyNormal_limitingTwoStageEstimator`, `tendstoInDistribution_limitingTwoStageEstimator_singleQuantile`, `tendstoInDistribution_indepSubsampleLimitingTwoStageEstimator`, `tendstoInDistribution_multivariateLimitingTwoStageEstimator`, `isTSMultivariateAsymptoticallyNormal_multivariateLimitingTwoStageEstimator`, `gaussianLocScaleModel`, `exists_intended_domain_ts_multivariate_normality_witness` |
| Section 3.4 (Non-i.i.d. Case) | `Papers.arxiv_2508_18201.ArxExtension` | `arxRegressorVec`, `arxDesignMatrix`, `arxLeastSquaresObjective`, `arxFirstStageCompression`, `isMinOn_arxLeastSquaresObjective_iff_eq_arxFirstStageCompression`, `tendsto_arxTsEstimator_ae`, `tendstoInDistribution_arxTsEstimator` |
| Section 4 (Numerical Validation, Eq. 31) | `Papers.arxiv_2508_18201.SnrValidation` | `snrObservation`, `snrParameter`, `snrVariance`, `snrLogLikelihoodSigmaSq`, `hasDerivAt_snrLogLikelihoodSigmaSq`, `hasDerivAt_snrLogLikelihoodTheta`, `integral_sq_snrScoreSigmaSq_eq`, `variance_snrSampleVariance_lt_inv_paperGaussianVarFisherInfo`, `integral_sq_snrScoreTheta_eq`, `trueSnrFisherInfo`, `paperSnrFisherInfo`, `snr_crb_discrepancy_at_paper_benchmark`, `snr_fisher_expectations_at_paper_benchmark` |
| Appendix B (Comparative Experiment) | `Papers.arxiv_2508_18201.DynamicalComparison` | `controlledSystemStep`, `ekfAugmentedStep`, `ekfAugmentedStep_proj_eq_controlledSystemStep`, `ekfLargeInitCov`, `ekfSmallInitCov`, `posDef_ekfLargeInitCov`, `posDef_ekfSmallInitCov`, `pemObjective` |
| Top-level umbrella | `Papers.arxiv_2508_18201` (`Papers/arxiv-2508.18201.lean`) | Re-exports all thirteen modules |

## Formalization Notes

This document records mathematical discrepancies, propagated regularity hypotheses, and modeling
notes encountered while formalizing the compiled source `main_rough.tex` of Braghadeesh
Lakshminarayanan and Cristian R. Rojas, *"On Asymptotic Analysis of the Two-Stage Approach:
Towards Data-Driven Parameter Estimation"*, `arXiv:2508.18201v1` (2025).

---

### 1. Connected-Support Hypothesis and Lower-Tail Hoeffding Bound in Lemma 1

- **Source location (`arXiv:2508.18201v1`)**: Section 3.2.1, Lemma 1 (`main_rough.tex`,
  lines 932–934) and Appendix A.1 (line 1589).
- **Statement in source**: Lemma 1 states that under Assumptions 1–2 (autonomous system and i.i.d.
  observations with continuous pdf $f_\theta$ and cdf $F_\theta$), for each $\gamma \in [0, 1]$
  and $\theta \in \Theta$, $y_{(\lfloor \gamma N \rfloor)}^{(\theta)} \xrightarrow{\mathrm{a.s.}}
  q^{(\theta)}(\gamma)$ as $N \to \infty$. In Appendix A.1 (line 1589), the proof explicitly
  invokes Assumption 6 (connected support of $F_\theta$) to deduce
  $F_\theta(q^{(\theta)}(\gamma) + \varepsilon) - \gamma > 0$, and then writes the lower-tail
  bound as
  $$\mathbb{P}\bigl(y_{(\lfloor \gamma N \rfloor)}^{(\theta)} - q^{(\theta)}(\gamma) <
  -\varepsilon\bigr) < \exp\!\bigl[-2 N \bigl(F(q^{(\theta)}(\gamma) + \varepsilon; \theta) -
  \gamma\bigr)^2\bigr].$$
- **Mathematical note**:
  1. Continuity of $f_\theta$ and $F_\theta$ alone (Assumptions 1–2) does not imply almost-sure
     convergence of sample quantiles when $F_\theta$ has a flat plateau of probability mass
     $\gamma$ (disconnected support). For example, the symmetric bimodal mixture supported on
     $[-3, -1] \cup [1, 3]$ with continuous tent density
     $f(x) = \frac{1}{2}\max(0, 1 - |x + 2|) + \frac{1}{2}\max(0, 1 - |x - 2|)$ has continuous
     pdf and continuous cdf with $F(x) = \frac{1}{2}$ on $[-1, 1]$ and median $q(1/2) = -1$, yet
     $\mathbb{P}(y_{(\lfloor N/2 \rfloor)} > 0) \to \frac{1}{2}$ by the Central Limit Theorem,
     so $y_{(\lfloor N/2 \rfloor)}$ fails to converge almost surely to $-1$. In addition, the
     boundary cases $\gamma \in \{0, 1\}$ require bounded support (e.g., for $\mathcal{N}(0, 1)$,
     $q(0) = -\infty$ and $q(1) = +\infty$ in $\overline{\mathbb{R}}$, whereas Lean's
     real-valued `populationQuantile` takes its default value $0$ outside $(0, 1)$).
  2. In the lower-tail Hoeffding bound on line 1589, the deviation term is
     $\gamma - F(q^{(\theta)}(\gamma) - \varepsilon; \theta) > 0$ (which holds for all
     $\gamma \in (0, 1)$ directly from the infimum definition of $q^{(\theta)}(\gamma)$) rather
     than $F(q^{(\theta)}(\gamma) + \varepsilon; \theta) - \gamma$.
- **Lean counterexample & repaired statements (`Papers/arxiv-2508.18201/QuantileConvergence.lean` & `EmpiricalQuantileClt.lean`)**:
  - `Papers.arxiv_2508_18201.bimodalTentMeasure` and
    `Papers.arxiv_2508_18201.not_tendsto_sampleQuantile_ae_bimodalTentMeasure`
    (`EmpiricalQuantileClt.lean`): construct a probability measure on $\mathbb{R}$ with continuous
    pdf `bimodalTentPdf` and continuous cdf `cdf bimodalTentMeasure` whose median at
    $\gamma = 1/2$ is $-1$, and prove that on the canonical i.i.d. product space
    `Measure.infinitePi`, the sample median `sampleQuantile (fun j : Fin N ↦ Y j ω) (quantileLevel 1 0)`
    does **not** converge almost surely to `populationQuantile (P.map (Y 0)) (quantileLevel 1 0)`.
  - `Papers.arxiv_2508_18201.hasStrictQuantileAt_of_isConnected_support`,
    `Papers.arxiv_2508_18201.tendsto_sampleQuantile_ae_of_isConnected_support`, and
    `Papers.arxiv_2508_18201.tendsto_firstStageCompression_ae_of_isConnected_support`
    (`QuantileConvergence.lean`): formalize Lemma 1 with the connected-support hypothesis
    (Assumption 6) and interior quantile levels $\gamma \in (0, 1)$.
  - `Papers.arxiv_2508_18201.measureReal_sampleQuantile_sub_lt_neg_le_exp`
    (`QuantileConvergence.lean`): formalizes the exact lower-tail Hoeffding bound with deviation
    $\gamma - F(q - \varepsilon)$.

---

### 2. Joint Asymptotic Covariance Matrix of Multiple Sample Quantiles and Asymptotic Normality Equations (Eqs. 27–28, Theorem 3)

- **Source location (`arXiv:2508.18201v1`)**: Section 3.3, Equations (27)–(28)
  (`main_rough.tex`, lines 1188–1198), Lemma 3 (`line 1148`),
  Slutsky transfer (`line 1182`), Theorem 3 (line 1204), and
  Appendix A.4 (line 1658).
- **Statement in source**: From the marginal asymptotic normality of each individual sample
  quantile
  $$\sqrt{N}\bigl(y_{(\lfloor \gamma_k N \rfloor)}^{(\theta)} - F_\theta^{-1}(\gamma_k)\bigr)
  \xrightarrow{d} \mathcal{N}\!\left(0, \frac{\gamma_k(1 - \gamma_k)}
  {(f_\theta(F_\theta^{-1}(\gamma_k)))^2}\right)$$
  and the assumption that $y_1^{(\theta)}, \ldots, y_N^{(\theta)}$ are i.i.d. with distribution
  $F_\theta$, Equations (27)–(28) write the joint asymptotic covariance matrix $\boldsymbol{\Sigma}$
  of the $n$-dimensional quantile vector
  $\sqrt{N}\bigl(\boldsymbol{h}_N(\boldsymbol{y}_N^{(\theta)}) -
  \boldsymbol{h}^{(\theta)}(\boldsymbol{\gamma}_n)\bigr)$ as the diagonal matrix
  $$\boldsymbol{\Sigma}_{\mathrm{diag}} = \mathrm{diag}\!\left(
  \frac{\gamma_1(1 - \gamma_1)}{(f_\theta(F_\theta^{-1}(\gamma_1)))^2}, \ldots,
  \frac{\gamma_n(1 - \gamma_n)}{(f_\theta(F_\theta^{-1}(\gamma_n)))^2}\right).$$
  In addition, Theorem 3 (line 1204) and Appendix A.4 (line 1658) state that
  $\nabla \boldsymbol{J}(\boldsymbol{h}^{(0)}) \in \mathbb{R}^{m \times n}$, where $m$ is the
  number of training parameter samples rather than the feature dimension $p$.
- **Mathematical note**:
  1. While the observations $y_1^{(\theta)}, \ldots, y_N^{(\theta)}$ are mutually independent,
     distinct order statistics $y_{(\lfloor \gamma_j N \rfloor)}^{(\theta)}$ and
     $y_{(\lfloor \gamma_k N \rfloor)}^{(\theta)}$ ($j < k$, $n \ge 2$) extracted from the
     *same* sample vector $\boldsymbol{y}_N^{(\theta)}$ are positively correlated. Specifically,
     for $q_j = F_\theta^{-1}(\gamma_j) \le q_k = F_\theta^{-1}(\gamma_k)$ with
     $F_\theta(q_j) = \gamma_j < \gamma_k = F_\theta(q_k)$, the indicator variables
     $\mathbf{1}\{y_i^{(\theta)} \le q_j\}$ and $\mathbf{1}\{y_i^{(\theta)} \le q_k\}$ satisfy
     $$\mathrm{Cov}\bigl(\mathbf{1}\{y_i^{(\theta)} \le q_j\},\,
     \mathbf{1}\{y_i^{(\theta)} \le q_k\}\bigr) = \min(\gamma_j, \gamma_k) - \gamma_j \gamma_k
     = \gamma_j(1 - \gamma_k) > 0.$$
     Consequently, on a single shared i.i.d. sample of size $N$, the $(j, k)$-entry of the joint
     asymptotic covariance matrix of the quantile vector is given by the Bahadur–Mosteller formula
     $$\bigl(\boldsymbol{\Sigma}_{\mathrm{full}}\bigr)_{j, k} =
     \frac{\min(\gamma_j, \gamma_k) - \gamma_j \gamma_k}
     {f_\theta(F_\theta^{-1}(\gamma_j))\,f_\theta(F_\theta^{-1}(\gamma_k))},$$
     which coincides with $\boldsymbol{\Sigma}_{\mathrm{diag}}$ on the diagonal ($j = k$, and
     hence as a matrix when $n = 1$) or when the $n$ sample quantiles are computed on $n$
     independent subsamples, but has strictly positive off-diagonal entries for $n \ge 2$ on a
     shared sample. The second-stage Delta-method propagation in Theorem 3,
     $$\Sigma_{\mathrm{TS}} = \bar{\boldsymbol{\beta}}^{\top} \nabla \boldsymbol{J}(\boldsymbol{h}^{(0)})
     \boldsymbol{\Sigma} \nabla \boldsymbol{J}(\boldsymbol{h}^{(0)})^{\top} \bar{\boldsymbol{\beta}},$$
     holds verbatim for any positive-semidefinite first-stage asymptotic covariance matrix
     $\boldsymbol{\Sigma}$ (both $\boldsymbol{\Sigma}_{\mathrm{full}}$ and
     $\boldsymbol{\Sigma}_{\mathrm{diag}}$).
  2. Since $\boldsymbol{J}\colon \mathbb{R}^n \to \mathbb{R}^p$ maps $n$ quantiles to $p$ features
     and $\bar{\boldsymbol{\beta}} \in \mathbb{R}^{p \times d}$, the Jacobian matrix
     $\nabla \boldsymbol{J}(\boldsymbol{h}^{(0)})$ has dimensions $p \times n$ rather than
     $m \times n$.
  3. Minor typographical notations in Section 3.3: Lemma 3 (line 1148) writes
     $N^b(g(x_N) - g(x)) \xrightarrow{d} g'(a)(x)$ with $x$ inside $g(\cdot)$ in
     place of $a$, and line 1182 invokes Slutsky's theorem from unscaled almost-sure convergence
     (whereas additive Slutsky transfer requires $\sqrt{N}$-scaled remainder convergence in
     probability, established unconditionally via Ghosh's weak Bahadur representation).
- **Lean counterexamples & repaired statements (`Papers/arxiv-2508.18201/EmpiricalQuantileClt.lean`, `BahadurRepresentation.lean`, `QuantileCovariance.lean`, `FirstStageQuantileClt.lean`, `TwoStageNormality.lean`)**:
  - `Papers.arxiv_2508_18201.shared_sample_empiricalCdf_cov_pos` (`QuantileCovariance.lean`):
    proves $(N : \mathbb{R}) \cdot \mathrm{cov}[F_N(q_j), F_N(q_k); P] = \gamma_j(1 - \gamma_k) > 0$
    for $j < k$ on a shared i.i.d. sample.
  - `Papers.arxiv_2508_18201.tsFullQuantileCov_offDiag_pos` and
    `Papers.arxiv_2508_18201.tsFullQuantileCov_ne_tsDiagonalQuantileCov_of_two_le`
    (`QuantileCovariance.lean`): prove that for $n \ge 2$ and positive quantile densities
    $f_\theta(q_k) > 0$, `tsFullQuantileCov n f_q ≠ tsDiagonalQuantileCov n f_q`.
  - `Papers.arxiv_2508_18201.tendsto_measureReal_bahadur_remainder` and
    `Papers.arxiv_2508_18201.tendstoInDistribution_sampleQuantile` (`BahadurRepresentation.lean`):
    prove Ghosh's $\sqrt{N}$-scaled weak Bahadur linear representation and the unconditional
    univariate sample quantile Central Limit Theorem.
  - `Papers.arxiv_2508_18201.tendstoInDistribution_firstStageCompression`,
    `Papers.arxiv_2508_18201.tendstoInDistribution_firstStageCompression_fin_one`, and
    `Papers.arxiv_2508_18201.tendstoInDistribution_indepSubsampleFirstStageCompression`
    (`FirstStageQuantileClt.lean`): establish the unconditional general-$n$ first-stage quantile
    vector CLT with covariance `tsFullQuantileCov n f_q` on a shared sample, and with
    `tsDiagonalQuantileCov n f_q` when $n = 1$ or on $n$ independent subsamples.
  - `Papers.arxiv_2508_18201.tendstoInDistribution_limitingTwoStageEstimator`,
    `Papers.arxiv_2508_18201.isTSAsymptoticallyNormal_limitingTwoStageEstimator`,
    `Papers.arxiv_2508_18201.tendstoInDistribution_indepSubsampleLimitingTwoStageEstimator`, and
    `Papers.arxiv_2508_18201.tendstoInDistribution_multivariateLimitingTwoStageEstimator`
    (`TwoStageNormality.lean`): formalize Theorem 3 and Remark 5 with Jacobian
    $D_J \in \mathbb{R}^{p \times n}$ (`Matrix (Fin p) (Fin n) ℝ`) for both shared-sample
    (`tsFullQuantileCov`) and independent-subsample (`tsDiagonalQuantileCov`) regimes.

---

### 3. Gaussian Variance Fisher Information, Reparameterized Fisher Information, and Cramér–Rao Bound in Section 4 (Eq. 31)

- **Source location (`arXiv:2508.18201v1`)**: Section 4, Equation (31) and surrounding display
  (`main_rough.tex`, lines 1280–1290).
- **Statement in source**: For the Gaussian signal-to-noise ratio (SNR) model
  $y_t \stackrel{\mathrm{i.i.d.}}{\sim} \mathcal{N}(\mu, \sigma^2)$ with $\theta = \mu^2 / \sigma^2$
  (so $\sigma^2(\theta) = \mu^2 / \theta$ and $\frac{\partial \sigma^2}{\partial \theta} =
  -\frac{\mu^2}{\theta^2}$), lines 1280–1290 write:
  $$I(\sigma^2) = \mathbb{E}\!\left[\left(\frac{\partial \log \mathbb{P}_{\boldsymbol{\theta}}
  (\boldsymbol{y}_N^{(\boldsymbol{\theta})})}{\partial \sigma^2}\right)^2\right]
  = \frac{N}{4(\sigma^2)^2},$$
  $$I(\theta) = I(\sigma^2) \cdot \left(\frac{\partial \sigma^2}{\partial \theta}\right)^{-2}
  = \frac{N}{4(\sigma^2)^2} \cdot \frac{\theta^4}{\mu^4} = \frac{N \theta^2}{4 \mu^4},$$
  $$\mathrm{CRB}(\theta) = \frac{1}{F(\theta)} = \frac{4 \mu^4}{N \theta^2}
  = \frac{4 \theta \mu^2}{N},$$
  and evaluate $\mathrm{CRB}(\theta) = \frac{4 \cdot 5 \cdot 5^2}{N} = \frac{500}{N}$ at
  $\theta_0 = 5$, $\mu = 5$.
- **Mathematical note**:
  1. Since $\mathrm{Var}[(y_t - \mu)^2] = 2(\sigma^2)^2$ for $y_t \sim \mathcal{N}(\mu, \sigma^2)$,
     the exact Fisher information for $\sigma^2$ from $N$ i.i.d. Gaussian observations is
     $I_{\mathrm{true}}(\sigma^2) = \frac{N}{2(\sigma^2)^2}$ rather than $\frac{N}{4(\sigma^2)^2}$
     (for instance, the sample variance $\hat{\sigma}_N^2 = \frac{1}{N}\sum_{t=1}^N (y_t - \mu)^2$
     is unbiased for $\sigma^2$ with variance $\frac{2(\sigma^2)^2}{N}$, which is strictly smaller
     than $\frac{4(\sigma^2)^2}{N}$).
  2. By the chain rule $\frac{\partial \ell_N}{\partial \theta} =
     \frac{\partial \ell_N}{\partial \sigma^2} \cdot \frac{\partial \sigma^2}{\partial \theta}$,
     reparameterizing Fisher information from $\sigma^2$ to $\theta$ multiplies $I(\sigma^2)$ by
     $\left(\frac{\partial \sigma^2}{\partial \theta}\right)^{+2} = \frac{\mu^4}{\theta^4}$ rather
     than $\left(\frac{\partial \sigma^2}{\partial \theta}\right)^{-2} = \frac{\theta^4}{\mu^4}$,
     yielding $I_{\mathrm{true}}(\theta) = \frac{N}{2\theta^2}$ (and $\frac{N}{4\theta^2}$ if
     starting from $\frac{N}{4(\sigma^2)^2}$).
  3. In the displayed Cramér–Rao bound chain on line 1289, the two expressions
     $\frac{4 \mu^4}{N \theta^2}$ and $\frac{4 \theta \mu^2}{N}$ are equal (for $N, \mu, \theta > 0$)
     if and only if $\theta^3 = \mu^2$; at the benchmark parameters $\theta_0 = 5$ and $\mu = 5$,
     $\mathrm{CRB}_{\mathrm{true}}(\theta_0) = \frac{2\theta_0^2}{N} = \frac{50}{N}$,
     $\frac{4 \mu^4}{N \theta_0^2} = \frac{100}{N}$, and $\frac{4 \theta_0 \mu^2}{N} = \frac{500}{N}$.
- **Lean counterexamples & repaired statements (`Papers/arxiv-2508.18201/SnrValidation.lean`)**:
  - `Papers.arxiv_2508_18201.hasDerivAt_snrLogLikelihoodTheta`: proves the exact chain-rule score
    derivative $\frac{\partial}{\partial \theta} \ell_N(\sigma^2(\theta); \boldsymbol{y}) =
    \frac{\partial \ell_N}{\partial \sigma^2}(\sigma^2(\theta)) \cdot
    \left(-\frac{\mu^2}{\theta^2}\right)$.
  - `Papers.arxiv_2508_18201.integral_sq_snrScoreSigmaSq_eq`,
    `Papers.arxiv_2508_18201.variance_snrSampleVariance_lt_inv_paperGaussianVarFisherInfo`, and
    `Papers.arxiv_2508_18201.integral_sq_snrScoreTheta_eq`: prove from Gaussian fourth moments that
    $\mathbb{E}[(\partial_{\sigma^2}\ell_N)^2] = \frac{N}{2(\sigma^2)^2}$, that
    $\mathrm{Var}[\hat{\sigma}_N^2] = \frac{2(\sigma^2)^2}{N} < \frac{4(\sigma^2)^2}{N}$, and that
    $\mathbb{E}[(\partial_\theta \ell_N)^2] = \frac{N}{2\theta^2}$.
  - `Papers.arxiv_2508_18201.chainRule_ne_paperSnrFisherInfo_of_ne`,
    `Papers.arxiv_2508_18201.paperSnrCrbReciprocal_eq_paperSnrCrbLinear_iff`,
    `Papers.arxiv_2508_18201.snr_crb_discrepancy_at_paper_benchmark`,
    `Papers.arxiv_2508_18201.snr_fisher_expectations_at_paper_benchmark`, and
    `Papers.arxiv_2508_18201.snr_crb_values_at_N_100`: formalize the exact reparameterization
    identities and benchmark evaluations at $\mu = 5, \theta_0 = 5, N = 100$.

---

### 4. Propagated Regularity Hypotheses in Theorems 1, 2, and 3

- **Theorem 1 (`Papers.arxiv_2508_18201.tendsto_iterated_tsBetaHat_ae`, `tendsto_tsBetaHat_outer_limit_ae`, `tendsto_tsBetaHat_inner_limit_ae` in `TrainingConvergence.lean`)**:
  While the source theorem cites only Assumptions 1–2 and Lemma 2, Appendix A.2's proof invokes
  Assumption 5 (invertibility of the population feature Gram matrix, formalized as
  `HasInvertibleFeatureGram`) and applies Lemma 1 to the synthetic training draws. The Lean
  formalization makes these propagated conditions explicit, together with connected support
  `IsConnected (Measure.support (P_model θ))` on the prior support `Θ` (`(P.map (θ_tilde 0)) Θᶜ = 0`),
  conditional i.i.d. disintegration (`ProbabilityTheory.condDistrib` equal to
  `Measure.infinitePi`), measurability of `θ ↦ targetQuantileVec n (P_model θ)`, and
  integrability of the Gram and cross-moment products (`h_int_gram`, `h_int_cross`).
- **Theorem 2 (`Papers.arxiv_2508_18201.tsLimitBeta_eq_betaStar`, `isTSConsistent_limitingTwoStageEstimator`, `isTSConsistent_multivariateLimitingTwoStageEstimator`, and `*_of_isConnected_support` variants in `Consistency.lean`)**:
  Formalized on the limiting coefficient `tsLimitBeta` / `tsMultivariateLimitBeta` with explicit
  propagation of Assumption 6 (`HasStrictQuantileAt` or `IsConnected (Measure.support (P_model θ₀))`),
  prior support `π Θᶜ = 0`, `HasInvertibleFeatureGram`, and feature-product integrability `h_int`.
- **Theorem 3 (`Papers.arxiv_2508_18201.tendstoInDistribution_limitingTwoStageEstimator`, `isTSAsymptoticallyNormal_limitingTwoStageEstimator`, `tendstoInDistribution_multivariateLimitingTwoStageEstimator`, `isTSMultivariateAsymptoticallyNormal_multivariateLimitingTwoStageEstimator` in `TwoStageNormality.lean`)**:
  In addition to continuous CDF, `Measurable J`, `π Θᶜ = 0`, `HasInvertibleFeatureGram`, and
  feature-product integrability, the distributional CLT requires strictly positive quantile
  densities `∀ k : Fin n, 0 < f_q k` (so the inverse-CDF derivative `(f_q k)⁻¹` is well-defined).
  Furthermore, the `IsTSAsymptoticallyNormal` / `IsTSMultivariateAsymptoticallyNormal` predicates
  require strict positive definiteness of the asymptotic variance/covariance (`0 < σ_sq` / `S.PosDef`),
  which holds under the explicit non-degeneracy conditions `D_Jᵀ *ᵥ β_star.ofLp ≠ 0` (scalar)
  and `Function.Injective (D_Jᵀ * B_star).mulVec` (multivariate).

---

### 5. Simplified `pemOneStepPredictor` in `DynamicalComparison.lean`

- **Source location (`arXiv:2508.18201v1`)**: Appendix B (`Comparative experiment: TS vs. EKF and PEM`).
- **Modeling note**: In `Papers/arxiv_2508_18201/DynamicalComparison.lean`, `pemOneStepPredictor`
  (`fun x₂_prev : ℝ ↦ x₂_prev`) is a simplified state-projection wrapper rather than a
  $\theta$-parameterized nonlinear predictor computed from the state-transition map
  `controlledSystemStep`; `pemObjective` sums the squared one-step prediction errors
  $\sum_{k \in \mathrm{Fin}\ N} (y_k - x^{(2)}_{k-1})^2$ against a supplied predicted-state
  trajectory `x₂_prev : Fin N → ℝ`.
