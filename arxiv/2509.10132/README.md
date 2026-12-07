# Cost-Free Personalization via Information-Geometric Projection in Bayesian Federated Learning

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory of **`arXiv:2509.10132v2`**, proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record boundary-case statement discrepancies noted while formalizing the compiled
LaTeX source of Nour Jamoussi, Giuseppe Serra, Photios A. Stavrou, and Marios Kountouris,
*"Cost-Free Personalization via Information-Geometric Projection in Bayesian Federated Learning"*
(`arXiv:2509.10132v2`, `main.tex`), together with the corresponding genuine-carrier counterexamples
and amended theorems proved in `Papers.arxiv_2509_10132` under standard Lean axioms.

### 1. Zero Personalization Radius `r_k = 0` in Theorem 1 (`main.tex:201–203`, `239–251`, `466`)

- **Compiled source statement**: Definition 1 (`main.tex:201–203`) defines the local sphere
  $\mathcal{S}_D(p_k, r_k) = \{q \in \mathcal{M} : D(q \| p_k) \le r_k\}$ for radii
  $r_k \in [0, \infty)$ (and Remark 1 at `main.tex:217–219` varies $r_k \in [0, D(p_g \| p_k)]$).
  Theorem 1 (`main.tex:239–251`) states that under Assumption 2, the
  projection solution $p_{g,k}$ equals the weighted barycenter $p^*_D(\{p_g, p_k\}, \{w_g, w_k\})$
  with $w_g = \frac{1}{\lambda + 1}$ and $w_k = \frac{\lambda}{\lambda + 1}$ for some finite $\lambda \in [0, \infty)$, justified in Appendix A
  (`main.tex:466`) by invoking Slater's condition on $\mathcal{S}_k$.
- **Boundary behavior**: At the endpoint $r_k = 0$ with $p_g \ne p_k$, $\mathcal{S}_D(p_k, 0) = \{p_k\}$
  has empty interior and admits no strict Slater point ($D(q \| p_k) \ge 0$ for all $q$), so the
  unique projection solution is $p_{g,k} = p_k$. However, for every finite $\lambda \in [0, \infty)$,
  $w_g = \frac{1}{\lambda + 1} > 0$, and on smooth divergences such as relative entropy and squared
  2-Wasserstein distance on the mean-field Gaussian family $\mathcal{Q}$, $p_k$ is not a
  $(w_g, w_k)$-barycenter for any finite $\lambda \in [0, \infty)$ (reflecting Remark 3 at
  `main.tex:258`, where $r_k \to 0$ corresponds to the limiting regime $\lambda \to \infty$, i.e.,
  boundary weights $(w_g, w_k) = (0, 1)$).
- **Formalized counterexamples and repairs**:
  - Counterexamples on `meanFieldFamily (Fin 1)` satisfying both Assumption 1 and Assumption 2:
    `Papers.arxiv_2509_10132.erratum_zero_radius_no_finite_lambda_klDiv` and
    `Papers.arxiv_2509_10132.erratum_zero_radius_no_finite_lambda_w2Sq` in
    [`ProjectionDuality.lean`](Papers/arxiv_2509_10132/ProjectionDuality.lean).
  - Amended theorems: `Papers.arxiv_2509_10132.projection_imp_twoPointBarycenter` and
    `Papers.arxiv_2509_10132.realProjection_iff_exists_lagrangianSaddle` establish finite
    $\lambda \in [0, \infty)$ for all $r_k > 0$ (as well as closed-form parametric versions
    `isProjectionSolution_w2PersonalizeGaussian_meanField_iff` and
    `exists_rklPersonalizeGaussian_isProjectionSolution_of_pos`), while
    `Papers.arxiv_2509_10132.projection_imp_simplex_barycenter` covers all $r_k \ge 0$ (including
    $r_k = 0$) using normalized boundary weights $(w_g, w_k)$ on the 2-simplex.

### 2. Solution-Set Equality Without Strict Convexity in Theorem 1 (`main.tex:230–251`)

- **Compiled source statement**: Assumption 2 (`main.tex:230–233`)
  requires $D(\cdot \| p)$ to be convex (not necessarily strictly convex) in its first argument, and
  Remark 2 (`main.tex:234–236`) includes the full family of Csiszár $f$-divergences. Theorem 1
  (`main.tex:239–251`) equates the solution of the projection problem with that of the weighted
  barycenter problem.
- **Boundary behavior**: When $D(\cdot \| p)$ is convex but not strictly convex (such as total
  variation $D_f$ with $f(t) = \frac{1}{2}\lvert t - 1\rvert$), every projection solution at
  $r_k > 0$ is indeed a $(w_g, w_k)$-barycenter for some $\lambda \in [0, \infty)$ (and conversely
  every $(w_g, w_k)$-barycenter $p^\star$ solves the projection problem at its own radius
  $r_k = D(p^\star \| p_k)$, as noted in Appendix A at `main.tex:453`), but the set of
  $(w_g, w_k)$-barycenters for that $\lambda$ can strictly contain infeasible distributions outside
  $\mathcal{S}_D(p_k, r_k)$.
- **Formalized counterexample and repairs**:
  - Counterexample on full-support Bernoulli probability laws on `Bool` under total-variation
    $f$-divergence at $r_k = 1/4$:
    `Papers.arxiv_2509_10132.erratum_nonstrict_convex_barycenter_strict_superset` in
    [`ProjectionDuality.lean`](Papers/arxiv_2509_10132/ProjectionDuality.lean).
  - Amended theorems: `Papers.arxiv_2509_10132.projection_imp_twoPointBarycenter` and
    `Papers.arxiv_2509_10132.twoPointBarycenter_imp_projection` formalize both inclusions under
    convexity alone, and `Papers.arxiv_2509_10132.projection_eq_twoPointBarycenter_of_unique`
    proves exact singleton coincidence whenever the weighted barycenter is unique (verified for
    both squared 2-Wasserstein and reverse-KL personalization on `meanFieldFamily`).

### 3. Powered vs. Unsquared Wasserstein Convexity in Remark 2 (`main.tex:234–236`)

- **Compiled source statement**: Remark 2 (`main.tex:234–236`) states that both $f$-divergences and
  the Wasserstein-$p$ distances are convex in both arguments (whereas `mathShorts.tex:19` defines
  `\W2` as the squared distance $W_2^2$, and `main.tex:695` instantiates $D = W_2^2$).
- **Boundary behavior**: On the convex set of Borel probability measures under linear mixtures
  $(1 - t)\mu_0 + t\mu_1$, $W_1$ and all $p$-th power transport divergences $W_p^p$ ($0 < p < \infty$)
  are jointly convex in both arguments, whereas the unsquared metric $W_p$ for $p > 1$ is not
  mixture-convex in its first argument (for $p = 2$ on $\mathbb{R}$,
  $W_2(\frac{1}{2}\delta_0 + \frac{1}{2}\delta_1, \delta_0) = 2^{-1/2} > \frac{1}{2} = \frac{1}{2}W_2(\delta_0, \delta_0) + \frac{1}{2}W_2(\delta_1, \delta_0)$).
- **Formalized counterexample and repairs**:
  - Counterexample: `Papers.arxiv_2509_10132.erratum_wasserstein_two_not_firstArgConvex` in
    [`ProjectionDuality.lean`](Papers/arxiv_2509_10132/ProjectionDuality.lean).
  - Amended theorems: `Papers.arxiv_2509_10132.isFirstArgConvex_fDiv`,
    `Papers.arxiv_2509_10132.isFirstArgConvex_wassersteinEDist_rpow`, and
    `Papers.arxiv_2509_10132.isFirstArgConvex_wassersteinEDist_one` in
    [`ProjectionDuality.lean`](Papers/arxiv_2509_10132/ProjectionDuality.lean).

### 4. Behavior of the Personalization Radius as `λ → 0⁺` in Remark 3 (`main.tex:257–259`)

- **Compiled source statement**: Remark 3 (`main.tex:257–259`) writes that as $\lambda \to 0$,
  $r_k \to \infty$, corresponding to the personalized posterior coinciding with the global
  posterior $p_g$.
- **Boundary behavior**: While every constraint threshold $r_k \ge D(p_g \| p_k)$ (including
  arbitrarily large $r_k \to \infty$) admits the multiplier $\lambda = 0$ with optimal projection
  $p_{g,k} = p_g$, the achieved local divergence $r_k(\lambda) = D(p^\star(\lambda) \| p_k)$ along
  the barycenter curve converges to the finite quantity $D(p_g \| p_k)$ as $\lambda \to 0^+$
  whenever $D(p_g \| p_k) < \infty$.
- **Formalized counterexample and repairs**:
  - Finite-limit witness on `meanFieldFamily (Fin 1)`:
    `Papers.arxiv_2509_10132.erratum_barycenter_radius_limit_zero_finite` in
    [`ProjectionDuality.lean`](Papers/arxiv_2509_10132/ProjectionDuality.lean).
  - Amended theorems: `Papers.arxiv_2509_10132.tendsto_global_div_zero_nhdsWithin` (convergence
    $D(p^\star(\lambda) \| p_g) \to 0$ as $\lambda \to 0^+$) and
    `Papers.arxiv_2509_10132.isProjectionSolution_global_of_le_radius` ($\lambda = 0$ optimality
    for all $r_k \ge D(p_g \| p_k)$).

### 5. Heterogeneous Vanishing Variances in the Reverse-KL Deterministic Limit (`main.tex:665`)

- **Compiled source statement**: Appendix D.2 (`main.tex:665`) remarks
  that both Wasserstein barycentric aggregation (WB) and reverse-KL barycentric aggregation (RKLB)
  reduce to simple arithmetic averaging in the deterministic limit when posterior variances vanish.
- **Boundary behavior**: Under squared 2-Wasserstein aggregation, the barycenter mean
  $\mu_{W_2} = \sum_{k=1}^N w_k \mu_k$ coincides identically with empirical arithmetic averaging,
  and $\mathcal{N}(\mu_{W_2}, \Sigma_{W_2}(\varepsilon))$ converges in $W_2$ to
  $\delta_{\sum_k w_k \mu_k}$ as $\varepsilon \to 0^+$ for arbitrary heterogeneous positive client
  scales $\sigma_k(\varepsilon) = \varepsilon \sigma_{0,k}$. By contrast, under reverse-KL
  aggregation, $\mu_{\mathrm{RKL}} = (\sum_k w_k \Sigma_k^{-1})^{-1} \sum_k w_k \Sigma_k^{-1} \mu_k$
  weights client means by relative precisions: when client variances vanish at heterogeneous rates
  $\Sigma_k(\varepsilon) = \varepsilon^2 \mathrm{diag}(\sigma_{0,k}^2)$ (for instance, two clients
  with $w = (\frac{1}{2}, \frac{1}{2})$, $\mu = (0, 1)$, and $\sigma_0 = (1, 2)$), the common factor
  $\varepsilon^{-2}$ cancels and $\mu_{\mathrm{RKL}}(\varepsilon) = \frac{1}{5} \ne \frac{1}{2}$ for
  every $\varepsilon \ne 0$, whereas under shared isotropic covariances $\Sigma_k = \sigma^2 I$,
  $\mu_{\mathrm{RKL}} = \sum_k w_k \mu_k$ and $\mathcal{N}(\mu_{\mathrm{RKL}}, \Sigma_{\mathrm{RKL}})$
  converges in $W_2$ to $\delta_{\sum_k w_k \mu_k}$ as $\sigma \to 0^+$.
- **Formalized counterexample and repairs**:
  - Counterexample on `meanFieldFamily (Fin 1)` for `κ = Fin 2`:
    `Papers.arxiv_2509_10132.erratum_rkl_heterogeneous_vanishing_variance_ne_eaaMean` in
    [`KLPersonalization.lean`](Papers/arxiv_2509_10132/KLPersonalization.lean).
  - Amended theorems: `Papers.arxiv_2509_10132.rklBaryMean_isotropic`,
    `Papers.arxiv_2509_10132.tendsto_rklBaryCov_isotropic`, and
    `Papers.arxiv_2509_10132.tendsto_wassersteinEDist_rklBaryGaussian_dirac_isotropic` in
    [`KLPersonalization.lean`](Papers/arxiv_2509_10132/KLPersonalization.lean) (together with heterogeneous WB convergence
    `Papers.arxiv_2509_10132.tendsto_wassersteinEDist_w2BaryGaussian_dirac` in
    [`WassersteinPersonalization.lean`](Papers/arxiv_2509_10132/WassersteinPersonalization.lean)).

### 6. Non-Commuting Covariance Matrices in Appendix E.1 Squared-Wasserstein Barycenters (`main.tex:695`)

- **Compiled source statement**: Unlike Section 3.2 (`main.tex:175–179`, which explicitly invokes
  Assumption 1 of diagonal covariances), Appendix E.1 (`main.tex:695`) states that for Gaussian
  distributions $\{\mathcal{N}(\mu_k, \Sigma_k)\}_{k=1}^N$, the $W_2^2$-barycenter is Gaussian with
  mean $\sum_{k=1}^N w_k \mu_k$ and closed-form covariance
  $\Sigma_{W_2^2} = (\sum_{k=1}^N w_k \Sigma_k^{1/2})^2$, without restating diagonal or pairwise
  commutativity of $\{\Sigma_k\}_{k=1}^N$.
- **Boundary behavior**: When the positive definite covariance matrices $\{\Sigma_k\}_{k=1}^N$
  pairwise commute ($\Sigma_j \Sigma_k = \Sigma_k \Sigma_j$, including all diagonal Gaussians under
  Assumption 1), $M = (\sum_{k=1}^N w_k \Sigma_k^{1/2})^2$ solves the Agueh–Carlier / Bures fixed-point
  equation $M = \sum_{k=1}^N w_k (M^{1/2} \Sigma_k M^{1/2})^{1/2}$ and yields the unique
  $W_2^2$-barycenter over all Borel probability measures. For non-commuting $2 \times 2$ positive
  definite covariances — such as $\Sigma_0 = \mathrm{diag}(1, 4)$ and
  $\Sigma_1 = \frac{1}{2}\begin{psmallmatrix} 5 & 3 \\ 3 & 5 \end{psmallmatrix}$ with equal weights
  $w = (\frac{1}{2}, \frac{1}{2})$ — the matrix $M = (\frac{1}{2}\Sigma_0^{1/2} + \frac{1}{2}\Sigma_1^{1/2})^2$
  has $\mathrm{tr}(M) = \frac{19}{4}$ whereas $\mathrm{tr}((M^{1/2}\Sigma_k M^{1/2})^{1/2}) = \sqrt{181/8} > \frac{19}{4}$,
  violating the Bures fixed-point equation and achieving a strictly larger weighted $W_2^2$ objective
  than the rescaled covariance $(\frac{723}{722})^2 M$.
- **Formalized counterexample and repairs**:
  - Counterexample on non-commuting $2 \times 2$ positive definite Gaussian laws:
    `Papers.arxiv_2509_10132.erratum_w2BaryCov_noncommuting_not_isDBarycenter` in
    [`WassersteinPersonalization.lean`](Papers/arxiv_2509_10132/WassersteinPersonalization.lean).
  - Amended theorems: `Papers.arxiv_2509_10132.isDBarycenter_w2BaryCov_prob_of_commute`,
    `Papers.arxiv_2509_10132.isDBarycenter_w2BaryCov_prob_of_commute_iff`, and
    `Papers.arxiv_2509_10132.isDBarycenter_w2BaryGaussian_prob_iff` in
    [`WassersteinPersonalization.lean`](Papers/arxiv_2509_10132/WassersteinPersonalization.lean).

## Source & Attribution

- **Title**: *Cost-Free Personalization via Information-Geometric Projection in Bayesian Federated Learning*
- **Author(s)**: Nour Jamoussi, Giuseppe Serra, Photios A. Stavrou, Marios Kountouris
- **Copyright**: Copyright © 2026 Nour Jamoussi, Giuseppe Serra, Photios A. Stavrou, Marios Kountouris (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.10132 (`arXiv:2509.10132v2`); Transactions on Machine Learning Research (TMLR), 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, optimization problems, aggregation operators, duality theorems,
closed-form Gaussian barycenter and projection formulas, forward-KL mixture-of-experts and
moment-projection identities, and statement-boundary counterexamples from Sections 3–4 and
Appendices A, D.2, E.1, and F of `arXiv:2509.10132v2` are formalized in
`namespace Papers.arxiv_2509_10132` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no imported megatheorems or external hypotheses.

Empirical neural-network experiments, dataset partition simulations, Wilcoxon signed-rank p-value
matrices, and accuracy/ECE/NLL benchmark tables and plots in Section 5 and Appendices B, C, D.2
(experimental observations), and E.2 are empirical evaluations rather than mathematical theorems.

## Module Structure

- [`Papers/arxiv_2509_10132/Defs.lean`](Papers/arxiv_2509_10132/Defs.lean): Normalized Bayes posteriors (`bayesPosterior`),
  negative Evidence Lower Bound (`negELBO`), finiteness of posterior KL divergence
  (`klDiv_bayesPosterior_ne_top`), exact equivalence of variational minimizers in both real-valued
  and `ℝ≥0∞`-valued form (`isMinOn_klDiv_bayesPosterior_iff_isMinOn_negELBO`,
  `isMinOn_klDiv_bayesPosterior_ennreal_iff_isMinOn_negELBO`), and a non-degenerate witness
  (`exists_bayesPosterior_negELBO_witness`); the mean-field Gaussian variational family
  (`meanFieldCov`, `meanFieldGaussian`, `meanFieldFamily`), coordinatewise independence
  (`indepFun_meanFieldGaussian`), and parameter identifiability (`meanFieldGaussian_inj`); EAA,
  squared-Wasserstein-2, and reverse-KL aggregation operators (`eaaGaussian`, `w2BaryGaussian`,
  `rklBaryGaussian`) and the IVON variance–Hessian bijection (`ivonVariance`, `ivonHessian`); and
  local divergence spheres (`localSphere`, `realLocalSphere`), constrained projections
  (`IsProjectionSolution`, `IsRealProjectionSolution`), weighted `D`-barycenters (`barycenterObj`,
  `IsDBarycenter`), personalization weights (`globalWeight`, `localWeight`), and first-argument
  convexity (`IsFirstArgConvex`).
- [`Papers/arxiv_2509_10132/ProjectionDuality.lean`](Papers/arxiv_2509_10132/ProjectionDuality.lean): Differentiable KKT
  and Lagrangian saddle-point equivalence on convex vector-space domains
  (`realProjection_iff_exists_lagrangianSaddle`, `realProjection_iff_exists_isKKTPairOn`,
  `strongDuality_of_isLagrangianSaddleOn_realLocalSphere`, `weighted_stationarity_iff_isRealTwoPointBarycenter`)
  with a non-degenerate joint witness (`exists_realConvexKKT_witness`); general measure-space
  projection–barycenter duality under `IsFirstArgConvex` for positive radii `r_k > 0`
  (`projection_imp_twoPointBarycenter`, `twoPointBarycenter_imp_projection`,
  `projection_eq_twoPointBarycenter_of_unique`) and extended simplex boundary weights covering
  `r_k ≥ 0` (`projection_imp_simplex_barycenter`) with a non-degenerate joint witness
  (`exists_extendedProjectionDuality_witness`); joint convexity of Csiszár `f`-divergences and
  `p`-th power Wasserstein divergences (`fDiv_smul_add_smul_le_add`, `isFirstArgConvex_fDiv`,
  `isFirstArgConvex_klDiv`, `isFirstArgConvex_wassersteinEDist_rpow`); multiplier–radius
  monotonicity and asymptotic `O(1/λ)` / `O(λ)` bounds (`twoPointBarycenter_mono_lambda`,
  `toReal_local_div_le_div_lambda`, `tendsto_local_div_zero_atTop`,
  `tendsto_global_div_zero_nhdsWithin`); and compiling boundary counterexamples documented in
  `## Formalization Notes`.
- [`Papers/arxiv_2509_10132/WassersteinPersonalization.lean`](Papers/arxiv_2509_10132/WassersteinPersonalization.lean):
  Closed-form squared 2-Wasserstein divergence on mean-field Gaussians (`w2SqDiv_meanFieldGaussian`),
  matrix square-root consistency (`w2BaryCov_meanFieldCov`), global `N`-client optimality and
  uniqueness of `w2BaryGaussian` over `meanFieldFamily` and all Borel probability measures
  (`isDBarycenter_w2BaryGaussian_meanField_iff`, `isDBarycenter_w2BaryGaussian_prob_iff`) as well as
  commuting positive-definite Gaussian covariances (`isDBarycenter_w2BaryCov_prob_of_commute_iff`),
  exact closed-form personalization multiplier `λ = √(W₂²(p_g, p_k) / r_k) - 1`
  (`isProjectionSolution_w2PersonalizeGaussian_meanField_iff`,
  `isProjectionSolution_w2PersonalizeGaussian_prob`), constant-speed 2-Wasserstein geodesic
  additivity (`wassersteinEDist_w2PersonalizeGaussian_add`), vanishing-variance deterministic limit
  (`tendsto_wassersteinEDist_w2BaryGaussian_dirac`), a bivariate intended-domain witness
  (`exists_fin2_w2Personalization_witness`), and a non-commuting $2 \times 2$ covariance
  counterexample (`erratum_w2BaryCov_noncommuting_not_isDBarycenter`).
- [`Papers/arxiv_2509_10132/KLPersonalization.lean`](Papers/arxiv_2509_10132/KLPersonalization.lean): Positive definiteness
  of reverse-KL precision and covariance matrices (`posDef_rklBaryPrecision`, `posDef_rklBaryCov`),
  mean-field closure (`rklBaryGaussian_mem_meanFieldFamily`), exact weighted Pythagorean identity
  and global uniqueness of `rklBaryGaussian` over all Borel probability measures and over
  `meanFieldFamily` (`barycenterObj_klDiv_multivariateGaussian_eq_add`,
  `isDBarycenter_rklBaryGaussian_prob_iff`, `isDBarycenter_rklBaryGaussian_meanFieldFamily_iff`),
  closed-form reverse-KL personalization existence and uniqueness for every `r_k > 0`
  (`exists_rklPersonalizeGaussian_isProjectionSolution_of_pos`), measure-level 2-Wasserstein
  convergence to `Measure.dirac (eaaMean w μ)` in the isotropic vanishing-variance limit
  (`rklBaryMean_isotropic`, `tendsto_wassersteinEDist_rklBaryGaussian_dirac_isotropic`), and a
  heterogeneous vanishing-variance counterexample
  (`erratum_rkl_heterogeneous_vanishing_variance_ne_eaaMean`).
- [`Papers/arxiv_2509_10132/ForwardKLMerging.lean`](Papers/arxiv_2509_10132/ForwardKLMerging.lean): Forward-KL
  mixture-of-experts Pythagorean identity, global uniqueness over Borel probability measures, and
  Markov-kernel predictive marginalization (`barycenterObj_fklDiv_eq_add_klDiv`,
  `isDBarycenter_fklDiv_prob_iff`, `comp_fklMixture`); general reverse-KL log-opinion pool (Product
  of Experts) global optimality and exponential-family natural-parameter averaging without extra
  integrability or normalization hypotheses (`logOpinionPool`,
  `barycenterObj_klDiv_eq_add_logOpinionPool`, `isDBarycenter_logOpinionPool_prob_iff`,
  `logOpinionPool_expFamily`, `isDBarycenter_expFamily_prob_iff`) together with a concrete
  exponential-family witness (`exists_expFamily_logOpinionPool_witness`); non-Gaussianity of the
  exact forward-KL mixture of distinct Gaussians (`not_isGaussian_fklGaussianMixture`,
  `fklGaussianMixture_ne_multivariateGaussian`); moment-matching Gaussian approximation
  (`fklApproxMean`, `fklApproxCov`) and unique optimality among nondegenerate multivariate
  Gaussians (`isGaussianIProjection_fklApprox_iff`, `isDBarycenter_fklDiv_nondegGaussian_iff`);
  off-diagonal correlation and loss of coordinatewise statistical independence for heterogeneous
  mean-field inputs (`fklApproxCov_meanFieldCov_apply_of_ne`, `fklApproxGaussian_notMem_meanFieldFamily`,
  `not_indepFun_fklApproxGaussian`); and a bivariate witness (`exists_bivariate_rkl_and_fkl_witness`).
