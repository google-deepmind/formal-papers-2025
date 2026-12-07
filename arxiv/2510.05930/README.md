# Carré du Champ Flow Matching (`arXiv:2510.05930v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical definitions, constructions, algorithms, propositions,
theorems, and appendices of Jacob Bamberger, Iolo Jones, Dennis Duncan, Michael M. Bronstein,
Pierre Vandergheynst, and Adam Gosztolai, *"Carré du champ flow matching: better
quality-generalisation tradeoff in generative models"* (`arXiv:2510.05930v2`).

All results in this formalization are proved **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no additional axioms, megatheorems, or external conjecture
hypotheses, and all declarations live inside `namespace Papers.arxiv_2510_05930`.

## Source & Attribution

- **Title**: *Carré du champ flow matching: better quality-generalisation tradeoff in generative models*
- **Author(s)**: Jacob Bamberger, Iolo Jones, Dennis Duncan, Michael M. Bronstein, Pierre Vandergheynst, Adam Gosztolai
- **Copyright**: Copyright © 2026 Jacob Bamberger, Iolo Jones, Dennis Duncan, Michael M. Bronstein, Pierre Vandergheynst, Adam Gosztolai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.05930 (`arXiv:2510.05930v2`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical content**:
  - **Sections 2–3 & Appendix C (Algorithms 1–2)**: standard affine flow matching (Eqs. (4)–(5)), CDC-FM conditional flows and covariances (Eqs. (8)–(9)), velocity inductive-bias covariance and tangent-projection limit, continuity equation (Eq. (2)), empirical Gaussian mixtures (Eqs. (7), (10)), weak convergence as $(t, \sigma_{\min}) \to (1, 0)$, nearest-neighbour memorisation ratio $M(y)$, quadratic regression loss marginalisation (Eq. (6), Lipman et al. 2023 Theorem 2) with exact Fréchet parameter-gradient equivalence, and expected Algorithm 1–2 objectives.
  - **Appendix A (Proposition 1)**: Bures optimal transport matrix $\mathbf{B}$, generalized conditional flow and Gaussian path between arbitrary covariances $S_0 \succ 0$ and $S_1 \succeq 0$ (Eqs. (13)–(14)), displacement geodesic property and uniqueness in $P_2$, closed-form squared Bures–Wasserstein distance, continuity equation, and specialization to CDC-FM.
  - **Appendix B (Theorem 1)**: naive Gaussian data augmentation loss equivalence (via Fubini disintegration and Leibniz parameter-gradient interchange, Eqs. (15)–(21)), exact path covariance discrepancy $2t(1-t)\Gamma^{1/2}$ on $(0,1)$, non-geodesicity in $P_2$ whenever $\Gamma \neq 0$, collapse to FM at $\Gamma = 0$, and rank-one `Fin 2` witnesses.
  - **Section 3.2, Appendix E (Theorem 2), & Appendix F**: variable-bandwidth diffusion kernel (Eq. (11)), Markov kernel and `bilinearCarreDuChamp` / `markovCarreDuChamp` bridges (Eq. (12)), Gaussian log-likelihood and KL optimality over $\mathbb{S}^d_{++}$ (with repaired positive-definiteness and finite-KL hypotheses), rank bounds and $k \le d$ singular/infinite-KL counterexamples, rescaling eigenvalue bounds (Eq. (33)), and reduced $k$-dimensional spectral and square-root identities.
  - **Section 3.1 & Appendix D (Proposition 2, Eqs. (22), (32))**: Gaussian log-density time derivative (Eq. (26)), repaired Fokker–Planck PDE (Eqs. (27)–(29)), CDC-FM conditional covariance derivative (Eq. (30)), Bayes marginalisation (Eq. (22)), the **marginal Fokker–Planck PDE** on `[0, 1)` and `(0, 1)` (under polynomial growth domination, `MemLp` fourth-moment/`L²` conditions, bounded covariance, and unconditional finite empirical mixtures, together with `marginalPath` and Bayes conditional-expectation identities), Dirichlet form and `bilinearCarreDuChamp` evaluation (Eq. (32)), and deterministic FM energy collapse.
  - **Appendix H**: Liouville variational determinant formula, spatial change of variables, instantaneous change of variables for CNF log-densities (Chen et al. 2019), and unbiased Gaussian Hutchinson trace estimation (Hutchinson 1989).
- **Non-theorem boundaries**: experimental benchmarks, neural-network architectures, dataset preprocessing (UMAP/FID), empirical runtime measurements, and plots (Section 4, Tables 1–6, Appendix G, Figures 2–6 and S1–S6) are empirical rather than mathematical theorems and are not formalized. Qualitative asymptotic claims in the prose (such as the leading-order expansion $\mathbf{I} - 2\Gamma^{1/2} + \Gamma \simeq \mathbf{I} - \Gamma$ and empirical $O(N \log N)$ nearest-neighbour indexing) are represented by the exact algebraic covariance identities and exact subspace-rank / eigenvalue-preservation theorems.
- **Statement discrepancies**: see [Formalization Notes](#formalization-notes) for documented source statement discrepancies, repairs, and compiling Lean counterexamples.

## Module Map

- [`Papers/arxiv_2510_05930.lean`](Papers/arxiv_2510_05930/): root umbrella re-exporting all ten modules.
- [`FlowMatching.lean`](Papers/arxiv_2510_05930/FlowMatching.lean): standard FM and CDC-FM conditional flows, probability paths, inductive-bias velocity covariance, continuity equations (`stdFlowContinuityEquation`, `cdcFlowContinuityEquation`), weak empirical-mixture convergence, memorisation ratio `nnRatio`, $L^2$ marginalisation (`fmLoss_marginalization_eq`, `hasFDerivAt_fmLoss_eq_marginal`, `fmCondObjective_eq_integral_stdCondPath`, `fderiv_fmCondObjective_eq_marginal`, `fderiv_cdcCondObjective_eq_marginal`), and Algorithms 1–2 (`fmCondObjective`, `cdcCondObjective`).
- [`DisplacementInterpolation.lean`](Papers/arxiv_2510_05930/DisplacementInterpolation.lean): Appendix A Proposition 1 (`arbitraryGaussian_displacement_geodesic`, `arbitraryGaussian_displacement_geodesic_unique`), `buresTransportMatrix`, `genCondFlow`, `genCondPath`, `wassersteinEDist_two_arbitraryGaussian_bures`, `genCondPath_continuityEquation`, and `cdcCondPath_isGeodesicSegment`.
- [`AugmentationSuboptimality.lean`](Papers/arxiv_2510_05930/AugmentationSuboptimality.lean): Appendix B Theorem 1 (`augLoss_eq_integral_augPointLoss`, `fderiv_augLoss_eq_marginal`, `exists_fderiv_augLoss_eq_marginalPath`), covariance gap (`cdcCondCov_sub_naiveAugCondCov`), path separation (`naiveAugCondPath_ne_cdcCondPath`), non-geodesicity (`naiveAugCondPath_not_isGeodesicSegment`), and L724 weight-swap check (`naiveAug_swap_weights_mean_ne`).
- [`CdcEstimation.lean`](Papers/arxiv_2510_05930/CdcEstimation.lean): Section 3.2 and Appendices E–F (`varBandwidthWeight`, `diffDiscreteKernel`, `localCdcMatrix`, `two_mul_markovCarreDuChamp_coord_eq`, `expectedGaussLogLik_le_optimal`, `klDiv_multivariateGaussian_covMatrix_le_right`, `klDiv_finset_supported_eq_top_of_posDef`, `counterexample_optimalGM_fin_two`, `cdcRescale_top_eigenvalue_eq`, `erratum_rescaling_div_four_counterexample`, `sqrt_liftSubspace_eq`, `eigenvalues₀_liftSubspace_castLE`, `exists_orthonormal_reduced_basis_localCdcMatrix`).
- [`FokkerPlanckDirichlet.lean`](Papers/arxiv_2510_05930/FokkerPlanckDirichlet.lean): Appendix D (`gaussDensityCoord`, `fokkerPlanckOperator_gaussDensityCoord`, `erratum_prop2_drift_sign_counterexample`, `hasDerivAt_cdcCondCov`, `cdcCondCov_fokkerPlanck`, `erratum_cdc_cov_deriv_factor_two_counterexample`, `bayesJointMeasure`, `bayes_condExp_density_eq`, `bilinearCarreDuChamp_secondOrder`, `dirichletForm_secondOrder`, `erratum_dirichlet_factor_half_counterexample`, `dirichletForm_cdc_fm_limit_zero`).
- [`MarginalFokkerPlanckKernel.lean`](Papers/arxiv_2510_05930/MarginalFokkerPlanckKernel.lean): Section 3.1 / Appendix D marginal density, drift, and diffusion carriers (`cdcCondKernel`, `cdcCondCovDeriv`, `marginalDensity`, `marginalDrift`, `marginalDiffusion`), measurability, symmetry, uniform spectral lower bounds (`cdcSqrtFactor_lower_of_nonneg`, `cdcSqrtFactor_lower_of_norm_le`, `cdcCondCov_uniform_bounds`), kernel/derivative bounds (`cdcCondKernel_le_of_lower`, `norm_cdcCondCovDeriv_le`), and PSD Frobenius bound (`norm_cfc_sqrt_sq_le_of_posSemidef`).
- [`MarginalFokkerPlanckBayes.lean`](Papers/arxiv_2510_05930/MarginalFokkerPlanckBayes.lean): positivity (`marginalDensity_pos`), cancellation identities (`marginalDrift_mul_marginalDensity`, `marginalDiffusion_mul_marginalDensity`), `marginalPath` and Bayes conditional-expectation equivalence (`marginalPath_cdcCondPath_eq_map_snd`, `bayes_marginalDrift_marginalDiffusion_eq`), and mixture/domination integrability helpers (`integrable_cdcCondKernel`, `integral_empiricalMeasure`).
- [`MarginalFokkerPlanckCalculus.lean`](Papers/arxiv_2510_05930/MarginalFokkerPlanckCalculus.lean): dominated first- and second-order spatial differentiation (`coordPartial_integral_cdcCondKernel`, `coordPartial_coordPartial_integral_cdcCondKernel`), conditional kernel time derivative and domination (`cdcCondKernelTimeDeriv`, `hasDerivAt_cdcCondKernel_of_lower`, `abs_cdcCondKernelTimeDeriv_le`, `cdcCondKernel_fokkerPlanck`), and one-sided `[0, 1)` dominated parametric integral (`hasDerivWithinAt_integral_Ico_of_deriv_le`).
- [`MarginalFokkerPlanck.lean`](Papers/arxiv_2510_05930/MarginalFokkerPlanck.lean): marginal Fokker–Planck PDE (Eq. (22), Section 3.1 and Appendix D) on `[0, 1)` and `(0, 1)` (`fokkerPlanckOperator_marginalDensity_eq_integral`, `marginalFokkerPlanck_hasDerivWithinAt_Ico`, `marginalFokkerPlanck_mem_Ioo`, `marginalFokkerPlanck_mem_Ioo_of_posSemidef_memLp`, `marginalFokkerPlanck_of_bdd`), unconditional/Bayes empirical PDEs (`marginalFokkerPlanck_empirical`, `marginalFokkerPlanck_empirical_bayes`), and non-vacuity witnesses (`marginalFokkerPlanck_gaussian_witness`, `marginalFokkerPlanck_empirical_fin2_witness`).
- [`NllHutchinson.lean`](Papers/arxiv_2510_05930/NllHutchinson.lean): Appendix H (`vecJacobianMatrix`, `vecDivergence`, `det_flowJacobian_eq_exp_integral_trace`, `log_abs_det_flowJacobian_eq_integral_trace`, `density_pushforward_eq`, `instantaneous_change_of_variables`, `exists_nontrivial_instantaneous_change_of_variables_witness`, `integral_hutchinsonEst_vecJacobian_eq_vecDivergence`).

## Verification

Run scoped verification from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2510_05930
lake exe axioms --module Papers.arxiv_2510_05930
```

## Formalization Notes

This section records statement discrepancies identified between the compiled LaTeX source of
*Carré du champ flow matching: better quality-generalisation tradeoff in generative models*
(`CDC-FM_iclr.tex`, `arXiv:2510.05930v2`) and the Lean 4
formalization under `namespace Papers.arxiv_2510_05930`, together with verified Lean
counterexamples and the repaired statements proved in full.

---

### 1. Theorem 2 (`CDC-FM_iclr.tex:905-918`, Appendix E)

### Discrepancy

Theorem 2 considers a transition kernel $P_{xy}$ on $\mathbb{R}^d$, defines $P_x$ as the empirical
probability measure supported on the $k$ nearest neighbours of $x$, assumes $P_x$ has finite
second moments, and asserts that:

1. the unique maximizer over $m \in \mathbb{R}^d$ and $\Sigma \in \mathbb{S}^d_{++}$ (positive
   definite matrices) of the expected Gaussian log-likelihood
   $\mathbb{E}_{Y \sim P_x}[\log \mathcal{N}(Y; m, \Sigma)]$ is
   $m^*(x) = \mathbb{E}_{Y \sim P_x}[Y]$ and
   $\Sigma^*(x) = \mathbb{E}_{P_x}[(Y - m^*)(Y - m^*)^\top]$; and
2. equivalently, $\mathcal{N}(m^*, \Sigma^*)$ uniquely minimizes
   $\mathrm{KL}(P_x \,\Vert\, \mathcal{N}(m, \Sigma))$.

Two additional hypotheses are required for these conclusions:

- **Positive definiteness of $\Sigma^*(x)$**: Because $P_x$ is supported on $k$ points, its
  centered covariance satisfies $\mathrm{rank}(\Sigma^*(x)) \le k - 1$
  (`Papers.arxiv_2510_05930.rank_localCdcMatrix_le_pred`,
  `Papers.arxiv_2510_05930.rank_covMatrix_sum_smul_dirac_le_pred`). Whenever $k \le d$ (which
  occurs in the paper's experiments and is assumed in the reduced-rank construction of
  Appendix F), $\Sigma^*(x)$ is singular (`Papers.arxiv_2510_05930.not_posDef_localCdcMatrix_of_card_le`)
  and does not lie in $\mathbb{S}^d_{++}$.
- **Finiteness of $\mathrm{KL}(P_x \,\Vert\, \mathcal{N}(m^*, \Sigma^*))$**: Because a $k$-NN
  empirical measure $P_x$ is finitely supported while every non-degenerate Gaussian on
  $\mathbb{R}^d$ ($d \ge 1$) is absolutely continuous with respect to Lebesgue measure (and assigns
  zero mass to finite sets), $P_x \not\ll \mathcal{N}(m, \Sigma)$ and hence
  $\mathrm{KL}(P_x \,\Vert\, \mathcal{N}(m, \Sigma)) = +\infty$ identically for every
  $(m, \Sigma)$ when $P_x$ has at least two distinct support points
  (`Papers.arxiv_2510_05930.klDiv_finset_supported_eq_top_of_posDef`,
  `Papers.arxiv_2510_05930.klDiv_rowStochasticKernel_eq_top_of_posDef`,
  `Papers.arxiv_2510_05930.klDiv_two_atoms_eq_top`). In this discrete regime, every
  $(m, \Sigma)$ achieves $+\infty$ and no unique KL minimizer exists.

### Verified Counterexample and Repair (`CdcEstimation.lean`)

- **Counterexample**: `Papers.arxiv_2510_05930.counterexample_optimalGM_fin_two` constructs a
  concrete 2-point uniform empirical transition measure $\mu$ on $\mathbb{R}^2$ satisfying
  `IsProbabilityMeasure μ` and `MemLp id 2 μ`, and proves both `¬ (TauCeti.covMatrix μ).PosDef`
  and `klDiv μ (multivariateGaussian m S) = ⊤` for every $m \in \mathbb{R}^2$ and every
  $2 \times 2$ matrix $S$.
- **Repaired Theorems**: Under the explicit hypothesis `(TauCeti.covMatrix P).PosDef`,
  `Papers.arxiv_2510_05930.expectedGaussLogLik_le_optimal` and
  `Papers.arxiv_2510_05930.expectedGaussLogLik_eq_optimal_iff` establish optimality and
  uniqueness over $m \in \mathbb{R}^\iota$ and $\Sigma \in \mathbb{S}^\iota_{++}$. Under the
  additional finite-KL hypothesis
  `klDiv P (multivariateGaussian (∫ y, y ∂P) (TauCeti.covMatrix P)) ≠ ⊤`,
  `Papers.arxiv_2510_05930.klDiv_multivariateGaussian_covMatrix_le_right` and
  `Papers.arxiv_2510_05930.klDiv_eq_klDiv_multivariateGaussian_covMatrix_right_iff` establish
  optimality and uniqueness for $\mathrm{KL}(P \,\Vert\, \mathcal{N}(m, \Sigma))$.

---

### 2. Rescaled Top-Eigenvalue Bound (`CDC-FM_iclr.tex:974-980`, Appendix E)

### Discrepancy

In Appendix E ("Rescaling the carré du champ matrix", `CDC-FM_iclr.tex:967-968`) and Eq. (33)
(`CDC-FM_iclr.tex:977`), the rescaling factor is defined as
$$c_i = \frac{1}{\lambda_1^i} \min\Bigl(\frac{\|x^{(i)} - \pi(x^{(i)})\|^2}{9},\, c_{\max}^2\Bigr),$$
so that each rescaled eigenvalue is bounded above by $\min(\|x^{(i)} - \pi(x^{(i)})\|^2 / 9,\, c_{\max}^2)$.
However, `CDC-FM_iclr.tex:980` states that the largest eigenvalue of the rescaled matrix is
$\min(\|x^{(i)} - \pi(x^{(i)})\|^2 / 4,\, c_{\max}^2)$, writing `/ 4` in place of `/ 9`.

### Verified Counterexample and Repair (`CdcEstimation.lean`)

- **Counterexample**: `Papers.arxiv_2510_05930.erratum_rescaling_div_four_counterexample` takes
  $\Gamma = \mathbf{I}_2$, $d_{\mathrm{nn}} = 3$, and $c_{\max} = 10$, and verifies that the top
  eigenvalue after rescaling by `cdcRescaleFactor 3 10 1` is $1 = \min(3^2 / 9,\, 10^2)$,
  which is strictly smaller than $\min(3^2 / 4,\, 10^2) = 9/4$.
- **Repaired Theorems**: `Papers.arxiv_2510_05930.cdcRescale_eigenvalue_le` and
  `Papers.arxiv_2510_05930.cdcRescale_top_eigenvalue_eq` prove the exact upper bound and top
  eigenvalue $\min(d_{\mathrm{nn}}^2 / 9,\, c_{\max}^2)$.

---

### 3. Fokker–Planck Drift Sign (Proposition 2, Eq. (29), `CDC-FM_iclr.tex:829,864`, Appendix D)

### Discrepancy

Proposition 2 (Eq. (24), `CDC-FM_iclr.tex:829`) and the conditional application (Eq. (29),
`CDC-FM_iclr.tex:864`) state the Fokker–Planck equation as
$$\frac{\partial}{\partial t} p_t(x) = \nabla \cdot (\dot{m}_t\, p_t(x)) + \frac{1}{2}\sum_{q,r} \partial_q \partial_r (\dot{\Sigma}_{t,qr}\, p_t(x)),$$
with a positive drift divergence term $+\nabla \cdot (\dot{m}_t p_t)$, whereas the continuity/diffusion
equation Eq. (22) (`CDC-FM_iclr.tex:810`) and the paper's own proof at Eq. (27)
(`CDC-FM_iclr.tex:849`) use $-\nabla \cdot (\dot{m}_t p_t(x)) = \dot{m}_t^\top \Sigma_t^{-1}(x - m_t) p_t(x)$.

### Verified Counterexample and Repair (`FokkerPlanckDirichlet.lean`)

- **Counterexample**: `Papers.arxiv_2510_05930.erratum_prop2_drift_sign_counterexample` checks
  the 1D Gaussian path $m_t = t$, $\Sigma_t = \mathrm{cdcCondCov}(1, t) = 1$ at $t = 0$, $x = 1$:
  $\partial_t p_t(1)\big|_{t=0} = +p_0(1)$, whereas $+\nabla \cdot (\dot{m}_0 p_0)(1) = -p_0(1) \neq +p_0(1)$.
- **Repaired Theorems**: `Papers.arxiv_2510_05930.fokkerPlanckOperator_gaussDensityCoord` and
  `Papers.arxiv_2510_05930.cdcCondCov_fokkerPlanck` establish the PDE using
  `ProbabilityTheory.fokkerPlanckOperator`, which carries the $-\nabla \cdot (\dot{m}_t p_t)$ sign
  consistent with `CDC-FM_iclr.tex:810` and `CDC-FM_iclr.tex:849`.

---

### 4. CDC-FM Conditional Covariance Time Derivative (`CDC-FM_iclr.tex:871`, Appendix D)

### Discrepancy

Eq. (30) (`CDC-FM_iclr.tex:871`) writes
$$\dot{\mathbf{\Sigma}}_t(x_1) = \bigl[(1-t)\mathbf{I} + t \widehat{\mathbf{\Gamma}}(x_1)^{1/2}\bigr]\bigl(\widehat{\mathbf{\Gamma}}(x_1)^{1/2} - \mathbf{I}\bigr),$$
omitting the factor of $2$ arising from differentiating the square
$\mathbf{\Sigma}_t^\Gamma(x_1) = [(1-t)\mathbf{I} + t \widehat{\mathbf{\Gamma}}(x_1)^{1/2}]^2$
(Eq. (8), `CDC-FM_iclr.tex:236`).

### Verified Counterexample and Repair (`FokkerPlanckDirichlet.lean`)

- **Counterexample**: `Papers.arxiv_2510_05930.erratum_cdc_cov_deriv_factor_two_counterexample`
  evaluates $\Gamma = 4 \mathbf{I}_1 \succ 0$ at $t = 0$ and proves
  `deriv (cdcCondCov Γ) 0 = 2 • 1 ≠ cdcSqrtFactor Γ 0 * (CFC.sqrt Γ - 1) = 1`.
- **Repaired Theorems**: `Papers.arxiv_2510_05930.hasDerivAt_cdcCondCov` proves
  $\dot{\mathbf{\Sigma}}_t^\Gamma = 2\bigl[(1-t)\mathbf{I} + t\widehat{\mathbf{\Gamma}}^{1/2}\bigr](\widehat{\mathbf{\Gamma}}^{1/2} - \mathbf{I})$,
  and `Papers.arxiv_2510_05930.cdcCondCov_fokkerPlanck` proves the resulting conditional
  Fokker–Planck equation with this diffusion tensor.

---

### 5. Dirichlet Form Factor `1/2` (Eq. (32), `CDC-FM_iclr.tex:890`, Appendix D)

### Discrepancy

Eq. (32) (`CDC-FM_iclr.tex:890`) defines the Dirichlet form via
$$\mathcal{E}(f,g) := \int_{\mathbb{R}^d} \Gamma(f,g)(x)\,dx := \frac{1}{2} \int_{\mathbb{R}^d} (L(fg) - fLg - gLf)\,dx = \int_{\mathbb{R}^d} \nabla f \cdot A_t(x) \nabla g\,dx.$$
When $L$ is the Kolmogorov backward generator adjoint to $L^*$ in Eq. (22)
(`CDC-FM_iclr.tex:810`), namely
$$(Lf)(x) = u_t(x) \cdot \nabla f(x) + \frac{1}{2}\sum_{q,r} A_t(x)_{qr}\, \partial_q\partial_r f(x),$$
the standard carré du champ $\Gamma_L(f,g) = \frac{1}{2}(L(fg) - fLg - gLf)$ equals
$\frac{1}{2}\nabla f(x) \cdot A_t(x)\nabla g(x)$, differing by a factor of $1/2$ from
$\nabla f(x) \cdot A_t(x)\nabla g(x)$ (matching the right-hand side of Eq. (32)
only when $L$ omits the $1/2$ in front of $A_t$, or when $\Gamma$ omits the outer $1/2$).

### Verified Counterexample and Repair (`FokkerPlanckDirichlet.lean`)

- **Counterexample**: `Papers.arxiv_2510_05930.erratum_dirichlet_factor_half_counterexample`
  instantiates `L = secondOrderGenerator (1 / 2) 0 (fun _ ↦ 1)` on `Fin 1` with $f(y) = y_0$ on
  $[0, 1]$, proving `bilinearCarreDuChamp L f f x = 1/2 ≠ 1` and
  `dirichletForm L μ f f = 1/2 ≠ 1 = ∫ ∇f · A ∇f`.
- **Repaired Theorems**: `Papers.arxiv_2510_05930.bilinearCarreDuChamp_secondOrder`,
  `Papers.arxiv_2510_05930.bilinearCarreDuChamp_secondOrder_half`, and
  `Papers.arxiv_2510_05930.dirichletForm_secondOrder` keep the second-order coefficient $c$
  explicit (giving $c\,\nabla f \cdot A \nabla g$, and $\frac{1}{2}\nabla f \cdot A \nabla g$ for
  $c = 1/2$).

---

### 6. Proof Weight-Order Typo in Theorem 1 (`CDC-FM_iclr.tex:724`, Appendix B)

### Discrepancy

In the proof of Theorem 1 (Appendix B), `CDC-FM_iclr.tex:724` writes
$X = t a + (1-t) b$ with $a \sim \mathcal{N}(0, \mathbf{I})$ and
$b \sim \mathcal{N}(x_1, \widehat{\mathbf{\Gamma}}(x_1))$ to justify
$\tilde{p}_t(\cdot \mid x_1) = \mathcal{N}(t x_1,\, (1-t)^2 \mathbf{I} + t^2 \widehat{\mathbf{\Gamma}}(x_1))$.
Relative to `CDC-FM_iclr.tex:669` ($(1-t) X_0 + t Z$) and `CDC-FM_iclr.tex:649,722`, the weights
$t$ and $1-t$ are swapped in `CDC-FM_iclr.tex:724`: $t a + (1-t) b$ has law
$\mathcal{N}((1-t)x_1,\, t^2\mathbf{I} + (1-t)^2\widehat{\mathbf{\Gamma}}(x_1))$.

### Verified Counterexample and Formalization (`AugmentationSuboptimality.lean`)

- **Verification**: `Papers.arxiv_2510_05930.map_naiveAug_swap_weights_gaussian`,
  `Papers.arxiv_2510_05930.naiveAug_swap_weights_mean_ne`, and
  `Papers.arxiv_2510_05930.exists_naiveAug_swap_weights_ne` prove the exact law of $t a + (1-t) b$
  and witness its separation from `naiveAugCondPath` whenever $t \neq 1/2$ and $x_1 \neq 0$, while
  `Papers.arxiv_2510_05930.map_naiveAug_prod_gaussian` proves the intended law
  `naiveAugCondPath` for $(1-t) a + t b$.

---

### Formalization Note

- **Bayes marginalization integrand (`CDC-FM_iclr.tex:884`, Appendix D)**: In prose justifying
  Eq. (22), `CDC-FM_iclr.tex:884` writes $\int F(x_1) p_t(x \mid x_1) p_1(x)\,dx_1$
  with $p_1(x)$ in place of $\nu(x_1)$. The formalization
  (`Papers.arxiv_2510_05930.bayes_condExp_density_eq` and
  `Papers.arxiv_2510_05930.bayes_condExp_cdcCondCov_eq` in `FokkerPlanckDirichlet.lean`) integrates
  over $x_1$ against the prior measure $\nu$.
