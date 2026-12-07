# Subspace Splitting Fast Sampling from Gaussian Posterior Distributions of Linear Inverse Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Daniela Calvetti and Erkki Somersalo, *Subspace Splitting Fast Sampling from Gaussian Posterior Distributions of Linear Inverse Problems* (`arXiv:2502.05703v1`, 2025).

## Formalization Notes

The notes below record typographical discrepancies identified in the compiled LaTeX source `FastGaussianSampler.tex` (`arXiv:2502.05703v1`, 2025-02-08) during formalization. Each entry cites the exact compiled location, states the corrected mathematical expression formalized in Lean 4, and references a compiling counterexample on genuine positive-definite and Euclidean carriers in [`Errata.lean`](Papers/arxiv_2502_05703/Errata.lean).

### 1. Likelihood quadratic form in the Bayes posterior display (`FastGaussianSampler.tex`, line 176)

- **Printed formula**:
  $$\pi_{x\mid b}(x\mid b) \propto \exp\left( - \frac{1}{2} (x-x_0)^{\mathsf{T}} \mathsf{\Gamma}^{-1} (x - x_0) - \frac{1}{2} (b - \mathsf{A} x)^{\mathsf{T}}\mathsf{\Sigma}^{-1}(x - \mathsf{A} x)\right).$$
- **Note**: The rightmost factor in the likelihood exponent is printed as $(x - \mathsf{A} x)$ instead of $(b - \mathsf{A} x)$ (which is dimensionally ill-typed whenever $m \neq n$, and fails even when $m = n$).
- **Corrected statement & counterexample**: The likelihood quadratic form is $(b - \mathsf{A} x)^{\mathsf{T}}\mathsf{\Sigma}^{-1}(b - \mathsf{A} x)$ (formalized in [`PosteriorMap.lean`](Papers/arxiv_2502_05703/PosteriorMap.lean), `multivariateGaussianPDFReal_prior_mul_likelihood`; counterexample for $m = n = 1$, $\mathsf{A} = 1$, $\mathsf{\Sigma} = 1$, $b = 2$, $x = 1$ in [`Errata.lean`](Papers/arxiv_2502_05703/Errata.lean), `erratum_bayes_display_counterexample`).

### 2. Cholesky factor transpose in direct covariance sampling (`FastGaussianSampler.tex`, line 196)

- **Printed formula**: Given $\mathsf{C} = \mathsf{R}^{\mathsf{T}} \mathsf{R}$ and $w^{(j)} \sim \mathcal{N}(0, \mathsf{I}_n)$,
  $$x^{(j)} = \mathsf{R}^{-\mathsf{T}} w^{(j)} + \mu.$$
- **Note**: When $\mathsf{C} = \mathsf{R}^{\mathsf{T}} \mathsf{R}$, the random vector $\mathsf{R}^{-\mathsf{T}} w^{(j)} + \mu$ has covariance $\mathsf{R}^{-\mathsf{T}} \mathsf{R}^{-1} = (\mathsf{R}^{\mathsf{T}}\mathsf{R})^{-1} = \mathsf{C}^{-1}$ rather than $\mathsf{C}$.
- **Corrected statement & counterexample**: Using $x^{(j)} = \mathsf{R}^{\mathsf{T}} w^{(j)} + \mu$ yields covariance $\mathsf{R}^{\mathsf{T}} \mathsf{R} = \mathsf{C}$ (formalized in [`BayesAndRto.lean`](Papers/arxiv_2502_05703/BayesAndRto.lean), `hasLaw_cholesky_transpose_mul`; counterexample for $n = 1$, $\mathsf{C} = [4]$, $\mathsf{R} = [2]$ in [`Errata.lean`](Papers/arxiv_2502_05703/Errata.lean), `erratum_cholesky_cov_counterexample`).

### 3. Precision factor inverse in direct precision sampling (`FastGaussianSampler.tex`, line 209)

- **Printed formula**: Given $\mathsf{P} = \mathsf{C}^{-1} = \mathsf{G}^{\mathsf{T}} \mathsf{G}$ and $w^{(j)} \sim \mathcal{N}(0, \mathsf{I}_n)$,
  $$x^{(j)} = \mathsf{G} w^{(j)} + \mu.$$
- **Note**: The random vector $\mathsf{G} w^{(j)} + \mu$ has covariance $\mathsf{G} \mathsf{G}^{\mathsf{T}}$ rather than $\mathsf{C} = \mathsf{G}^{-1} \mathsf{G}^{-\mathsf{T}}$.
- **Corrected statement & counterexample**: Using $x^{(j)} = \mathsf{G}^{-1} w^{(j)} + \mu$ yields covariance $\mathsf{G}^{-1} \mathsf{G}^{-\mathsf{T}} = \mathsf{C}$ (formalized in [`BayesAndRto.lean`](Papers/arxiv_2502_05703/BayesAndRto.lean), `hasLaw_precisionFactor_inv_mul`; counterexample for $n = 1$, $\mathsf{P} = [4]$, $\mathsf{G} = [2]$, $\mathsf{C} = [1/4]$ in [`Errata.lean`](Papers/arxiv_2502_05703/Errata.lean), `erratum_precision_factor_counterexample`).

### 4. Prior-mean centering in the Woodbury posterior mean (`FastGaussianSampler.tex`, line 219, Eq. (7))

- **Printed formula**:
  $$\mu = x_0 + \mathsf{\Gamma} \mathsf{A}^{\mathsf{T}}\big( \mathsf{A} \mathsf{\Gamma} \mathsf{A}^{\mathsf{T}} + \mathsf{\Sigma} \big)^{-1} b.$$
- **Note**: The data residual omits $-\mathsf{A} x_0$ when $x_0 \neq 0$.
- **Corrected statement & counterexample**: The Woodbury posterior mean is $\mu = x_0 + \mathsf{\Gamma} \mathsf{A}^{\mathsf{T}}\big( \mathsf{A} \mathsf{\Gamma} \mathsf{A}^{\mathsf{T}} + \mathsf{\Sigma} \big)^{-1} (b - \mathsf{A} x_0)$ (formalized in [`PosteriorMap.lean`](Papers/arxiv_2502_05703/PosteriorMap.lean), `posteriorMean_eq_woodbury`; counterexample for $m = n = 1$, $\mathsf{A} = \mathsf{\Gamma} = \mathsf{\Sigma} = 1$, $x_0 = b = 1$ in [`Errata.lean`](Papers/arxiv_2502_05703/Errata.lean), `erratum_woodbury_mean_counterexample`).

### 5. Parenthesization in the centered RTO error expansion (`FastGaussianSampler.tex`, line 270, Eq. (10))

- **Printed formula**:
  $$x^j - \overline{x} = \mathsf{C}\mathsf{A}^{\mathsf{T}}\mathsf{\Sigma}^{-1} (\eta^j + \mathsf{\Gamma}^{-1}\nu^j).$$
- **Note**: The factor $\mathsf{A}^{\mathsf{T}}\mathsf{\Sigma}^{-1}$ is placed outside the parentheses, multiplying $\mathsf{\Gamma}^{-1}\nu^j$ as well as $\eta^j$ (which is dimensionally ill-typed whenever $m \neq n$, and disagrees with the subsequent covariance expansion on line 275 even when $m = n$).
- **Corrected statement & counterexample**: The centered draw satisfies $x^j - \overline{x} = \mathsf{C}\big(\mathsf{A}^{\mathsf{T}}\mathsf{\Sigma}^{-1}\eta^j + \mathsf{\Gamma}^{-1}\nu^j\big)$ (formalized in [`BayesAndRto.lean`](Papers/arxiv_2502_05703/BayesAndRto.lean), `rtoSample_sub_posteriorMean`; counterexample for $m = n = 1$, $\mathsf{A} = 2$, $\mathsf{\Sigma} = \mathsf{\Gamma} = 1$, $\eta^j = 0$, $\nu^j = 1$ in [`Errata.lean`](Papers/arxiv_2502_05703/Errata.lean), `erratum_rto_centered_error_counterexample`).

### 6. Prior exponent sign and factor in the linearized EIT posterior (`FastGaussianSampler.tex`, line 863)

- **Printed formula**:
  $$\pi^G_{\Gamma\mid B}(\gamma \mid b) \propto \exp\left( -\frac{1}{2}\|\mathsf{A}\gamma - r\|^2 + \|\mathsf{L}\gamma\|^2\right).$$
- **Note**: Following the prior density $\pi_\Gamma(\gamma) \propto \exp(-\frac{1}{2}\|\mathsf{L}\gamma\|^2)$ on line 838 and matching the precision $\mathsf{A}^{\mathsf{T}}\mathsf{A} + \mathsf{L}^{\mathsf{T}}\mathsf{L}$ on line 871, the prior term in the posterior exponent carries $-\frac{1}{2}$ rather than $+1$ (and the nonlinear factorization on line 880 correspondingly includes $-\frac{1}{2}\|\mathsf{L}\gamma\|^2$ in the left-hand exponent).
- **Corrected statement & counterexample**: The linearized log-posterior exponent is $-\frac{1}{2}\|\mathsf{A}\gamma - r\|^2 - \frac{1}{2}\|\mathsf{L}\gamma\|^2$ (formalized in [`ComputedExamples.lean`](Papers/arxiv_2502_05703/ComputedExamples.lean), `eit_nonlinear_logPosterior_eq`; counterexample in [`Errata.lean`](Papers/arxiv_2502_05703/Errata.lean), `erratum_eit_posterior_sign_counterexample`).

### 7. Parameter ordering of the Inverse-Gamma conditional posterior (`FastGaussianSampler.tex`, line 989)

- **Printed formula**: Line 938 introduces the hyperprior $\theta_\ell \sim \mathrm{InverseGamma}(\beta, \vartheta_\ell)$ with shape $\beta$ and scale $\vartheta_\ell$ (line 939), whereas line 989 writes the Gibbs conditional update as
  $$\theta_\ell \sim \mathrm{InverseGamma}\left(\vartheta_\ell + \frac{\|x^\ell\|^2}{2}, \beta + \frac{n_\ell}{2}\right).$$
- **Note**: Under the `(shape, scale)` convention established on lines 938–939 and confirmed by the joint density on line 944, the two arguments in line 989 are swapped.
- **Corrected statement & counterexample**: With shape $a_\ell = \beta + n_\ell / 2$ and scale $r_\ell = \vartheta_\ell + \|x^\ell\|^2 / 2$, the conditional law is $\mathrm{InverseGamma}(\beta + n_\ell / 2, \vartheta_\ell + \|x^\ell\|^2 / 2)$ (formalized in [`ComputedExamples.lean`](Papers/arxiv_2502_05703/ComputedExamples.lean), `megCondThetaDensityFactor_eq_inverseGammaPDFReal`; counterexample for $\beta = 1$, $n_\ell = 2$, $\vartheta_\ell = 4$, $\|x^\ell\|^2 = 2$ in [`Errata.lean`](Papers/arxiv_2502_05703/Errata.lean), `erratum_meg_invgamma_order_counterexample`).

## Source & Attribution

- **Title**: *Subspace Splitting Fast Sampling from Gaussian Posterior Distributions of Linear Inverse Problems*
- **Author(s)**: Daniela Calvetti, Erkki Somersalo
- **Copyright**: Copyright © 2025 Daniela Calvetti, Erkki Somersalo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.05703 (`arXiv:2502.05703v1`); arXiv math.NA (2025-02-08)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, algebraic identities, variational characterizations, subspace decompositions, Krylov recurrences, probability laws, and inverse-problem model constructions from Sections 1–4 of `arXiv:2502.05703v1` (`FastGaussianSampler.tex`) are formalized in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Empirical wall-clock runtime measurements and numerical simulation plots (`Table 1` and `Figures 1–5` in Section 4) are computational benchmarks rather than mathematical theorems and are out of scope.

Seven typographical discrepancies in `arXiv:2502.05703v1` (`FastGaussianSampler.tex`, lines 176, 196, 209, 219, 270, 863, and 989) are documented with concrete Lean counterexamples and corrected statements in `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2502_05703/Errata.lean).

## Module Overview

- [`../arxiv-2502.05703.lean`](Papers/arxiv_2502_05703/): top-level umbrella module exporting all twelve formalization modules under `namespace Papers.arxiv_2502_05703`.
- [`PosteriorMap.lean`](Papers/arxiv_2502_05703/PosteriorMap.lean) (Sections 1–2, through Eq. (7)): posterior precision `P = Aᵀ Σ⁻¹ A + Γ⁻¹`, posterior covariance `C = P⁻¹`, posterior mean `μ`, squared Mahalanobis norm, MAP quadratic objective, positive definiteness, Woodbury matrix-inversion identities, completion of squares, and joint-to-posterior Gaussian density factorization.
- [`BayesAndRto.lean`](Papers/arxiv_2502_05703/BayesAndRto.lean) (Sections 1–2, through Eq. (10)): measure-theoretic Bayes theorem (`condDistrib`), global MAP optimality and uniqueness (Eq. (5)), symmetric-factor direct sampling (Eq. (6)), Randomize-Then-Optimize (RTO) posterior law (Theorem 2.1, Eq. (9)), expectation and covariance matrix of RTO draws, and i.i.d. sequence law.
- [`StandardNormalRto.lean`](Papers/arxiv_2502_05703/StandardNormalRto.lean) (Section 2, through Eq. (12)): standard normal specialization (`Γ = I_n`, `Σ = I_m`, `x₀ = 0`), four-way variational equivalence (`List.TFAE`) between the RTO objective, stacked least squares, perturbed normal equations, and affine RTO estimator, plus a concrete `Fin 2 × Fin 3` positive-definite witness.
- [`FundamentalSubspaces.lean`](Papers/arxiv_2502_05703/FundamentalSubspaces.lean) (Section 2.1, lines 310–363): primal–adjoint equivalence (Lemma 2.2, Eqs. (13)–(14)), orthogonal fundamental subspace decomposition `ℝⁿ = ker A ⊕ range Aᵀ` (Lemma 2.3, Eqs. (15)–(16)), full-row-rank uniqueness (`A.rank = m`), and Gaussian independence (`IndepFun`) of the splitting components `(δ, h)`.
- [`SubspaceSplitting.lean`](Papers/arxiv_2502_05703/SubspaceSplitting.lean) (Section 2.1, lines 364–451): subspace splitting of the perturbed normal equations (Eq. (17), Theorem 2.4, Eq. (18)), two-regime i.i.d. posterior sampler (Theorem 2.5, Eqs. (19)–(21)), reduced SVD singular-value cancellation, and a concrete `Fin 2 × Fin 3` splitting witness.
- [`GolubKahanBidiag.lean`](Papers/arxiv_2502_05703/GolubKahanBidiag.lean) (Section 2.2, lines 454–503): parametric normal and adjoint equations (Eqs. (22)–(23)), rectangular `(ℓ + 1) × ℓ` lower bidiagonal matrices, and coupled Golub–Kahan relations (Eqs. (24)–(25)).
- [`LanczosKrylov.lean`](Papers/arxiv_2502_05703/LanczosKrylov.lean) (Section 2.2, lines 504–548): constructive Golub–Kahan–Lanczos bidiagonalization algorithm, unconditional three-term and matrix recurrences, inductive orthonormality under non-breakdown, and exact Krylov subspace identifications `K_ℓ(b, A Aᵀ)` and `K_ℓ(Aᵀ b, Aᵀ A)`.
- [`KrylovResiduals.lean`](Papers/arxiv_2502_05703/KrylovResiduals.lean) (Section 2.2, lines 549–621): projected residual expansions and Pythagorean squared-norm reductions for the adjoint and normal systems (`(ℓ + 1) × ℓ` stacked least-squares equivalences) and a concrete `3 × 4` non-breakdown realization.
- [`CovarianceWhitening.lean`](Papers/arxiv_2502_05703/CovarianceWhitening.lean) (Section 3, lines 624–636): general covariance whitening transforms (`A' = S A L⁻¹`, `b' = S (b - A x₀)`), algebraic posterior and RTO transport identities, probabilistic unwhitening to the exact posterior law, and a non-diagonal `2 × 2` whitening witness.
- [`SmoothnessPrior.lean`](Papers/arxiv_2502_05703/SmoothnessPrior.lean) (Section 3, Eqs. (26)–(28), lines 639–700): rectangular smoothness priors `z = L x`, Moore–Penrose pseudoinverse identities, orthogonal `range L ⊕ ker Lᵀ` filtering equivalence, thin QR pseudoinverse reduction `L† = R⁻¹ Qᵀ`, normal-equation pseudoinverse action, and a `3 × 2` smoothness witness.
- [`ComputedExamples.lean`](Papers/arxiv_2502_05703/ComputedExamples.lean) (Section 4, lines 703–1011): ray attenuation integrals (Eq. (29)), boundary-anchored fanbeam finite-difference incidence matrices and preconditioned operator factorization, anisotropic Whittle–Matérn Kronecker precision factors for cross-borehole tomography, nonlinear EIT posterior density factorization and preconditioned Crank–Nicolson (pCN) Gaussian proposal invariance, and hierarchical Inverse-Gamma–Gaussian MEG dictionary learning (unique IAS `θ_ℓ` minimizer and conjugate Inverse-Gamma conditional posterior).
- [`Errata.lean`](Papers/arxiv_2502_05703/Errata.lean): compiling Lean 4 counterexamples on genuine carriers for each discrepancy documented in `## Formalization Notes`.
