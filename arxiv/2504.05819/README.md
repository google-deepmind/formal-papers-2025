# Nonparametric Local Polynomial Regression for Functional Covariates

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Formalization of `main.tex` (`arXiv:2504.05819`, submitted 2025-04-08, compiled lines `1–565` up to `\end{document}`) surfaced three mathematical statement discrepancies between the stated claims and their proofs/asymptotics. Each discrepancy has been verified with a formal counterexample (or unsatisfiability proof) under all standing assumptions on $L^2([0, 1])$ and paired with a amended Lean formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Omitted $\delta \le 1$ Hypothesis in Proposition 3.1 (, lines 213–219)

- **Source location**: `main.tex`, Proposition 3.1 (lines 213–219) and its proof (lines 433–437).
- **Note**: Proposition 3.1 states condition (3.4) with $c_1 = 1 + 2 c_2^*$ and $c_2 = 1$ under $\sup_j \langle z, \varphi_j \rangle^2 / \lambda_j \le c_2^* \delta^2$ without imposing $\delta \le 1$. However, lines 433–437 of the proof explicitly invoke $\delta \le 1$ when concluding $t / 2 - \sqrt{c_2^*} \delta \sqrt{J} \ge 0$ for $t > 2 \sqrt{c_2^*} \sqrt{J} / \delta$. For $\delta > 1$, the lower endpoint $2 \sqrt{c_2^*} \sqrt{J} / \delta$ shrinks while the offset $\sqrt{c_2^*} \delta \sqrt{J}$ grows, and the density spike near $t \approx |\Lambda^{-1/2} z| \approx \delta$ can exceed $(1 + 2 c_2^*) J$.
- **Formal counterexample**: [`GaussianProp31.lean`](Papers/arxiv_2504_05819/GaussianProp31.lean) proves `erratum1_prop3_1_counterexample_delta_gt_one`, exhibiting an explicit Gaussian functional covariate on `L2UnitInterval` ($L^2([0, 1])$) with $\lambda_0 = 1$, $\lambda_j = 2^{-j}$ ($j \ge 1$), $y = 100 \varphi_0$, $x = 0$, $J = 2$, $c_2^* = 1$, and $\delta = 100 > 1$, satisfying (3.6) with equality at $j = 0$ while violating `HasCondRadialDensityBound` at $c_1 = 1 + 2 c_2^* = 3$, $c_2 = 1$.
- **Amended formalization**: `gaussianCovariate_hasCondRadialDensityBound` adds `δ ≤ 1` (recovering $c_1 = 1 + 2 c_2^*$), and `gaussianCovariate_hasCondRadialDensityBound_general` establishes the unconstrained $\delta > 0$ bound with $c_1 = 1 + 2 c_2^* \max(1, \delta^2)$.

### 2. Contradictory Sign in Section 4 Condition (4.5) (, line 311)

- **Source location**: `main.tex`, Section 4, eq. (4.5) (line 311).
- **Note**: Line 311 requires both $(4 c_1 + 1) D_0 < 1$ and $2 D_1 ((4 c_1 + 1) D_0 - 1) > 1$ with $D_1 > 0$. Since $(4 c_1 + 1) D_0 - 1 < 0$ and $D_1 > 0$, the product $2 D_1 ((4 c_1 + 1) D_0 - 1)$ is strictly negative and cannot exceed $1$. Comparing with the smoothness exponent $8 c_1 (K - 1) + (8 c_1 + 2)(K - 1) \log J + 2 K - 2 K \log K$ on lines 306–309, whose dominant term is $2 D_1 ((4 c_1 + 1) D_0 - 1) \log n$, decaying faster than $1/n$ requires $2 D_1 ((4 c_1 + 1) D_0 - 1) < -1$, i.e., $2 D_1 (1 - (4 c_1 + 1) D_0) > 1$, so the sign inside the inner factor was inverted in eq. (4.5).
- **Formal verification**: [`AsymptoticRates.lean`](Papers/arxiv_2504_05819/AsymptoticRates.lean) proves `erratum2_cond4_5_unsatisfiable`, showing $\neg ((4 c_1 + 1) D_0 < 1 \wedge 1 < 2 D_1 ((4 c_1 + 1) D_0 - 1))$ whenever $0 < D_1$.
- **Amended formalization**: Condition (4.5) is formulated with the sign-corrected inequality $(4 c_1 + 1) D_0 < 1$ and $2 D_1 (1 - (4 c_1 + 1) D_0) > 1$ in `tendsto_smoothRate_mul_rpow_zero`, `exists_section4_params`, `polynomial_convergence_rate`, `polynomial_convergence_rate_of_gaussian`, and the joint witness `exists_joint_l2Gaussian_section4_witness`.

### 3. Inverted Exponent Inequality for $\kappa$ in Section 4 (lines 317 and 322)

- **Source location**: `main.tex`, Section 4, lines 317 and 322.
- **Note**: Line 317 writes that the variance-bias term $\exp(8 c_1 K + (8 c_1 + 3) K \log J - \log n)$ satisfies $o(n^{-\kappa})$ for any $\kappa > 1 - (8 c_1 + 3) D_0 D_1$, and line 322 concludes $|\hat{g}(x) - g(x)|^2 = \mathcal{O}_P(n^{-\kappa})$. However, substituting $J \asymp (\log n)^{D_0}$ and $K = \lfloor D_1 \log n / \log \log n \rfloor$ yields $8 c_1 K + (8 c_1 + 3) K \log J - \log n = (((8 c_1 + 3) D_0 D_1 - 1) + o(1)) \log n$, so multiplying by $n^\kappa = \exp(\kappa \log n)$ decays only when $(8 c_1 + 3) D_0 D_1 - 1 + \kappa < 0$, i.e., $\kappa < 1 - (8 c_1 + 3) D_0 D_1$.
- **Formal counterexamples**:
  - [`AsymptoticRates.lean`](Papers/arxiv_2504_05819/AsymptoticRates.lean) proves `erratum3_rate_exponent_counterexample`: for any $c_1, D_0, D_1, C > 0$ and $J \asymp (\log n)^{D_0}$, whenever $\kappa > 1 - (8 c_1 + 3) D_0 D_1$, the rate quantity $C \exp(8 c_1 K + (8 c_1 + 3) K \log J - \log n) n^\kappa$ diverges to $+\infty$.
  - [`L2GaussianWitness.lean`](Papers/arxiv_2504_05819/L2GaussianWitness.lean) proves `erratum3_l2_estimator_counterexample_kappa_gt`: constructing a concrete Section 4 model on `L2UnitInterval` ($g \equiv 1$, $\delta = 1/2$, $c_1 = 2$, $c_2 = 1$, $\gamma = 20$, $D_0 = 1/19$, $D_1 = 39/40$, $p_{\mathrm{ball}} = 3/4$, $\sigma = 1$, $C_{\mathrm{Fre}} = 1$) where $\kappa = 3 > 1 - (8 c_1 + 3) D_0 D_1$ satisfies the printed inequality, yet for every $\eta > 0$ and all sufficiently large $n$, $P[|\hat{g}(0) - g(0)|^2 > \eta n^{-3}] \ge 1/2$, disproving $|\hat{g}(0) - g(0)|^2 = \mathcal{O}_P(n^{-\kappa})$.
- **Amended formalization**: `polynomial_convergence_rate`, `polynomial_convergence_rate_isBigOP`, `polynomial_convergence_rate_of_gaussian`, and `exists_joint_l2Gaussian_section4_witness` impose $\kappa < 1 - (8 c_1 + 3) D_0 D_1$.

## Source & Attribution

- **Title**: *Nonparametric local polynomial regression for functional covariates*
- **Author(s)**: Moritz Jirak, Alois Kneip, Alexander Meister, Mario Pahl
- **Copyright**: Copyright © 2025 Moritz Jirak, Alois Kneip, Alexander Meister, Mario Pahl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.05819 (`arXiv:2504.05819v1`); arXiv math.ST (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled definitions, constructions, lemmas, propositions, examples, and theorems of `main.tex` (`arXiv:2504.05819`, submitted 2025-04-08, compiled lines `1–565` up to `\end{document}`; unpublished draft text following `\end{document}` on lines `566–699` is excluded). All declarations live strictly in `namespace Papers.arxiv_2504_05819` and are verified unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

Three compiled-source statement discrepancies encountered during formalization (the omitted $\delta \le 1$ condition in Proposition 3.1, the sign inversion in condition (4.5), and the reversed inequality direction for the polynomial rate exponent $\kappa$ in Section 4) are documented with formal counterexamples on $L^2([0, 1])$ and amended statements in `## Formalization Notes`.

## Mathematical Summary & Source Mapping

1. **Functional Space & Taylor Methodology (Sections 1–2)**:
   - `L2UnitInterval` ($L^2([0, 1])$ via `MeasureTheory.Lp ℝ 2`), its infinite-dimensionality (`not_finiteDimensional_l2UnitInterval`), orthonormal `HilbertBasis` (`l2UnitIntervalBasis`), and closed local ball neighborhoods $\mathcal{N}(x, \delta)$ (`localBall`).
   - Directional slice Fréchet Taylor expansion (`smoothRemainder`, `abs_smoothRemainder_le_sSup`), $J$-variate multi-index polynomial approximation $\mathcal{P}_{J,K}$ (`localPolyApprox`, `localPolyApprox_eq_sum_iteratedFDeriv_basisProj`), and **Lemma 2.1** (`abs_dimApproxRemainder_le`).
   - Least-squares contrast functional (`localContrast`), normal equations (`isMinOn_localContrast_iff_designMatrix_mulVec_eq`), Tikhonov regularization $\mathcal{M} + \mathcal{S}$ (`designMatrix_add_tikhonovMatrix_posDef`), and local polynomial estimator $\hat{g}(x)$ (`localPolyEstimator`).

2. **General Asymptotic Upper Bound (Section 3)**:
   - **Lemma 3.1** (`invDesignZeroEntry_le`): small-ball inverse population Gram bound $u_0 \le c_2 \exp(8 c_1 (K - 1)) J^{(8 c_1 + 2)(K - 1)} / P[X_1 \in \mathcal{N}]$ under `HasCondRadialDensityBound` (3.4), proved via dyadic disintegration (`lintegral_condDensity_continuous_ge`) and complex root factorization (`lintegral_dirPoly_sq_mul_density_ge`).
   - **Example 3.1 & Propositions 3.1–3.2**: Karhunen–Loève Gaussian covariate model (`GaussianCovariateData`, `mkL2GaussianCovariate`), spherical-polar conditional radial density (`gaussianCovariate_hasCondRadialDensityBound` for $0 < \delta \le 1$ and `gaussianCovariate_hasCondRadialDensityBound_general` for $\delta > 0$, plus Note 1 counterexample `erratum1_prop3_1_counterexample_delta_gt_one`), and conditional covariance operator bound (`inner_condCovOp_basis_le_of_gaussian`, `gaussian_hasExpTailCovariance`).
   - **Lemmas 3.2 & 3.3**: Second-order resolvent expectation bound $\mathbb{E}[\mathbf{e}_0^\dagger (\mathcal{M} + \mathcal{S})^{-1} \mathbf{e}_0] \le \frac{2-\delta^2}{1-\delta^2} n^{-1} u_0$ (`expected_inv_design_add_tikhonov_le`), Tikhonov bias quadratic form bound (`taylorCoeff_quadForm_tikhonov_le`), and error decomposition (`localPolyEstimator_sub_eq_decomp`).
   - **Theorem 3.1** (`localPolyEstimator_sq_error_isBigOP`, `localPolyEstimator_sq_error_isBigOP_sSup`): finite-sample tail bound (`prob_sq_error_gt_le`) and $\mathcal{O}_P$ bound uniform in $g$ (and in $n \ge 1, J \ge 2, 1 \le \beta \le K$).

3. **Polynomial Convergence Rates & Joint $L^2([0, 1])$ Realization (Section 4)**:
   - Asymptotic tuning rates (`canonicalJ`, `canonicalK`, `IsAsympLogPow`), parameter feasibility (`exists_section4_params`), and **Section 4 convergence rate theorems** (`polynomial_convergence_rate`, `polynomial_convergence_rate_isBigOP`, and Gaussian specialization `polynomial_convergence_rate_of_gaussian`) showing $|\hat{g}(x) - g(x)|^2 = o_P(n^{-\kappa})$ for $\kappa < 1 - (8 c_1 + 3) D_0 D_1$.
   - Explicit joint intended-domain witness on $L^2([0, 1])$ (`L2GaussianDesign.lean`, `exists_joint_l2Gaussian_section4_witness`) satisfying all Section 3 and Section 4 hypotheses simultaneously, plus formal Note 2 and Note 3 counterexamples (`erratum2_cond4_5_unsatisfiable`, `erratum3_rate_exponent_counterexample`, `erratum3_l2_estimator_counterexample_kappa_gt`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2504_05819` | Root umbrella re-exporting all 22 modules |
| [`FunctionalCarrier.lean`](Papers/arxiv_2504_05819/FunctionalCarrier.lean) | $L^2([0, 1])$ Hilbert space (`L2UnitInterval`), orthonormal basis, local balls |
| [`FrechetTaylor.lean`](Papers/arxiv_2504_05819/FrechetTaylor.lean) | Directional Fréchet Taylor expansion and smoothness remainder bounds |
| [`MultiIndexTaylor.lean`](Papers/arxiv_2504_05819/MultiIndexTaylor.lean) | Multi-index polynomial approximation $\mathcal{P}_{J,K}$ and Lemma 2.1 |
| [`Estimator.lean`](Papers/arxiv_2504_05819/Estimator.lean) | Least-squares contrast, normal equations, Tikhonov matrix, $\hat{g}(x)$, condition (3.4), $\Gamma_{\mathcal{N}}$ |
| [`PopDesignMatrix.lean`](Papers/arxiv_2504_05819/PopDesignMatrix.lean) | Population Gram matrix $\mathcal{M}_n$ and variational characterization of $u_0$ |
| [`GaussianModel.lean`](Papers/arxiv_2504_05819/GaussianModel.lean) | Karhunen–Loève Gaussian covariates (Example 3.1) and weighted Euclidean norm |
| [`PolarGaussianIntegral.lean`](Papers/arxiv_2504_05819/PolarGaussianIntegral.lean) | Spherical-polar Gaussian integral identities and radial kernel bounds |
| [`RadialDisintegration.lean`](Papers/arxiv_2504_05819/RadialDisintegration.lean) | Dyadic Riemann lower-sum disintegration for conditional radial densities |
| [`GaussianRadialDensity.lean`](Papers/arxiv_2504_05819/GaussianRadialDensity.lean) | Tail CDF $F_J$ and Gaussian conditional radial disintegration |
| [`GaussianProp31.lean`](Papers/arxiv_2504_05819/GaussianProp31.lean) | Proposition 3.1 (repaired and general $\delta$) and Note 1 counterexample |
| [`GaussianCovariance.lean`](Papers/arxiv_2504_05819/GaussianCovariance.lean) | Proposition 3.2 and exponential covariance tail bound |
| [`SmallBallLogBound.lean`](Papers/arxiv_2504_05819/SmallBallLogBound.lean) | Complex polynomial factorization and radial log-density integral bound |
| [`SmallBallGramBound.lean`](Papers/arxiv_2504_05819/SmallBallGramBound.lean) | Lemma 3.1 (`invDesignZeroEntry_le`) |
| [`BiasBound.lean`](Papers/arxiv_2504_05819/BiasBound.lean) | Lemma 3.3 (`taylorCoeff_quadForm_tikhonov_le`, `truncTaylorCoeffVec_quadForm_tikhonov_le`) |
| [`VarianceBound.lean`](Papers/arxiv_2504_05819/VarianceBound.lean) | Lemma 3.2 (`expected_inv_design_add_tikhonov_le`) |
| [`ErrorDecomp.lean`](Papers/arxiv_2504_05819/ErrorDecomp.lean) | Error decomposition (3.1)–(3.2), bias bounds, and `upperBoundRate` |
| [`VarianceExpectation.lean`](Papers/arxiv_2504_05819/VarianceExpectation.lean) | $L^2$ expectation bounds for $\mathcal{V}^2$, $\mathcal{B}_1^2$, and tail projections |
| [`UpperBound.lean`](Papers/arxiv_2504_05819/UpperBound.lean) | Finite-sample tail bound and Theorem 3.1 (`localPolyEstimator_sq_error_isBigOP_sSup`) |
| [`AsymptoticRates.lean`](Papers/arxiv_2504_05819/AsymptoticRates.lean) | Tuning rates (4.3), asymptotic limits, `exists_section4_params`, Formalization notes 2–3 |
| [`PolynomialRates.lean`](Papers/arxiv_2504_05819/PolynomialRates.lean) | Section 4 convergence rate theorems (`polynomial_convergence_rate`) |
| [`L2GaussianDesign.lean`](Papers/arxiv_2504_05819/L2GaussianDesign.lean) | Explicit i.i.d. $L^2([0, 1])$ Gaussian design, independence, and positive-definite $\mathcal{M}_n$ |
| [`L2GaussianWitness.lean`](Papers/arxiv_2504_05819/L2GaussianWitness.lean) | Gaussian specialization, joint $L^2([0, 1])$ witness, and Note 3 estimator counterexample |
