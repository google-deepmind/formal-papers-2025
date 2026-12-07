# Numerical Evaluation of Gaussian Mixture Entropy (`arXiv:2503.14047v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains the Lean 4 formalization of the mathematical definitions, lemmas,
corollaries, theorems, and appendix proofs of:

- **Authors**: Basheer Joudeh, Boris Škorić
- **Title**: *Numerical evaluation of Gaussian mixture entropy*
- **arXiv**: [`arXiv:2503.14047v2`](https://arxiv.org/abs/2503.14047) (`cs.IT`, `math.IT`, 2025)

## Source & Attribution

- **Title**: *Numerical evaluation of Gaussian mixture entropy*
- **Author(s)**: Basheer Joudeh, Boris Škorić
- **Copyright**: Copyright © 2025 Basheer Joudeh, Boris Škorić (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.14047 (`arXiv:2503.14047v2`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, corollaries, theorems, and appendix derivations of
`arXiv:2503.14047v2` (Section 1.1 Gaussian differential entropy formula, Lemma 1, Corollary 1,
Theorem 1, Lemma 2, Lemma 3, Corollary 2, Theorem 2, the infinite series representation Eq. (14),
the pushforward level-set representation Eq. (26), the component-entropy upper bound in
Section 1.2 / Section 3, and Appendices A–F), along with concrete Gaussian mixture configurations
from Section 3 Table 1 (Cases 1a, 1b, and 2a), are formalized under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2503_14047`.
Empirical error percentage curves plotted in Figures 1–3 of Section 3 are numerical illustrations
of Theorems 1 and 2 on the Table 1 mixture configurations.

## Canonical Shared Carriers

- **Multivariate Gaussian and Gaussian Mixture Densities & Measures**:
  `TauCeti.Probability.multivariateGaussianPDFReal`,
  `TauCeti.Probability.multivariateGaussianMixturePDFReal`, and
  `TauCeti.Probability.multivariateGaussianMixtureMeasure` on `EuclideanSpace ℝ ι` with simplex
  weights `Convexity.StdSimplex ℝ≥0 κ`, component means `w : κ → EuclideanSpace ℝ ι`, and
  positive-definite covariance matrices `K : κ → Matrix ι ι ℝ`.
- **Differential Entropy & Gaussian Integrability**:
  `InformationTheory.shannonDiffEntropy` (`PaperLib.InformationTheory.Entropy.Euclidean`),
  `InformationTheory.relDiffEntropy` (`PaperLib.InformationTheory.Entropy.Differential`), and
  `InformationTheory.integral_multivariateGaussianPDFReal_mul_log` /
  `InformationTheory.integrable_multivariateGaussianPDFReal_mul_log`
  (`PaperLib.InformationTheory.Entropy.GaussianBoltzmann`), bridged via
  `relDiffEntropy_multivariateGaussianMixtureMeasure` and
  `integrable_multivariateGaussianMixturePDFReal_mul_log`.
- **Multinomial & Harmonic Sums**:
  `Finset.piAntidiag`, `Nat.multinomial`, and `Finset.sum_pow_eq_sum_piAntidiag`
  (`Mathlib.Data.Nat.Choose.Multinomial`), together with `harmonic : ℕ → ℚ`
  (`Mathlib.NumberTheory.Harmonic.Defs`).
- **Least-Squares Polynomial Approximation & Shifted Hilbert Matrices**:
  `MeasureTheory.l2Approx`, `MeasureTheory.l2ApproxError`, `MeasureTheory.gramMatrix`, and
  `MeasureTheory.momentVec` (`PaperLib.NumericalAnalysis.Approximation.LeastSquares`), together
  with `Matrix.shiftedHilbertMatrix` and `Matrix.hilbertMatrix`
  (`PaperLib.LinearAlgebra.Determinant.Cauchy`).
- **Euclidean Ball Volumes**:
  `EuclideanSpace.volume_closedBall` (`Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls`).

## Section-to-Module Mapping

| Paper Section | Lean 4 Module | Summary |
|:--- |:--- |:--- |
| Section 1, Section 2.1, Appendix A, Appendix B, Appendix C Eq. (44) | `Papers/arxiv-2503.14047/GaussianProduct.lean` | Combined precision `precisionSum`, covariance `combinedCov`, mean `combinedMean`, product integral coefficient `gaussianProductCoeff` ($D(\hat{t})$), Lemma 1, multinomial mixture power integral `mixturePowerIntegralSum`, Corollary 1, Gaussian differential entropy formula, unconditional mixture log-integrability, Eq. (2), Eq. (30)–(33), and Eq. (44). |
| Section 2.2, Appendix C | `Papers/arxiv-2503.14047/TaylorEntropy.lean` | Shifted Taylor variable `taylorShift` ($Z = 1 - m^{-1} f_{\mathbf{X}}$), Eq. (10) logarithm Taylor series, Appendix C binomial identities Eq. (40)–(42), Taylor coefficients `taylorTermCoeff` and `taylorPolyCoeff`, moment terms `taylorMomentTerm` ($B_a$, Eq. (13)), Taylor entropy approximation `taylorEntropyApprox`, Theorem 1, monotonicity in $C$, analytic lower bound $\bar{h}_{C, m}^{\mathrm{Taylor}}(\mathbf{X}) \le h(\mathbf{X})$, and infinite series Eq. (14) on the full strict radius of convergence $f_{\mathbf{X}} \le M < 2 m$. |
| Section 2.3.1, Appendix D | `Papers/arxiv-2503.14047/Polyfit.lean` | Weighted least-squares `polyfitApprox`, `polyfitError`, `polyfitGramMatrix`, `polyfitMomentVec`, `polyfitHessianMatrix`, `MeasureTheory.l2Approx` bridges, and Lemma 2 / Appendix D optimality, uniqueness, and Hessian positive-definiteness for general interval-integrable weights (including singular weights $s^r$ on $(0, b]$ for $r > -3$). |
| Section 2.3.2 (Lemma 3 & Corollary 2), Appendix E | `Papers/arxiv-2503.14047/PolyfitLog.lean` | Lemma 3 closed-form Gram matrix `slogsGramMatrix` and moment vector `slogsMomentVec` for $f(s) = -s \ln s$ and $w(s) = s^r$ on $(a, b]$ ($0 < a \le b$, all $r \in \mathbb{R}$ including logarithmic pole cases) and $(0, b]$ ($r > -3$), shifted-Hilbert matrix `tildeMatrix` (Hilbert matrix at $r = -2$), and Corollary 2 / Appendix E global optimality and scale reduction. |
| Section 2.2, Section 2.3.2 (Eq. (26) & Theorem 2), Section 1.2 / Section 3 | `Papers/arxiv-2503.14047/PolyfitEntropy.lean` | Mixture density bounds `mixturePeakSum` and exact attained supremum `mixtureSupDensity` ($f_{\mathrm{max}}$), pushforward level-set entropy representation Eq. (26), Polyfit entropy coefficients `polyfitEntropyCoeff` and approximation `polyfitEntropyApprox`, Theorem 2 (including global $L^2$-minimization on $(0, f_{\mathrm{max}}]$ for $r > -3$), and closed-form component-entropy upper bound. |
| Appendix F, Section 4 Discussion, Section 3 Table 1 | `Papers/arxiv-2503.14047/VolumeAndExamples.lean` | Appendix F single-Gaussian level-set volume profile `singleGaussianVolumeProfile`, Jacobian kernel, $n$-dimensional isotropic Gaussian superlevel set volume and derivative, small-$s$ blow-up asymptotics, and Section 3 Table 1 concrete mixture witnesses (Cases 1a, 1b with non-diagonal distinct covariances, and 2a). |

## Statement Fidelity Table

| Paper Ref | Label | Kind | Lean Declaration | Module | Status | Notes |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Sec. 1.1 (Gaussian entropy) | — | Identity | `Papers.arxiv_2503_14047.shannonDiffEntropy_multivariateGaussianPDFReal` | `GaussianProduct.lean` | Exact | Closed-form Gaussian differential entropy $h(\mathcal{N}(\mathbf{w}, \Sigma)) = \frac{1}{2} \ln \det(2 \pi e \Sigma)$ |
| Sec. 2.1, Eq. (2) | — | Identity | `Papers.arxiv_2503_14047.shannonDiffEntropy_eq_neg_log_sub_integral`, `Papers.arxiv_2503_14047.shannonDiffEntropy_multivariateGaussianMixturePDFReal_eq_neg_log_sub_integral` | `GaussianProduct.lean` | Exact | Shifted-logarithm representation $h(\mathbf{X}) = -\ln m - \int f_{\mathbf{X}} \ln(f_{\mathbf{X}}/m)\,\mathrm{d}\mathbf{x}$ with unconditional mixture log-integrability |
| Sec. 2.1, Lemma 1 (Eq. (5)–(8)) | `productgausslemma`, `Deq` | Lemma | `Papers.arxiv_2503_14047.integral_prod_multivariateGaussianPDFReal_pow`, `Papers.arxiv_2503_14047.integral_prod_multivariateGaussianPDFReal_pow_of_sum_eq` | `GaussianProduct.lean` | Exact | Closed-form integral $\int \prod_{j=1}^q g_j(\mathbf{x})^{t_j}\,\mathrm{d}\mathbf{x} = D(\hat{t})$ via Appendix A Eq. (30)–(31) (`prod_multivariateGaussianPDFReal_pow_eq`) and Eq. (32) (`inner_combinedMean_precisionSum_eq`) |
| Sec. 2.1, Corollary 1 (Eq. (9)) & App. B (Eq. (33)) | `fpowerintegralcorr`, `fpowerintegral` | Corollary | `Papers.arxiv_2503_14047.polyIntegralEntropyApprox_eq_polyEntropyApprox`, `Papers.arxiv_2503_14047.integral_multivariateGaussianMixturePDFReal_pow` | `GaussianProduct.lean` | Exact | Multinomial expansion of $\int f_{\mathbf{X}}(\mathbf{x})^a\,\mathrm{d}\mathbf{x}$ and closed-form polynomial entropy approximation $\bar{h}_{\vec{c}, m}(\mathbf{X})$ |
| Sec. 2.2, Eq. (10) | `flnftaylor` | Identity | `Papers.arxiv_2503_14047.hasSum_taylorShift_pow_div`, `Papers.arxiv_2503_14047.tsum_taylorShift_pow_div` | `TaylorEntropy.lean` | Exact | Logarithm Taylor series $-f_{\mathbf{X}} \ln(f_{\mathbf{X}}/m) = f_{\mathbf{X}} \sum_{k=1}^\infty Z^k / k$ for $Z = 1 - f_{\mathbf{X}}/m$ |
| Sec. 2.2, Theorem 1 (Eq. (11)–(13)) & App. C (Eq. (34)–(44)) | `taylortheo` | Theorem | `Papers.arxiv_2503_14047.sum_taylorShift_pow_div_eq_sum_taylorPolyCoeff`, `Papers.arxiv_2503_14047.polyEntropyApprox_taylorPolyCoeff_eq_taylorEntropyApprox` | `TaylorEntropy.lean` | Exact | Closed-form Taylor coefficients $c_a^{\mathrm{Taylor}}$ (Eq. (11)), moment terms $B_a$ (Eq. (13)), and entropy approximation $\bar{h}_{C, m}^{\mathrm{Taylor}}(\mathbf{X})$ (Eq. (12)) |
| Sec. 1.3 & Sec. 2.2 (Eq. (14), lower bound & monotonicity) | — | Theorem | `Papers.arxiv_2503_14047.taylorEntropyApprox_mono`, `Papers.arxiv_2503_14047.taylorEntropyApprox_le_shannonDiffEntropy`, `Papers.arxiv_2503_14047.shannonDiffEntropy_eq_neg_log_sub_tsum_of_lt_two_mul`, `Papers.arxiv_2503_14047.shannonDiffEntropy_eq_neg_log_sub_tsum` | `TaylorEntropy.lean` | Exact | Monotonicity in $C$, analytic lower bound $\bar{h}_{C, m}^{\mathrm{Taylor}}(\mathbf{X}) \le h(\mathbf{X})$ for $f_{\mathbf{X}} \le m$, and infinite series Eq. (14) on the full strict radius of convergence $f_{\mathbf{X}} \le M < 2 m$ |
| Sec. 2.3.1, Lemma 2 (Eq. (15)–(20)) & App. D (Eq. (45)–(48)) | `generalpolyfitlemma`, `dmatrixeq` | Lemma | `Papers.arxiv_2503_14047.polyfitError_inv_mulVec_le`, `Papers.arxiv_2503_14047.isMin_polyfitError_iff_eq_inv_mulVec`, `Papers.arxiv_2503_14047.posDef_polyfitHessianMatrix` | `Polyfit.lean` | Exact | Normal equations $\vec{d}_{\mathcal{I}} = M_{\mathcal{I}}^{-1} \vec{z}_{\mathcal{I}}$, first/second partial derivatives of $E$, positive-definiteness of Hessian $H$, and global optimality/uniqueness for general interval-integrable weights |
| Sec. 2.3.2, Lemma 3 (Eq. (21)–(22)) | `slogslemma` | Lemma | `Papers.arxiv_2503_14047.polyfitGramMatrix_rpow_apply_of_pos`, `Papers.arxiv_2503_14047.polyfitMomentVec_slogs_apply_of_pos`, `Papers.arxiv_2503_14047.polyfitGramMatrix_zero_rpow_eq_slogsGramMatrix`, `Papers.arxiv_2503_14047.polyfitMomentVec_zero_slogs_eq_slogsMomentVec`, `Papers.arxiv_2503_14047.isMin_polyfitError_slogs_iff_of_pos` | `PolyfitLog.lean` | Exact | Closed-form Gram matrix $M_{\mathcal{I}}$ and moment vector $\vec{z}_{\mathcal{I}}$ (including logarithmic pole cases) and global optimality for $f(s) = -s \ln s$ and $w(s) = s^r$ on $(a, b]$ ($0 < a \le b$, all $r \in \mathbb{R}$) and $(0, b]$ ($r > -3$) |
| Sec. 2.3.2, Corollary 2 (Eq. (23)–(25)) & App. E (Eq. (49)) | `Mtildecorr`, `dtodtilde` | Corollary | `Papers.arxiv_2503_14047.slogsGramMatrix_zero_inv_mulVec_eq_polyfitIntervalCoeff`, `Papers.arxiv_2503_14047.isMin_polyfitError_zero_slogs_iff`, `Papers.arxiv_2503_14047.tildeMatrix_neg_two_eq_hilbertMatrix` | `PolyfitLog.lean` | Exact | Scale reduction of $d_{(0, b], i}$ to $b$-independent shifted-Hilbert system $\vec{\tilde{d}} = \tilde{M}^{-1}\vec{\tilde{z}}$ (reducing to the Hilbert matrix at $r = -2$) and global optimality on $(0, b]$ for $r > -3$ |
| Sec. 2.3.2, Eq. (26) | `entropyins` | Identity | `Papers.arxiv_2503_14047.shannonDiffEntropy_eq_integral_map`, `Papers.arxiv_2503_14047.shannonDiffEntropy_eq_setIntegral_map_Ioc` | `PolyfitEntropy.lean` | Exact | Pushforward level-set representation $h(\mathbf{X}) = -\int_{(0, f_{\mathrm{max}}]} s \ln s\,\mathrm{d}(f_{\mathbf{X}}_* \mathrm{vol})(s)$ |
| Sec. 2.3.2, Theorem 2 (Eq. (27)–(29)) | `polyfittheo` | Theorem | `Papers.arxiv_2503_14047.polyfitEntropyApprox_spec`, `Papers.arxiv_2503_14047.polyfitEntropyApprox_mixtureSupDensity_spec`, `Papers.arxiv_2503_14047.exists_eq_mixtureSupDensity` | `PolyfitEntropy.lean` | Exact | Attained global density supremum $f_{\mathrm{max}}$, global $L^2$-minimization on $(0, f_{\mathrm{max}}]$ for $r > -3$, and closed-form Polyfit entropy approximation $\bar{h}_C^{\mathrm{Polyfit}}(\mathbf{X})$ |
| Sec. 1.2 & Sec. 3, Component-Entropy Upper Bound | — | Inequality | `Papers.arxiv_2503_14047.shannonDiffEntropy_multivariateGaussianMixturePDFReal_le`, `Papers.arxiv_2503_14047.shannonDiffEntropy_multivariateGaussianMixturePDFReal_le_closedForm` | `PolyfitEntropy.lean` | Exact | Upper bound $h(\mathbf{X}) \le \sum_{j=1}^q p_j \ln(1/p_j) + \frac{1}{2} \sum_{j=1}^q p_j \ln \det(2 \pi e \Sigma_j)$ |
| App. F, Eq. (50)–(51) & Sec. 4 Discussion | `app:volume` | Derivation | `Papers.arxiv_2503_14047.singleGaussianVolumeKernel_eq`, `Papers.arxiv_2503_14047.volume_real_superlevel_isotropicGaussian`, `Papers.arxiv_2503_14047.hasDerivAt_volume_real_superlevel_isotropicGaussian`, `Papers.arxiv_2503_14047.tendsto_mul_singleGaussianVolumeProfile_nhdsGT_zero`, `Papers.arxiv_2503_14047.tendsto_sq_mul_singleGaussianVolumeProfile_nhdsGT_zero` | `VolumeAndExamples.lean` | Exact | $n$-dimensional isotropic Gaussian superlevel volume, derivative $V(s) \propto \frac{1}{s}(\ln(f_{\mathrm{max}}/s))^{n/2 - 1}$, and small-$s$ blow-up between $1/s$ and $1/s^2$ |
| Sec. 3, Table 1 (Cases 1a, 1b, 2a) | — | Examples | `Papers.arxiv_2503_14047.table1Case1a_polyfitEntropyApprox_spec`, `Papers.arxiv_2503_14047.table1Case1b_nonvacuity`, `Papers.arxiv_2503_14047.table1Case2a_polyfitEntropyApprox_spec` | `VolumeAndExamples.lean` | Exact | Concrete non-vacuity instantiations including non-diagonal distinct covariances (Case 1b) |
