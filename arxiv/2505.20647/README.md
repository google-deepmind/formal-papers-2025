# Moment Expansions of the Energy Distance (`arXiv:2505.20647v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ian Langmore, *"Moment Expansions of the Energy Distance"* (`arXiv:2505.20647v1`), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following two minor typographical slips appear in intermediate displays of Ian Langmore, *"Moment Expansions of the Energy Distance"* (`arXiv:2505.20647v1`). Neither affects the main propositions or corollaries of the paper, and both are accompanied in the formalization by compiling counterexamples and exact amended statements.

1. **Section 2 ("Intuition from M-dependent sequences", `arXiv:2505.20647v1`, unnumbered delta-method display at `energy-asymptotics.tex`, lines 238–242)**:
   - **Compiled statement**: In the Taylor expansion of $\sqrt{\nu^2 + \varepsilon}$ used to approximate $\frac{1}{\sqrt{d}}\sqrt{\sum_{n=1}^d (X_n - Y_n)^2}$, the preprint writes
     $$\frac{1}{\sqrt{d}}\sqrt{\sum_{n=1}^d (X_n-Y_n)^2} \approx \sqrt{\nu^2 + \varepsilon} = \nu \left[ 1 + \frac{\varepsilon}{2\nu} - \frac{\varepsilon^2}{8\nu^2} + O\left( \frac{\varepsilon^3}{\nu^3} \right) \right],$$
     omitting the factor of $2$ in the exponents of $\nu$ in the denominators ($\nu, \nu^2, \nu^3$ instead of $\nu^2, \nu^4, \nu^6$).
   - **Details**: Factoring $\nu > 0$ out of $\sqrt{\nu^2 + \varepsilon} = \nu\sqrt{1 + \varepsilon/\nu^2}$ expands in powers of $\varepsilon/\nu^2$, giving
     $$\sqrt{\nu^2 + \varepsilon} = \nu \left[ 1 + \frac{\varepsilon}{2\nu^2} - \frac{\varepsilon^2}{8\nu^4} + O\left( \frac{\varepsilon^3}{\nu^6} \right) \right].$$
     For $\nu = 2$ and $\varepsilon = 1$, $\sqrt{\nu^2 + \varepsilon} = \sqrt{5} \approx 2.2361$, whereas the printed formula evaluates to $2\left(1 + \frac{1}{4} - \frac{1}{32}\right) = \frac{79}{32} = 2.46875 \neq \sqrt{5}$ (and for all $0 \le \varepsilon \le 1$ at $\nu = 2$, the discrepancy is at least $\frac{3}{16}\varepsilon$).
   - **Formalization**:
     - Counterexamples: `Papers.arxiv_2505_20647.not_sqrt_sq_add_naive_taylor` and `Papers.arxiv_2505_20647.sqrt_sq_add_naive_taylor_linear_gap` in [`MDependentAndCosine.lean`](Papers/arxiv_2505_20647/MDependentAndCosine.lean).
     - Amended bound: `Papers.arxiv_2505_20647.sqrt_sq_add_taylor_bound` in [`MDependentAndCosine.lean`](Papers/arxiv_2505_20647/MDependentAndCosine.lean) (which preserves the exact cancellation of the leading marginal terms and the resulting $O(d^{-3/2})$ rate in `mDependent_asymptotic_result_bound`).

2. **Section 3.2 ("On satisfying assumptions 3.1", `arXiv:2505.20647v1`, unnumbered display at line 450)**:
   - **Compiled statement**: For the 1D Gaussian variance perturbation $Y \sim \mathcal{N}(0, \lambda^2)$ and $X \sim \mathcal{N}(0, \lambda^2 + \delta^2)$, where $W(r) = U(r) - V(r) = -\frac{1}{2}\delta^2 r^2$, the preprint prints
     $$e^{-W(r)} \le e^{r^2 \delta}$$
     before writing $\|e^{-W}\|_{C^k_r} \lesssim (1 + r^k) e^{r^2 \delta^2}$ on the very next line.
   - **Details**: Since $e^{-W(r)} = e^{r^2 \delta^2 / 2}$, the bound $e^{r^2 \delta^2 / 2} \le e^{r^2 \delta}$ fails whenever $\delta > 2$ and $r \neq 0$; in particular, at $\delta = 3$ and $r = 1$, $e^{-W(1)} = e^{9/2} > e^3$.
   - **Formalization**:
     - Counterexample: `Papers.arxiv_2505_20647.not_gaussian1D_expNegW_le_exp_mul_delta` in [`GaussianExamples.lean`](Papers/arxiv_2505_20647/GaussianExamples.lean).
     - Amended identity and bound: `Papers.arxiv_2505_20647.gaussian1D_envelope_and_expNegW` ($e^{-W(r)} = e^{r^2 \delta^2 / 2} \le e^{r^2 \delta^2}$) and `Papers.arxiv_2505_20647.gaussian1D_envelope_integral_bound` in [`GaussianExamples.lean`](Papers/arxiv_2505_20647/GaussianExamples.lean).

## Source & Attribution

- **Title**: Moment Expansions of the Energy Distance
- **Author**: Ian Langmore
- **Source**: [`arXiv:2505.20647v1`](https://arxiv.org/abs/2505.20647) (submitted 2025-05-27, updated 2025-05-28; `energy-asymptotics.tex`)
- **Copyright**: Copyright © 2025 Ian Langmore
- **License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Warranty Disclaimer**: The original work and this adapted formalization are provided without warranties of any kind (see CC BY 4.0 Section 5 and [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Adaptation Notice**: This Lean 4 formalization and accompanying documentation are an AI-generated adaptation translating and proving the mathematical definitions, lemmas, propositions, theorems, and corollaries of the original preprint in Lean 4.
- **Non-Endorsement Notice**: No endorsement of this formalization by the original author is implied.

## Module Map

### Reusable `PaperLib` Modules

- [`PaperLib.Probability.Distributions.EnergyDistance.Basic`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Distributions/EnergyDistance/Basic.lean): Energy score $\mathcal{E}(P, y)$, expected energy score, squared energy distance $\mathcal{D}^2(P, Q) = 2\mathbb{E}\|X - Y\| - \mathbb{E}\|X - X'\| - \mathbb{E}\|Y - Y'\|$, nonnegativity and symmetry, and smooth radial logarithm `radialLog`.
- [`PaperLib.Probability.Distributions.EnergyDistance.Fourier`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Distributions/EnergyDistance/Fourier.lean): Székely–Rizzo Fourier representation $\mathcal{D}^2(P, Q) = \frac{1}{c_d} \int_{\mathbb{R}^d} \frac{|F(\omega) - G(\omega)|^2}{\|\omega\|^{d+1}}\,d\omega$ and the cumulant integrating-factor identity $\mathcal{D}^2(P, Q) = \frac{1}{c_d} \int_{\mathbb{R}^d} \frac{\tilde{H}(\omega)}{\|\omega\|^{d+1}} |e^{W(\omega)/2} - e^{-W(\omega)/2}|^2\,d\omega$.
- [`PaperLib.Probability.Distributions.UniformSphere.PolynomialMoments`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Distributions/UniformSphere/PolynomialMoments.lean): Even-degree spherical polynomial integrals on $\mathbb{S}^{d-1}$ ($\int (\theta \cdot u)^2$, $\int (\theta \cdot u)^4$, $\int (\theta \cdot \Delta\theta)^2$, $\int (\theta \cdot u)\sum \kappa_{ijk}\theta_i\theta_j\theta_k$) and sharp high-dimensional volume-ratio bounds $\frac{\mathrm{Vol}(\mathbb{S}^{d-1})}{c_d} \sim \sqrt{\frac{d}{2\pi}}$.

### Paper Modules (`Papers.arxiv_2505_20647`)

- [`Papers/arxiv-2505.20647.lean`](Papers/arxiv_2505_20647/): Top-level export umbrella for `Papers.arxiv_2505_20647`.
- [`CumulantIdentities.lean`](Papers/arxiv_2505_20647/CumulantIdentities.lean): Difference of means $\mu$, difference of covariances $\Delta$, difference of third central moments $\kappa$, $C^5$ coordinate and ball norms, characteristic-function and log-characteristic-function derivatives at $0$ (Eq. 6), radial derivatives along $\theta \in \mathbb{S}^{d-1}$, and vanishing skewness under reflection symmetry.
- [`CumulantTaylor.lean`](Papers/arxiv_2505_20647/CumulantTaylor.lean): Taylor coefficients $\psi_k(\theta) = \left.\frac{d^k}{dr^k}|e^{W(r\theta)/2} - e^{-W(r\theta)/2}|^2\right|_{r=0}$, Lemma 3.3 (`lemma_psik_values`: $\psi_1 = \psi_3 = 0$, $\psi_2(\theta) = 2(\theta \cdot \mu)^2$, $\psi_4(\theta) = 6(\theta \cdot \Delta\theta)^2 - 2(\theta \cdot \mu)^4 - 8(\theta \cdot \mu)\sum_{i,j,k}\kappa_{ijk}\theta_i\theta_j\theta_k$), and the 5th-order Taylor remainder bound.
- [`MDependentAndCosine.lean`](Papers/arxiv_2505_20647/MDependentAndCosine.lean):
  - **Section 2 ("Intuition from M-dependent sequences")**: Marginal energy-distance identities for $M$-dependent sequences, the $O(d^{-3/2})$ asymptotic bound (`mDependent_asymptotic_result_bound` and `mDependent_asymptotic_result_isBigO`), and the Section 2 delta-method denominator formalization note and repair.
  - **Section 3.3.2 ("Cosine similarity of gradients")**: Ideal Frobenius covariance loss $\mathcal{I} = \|\Delta\|_F^2$ vs. energy-distance covariance loss $\mathcal{L} = 2\|\Delta\|_F^2 + \mathrm{Trace}(\Delta)^2$, exact gradient cosine similarity $\mathcal{S} = \frac{2 + \gamma^2}{\sqrt{4 + \gamma^2(4 + d)}}$ (`cosine_similarity_of_grads`), and all four asymptotic regimes of Table 1.
- [`LeadingMoments.lean`](Papers/arxiv_2505_20647/LeadingMoments.lean): Lemma 3.4 (`lemma_spherical_integrals`), polar-coordinate change of variables and Taylor expansion (`energyDistanceSq_polar_taylor_single`), Assumptions 3.1 (`LeadingMomentsAssumptions`, `IsSphericallySymmetricEnvelope`), Proposition 3.1 in both general anisotropic (`proposition_leading_moments`) and spherically symmetric (`proposition_leading_moments_spherical`) forms, and Corollary 3.2 (`corollary_leading_moments_asymptotics`).
- [`GaussianExamples.lean`](Papers/arxiv_2505_20647/GaussianExamples.lean):
  - **Section 3.2 ("On satisfying assumptions 3.1")**: Characteristic-function rescaling identities, the 1D Gaussian variance-perturbation envelope and radial decay bound (`gaussian1D_envelope_and_expNegW`, `gaussian1D_envelope_integral_bound`), the Section 3.2 exponent formalization note (`not_gaussian1D_expNegW_le_exp_mul_delta`), and full $d \ge 2$ instantiation of `LeadingMomentsAssumptions` (`gaussianShiftAssumptions`, `gaussianShift_leadingMomentsAssumptions`).
  - **Section 3.3.1**: Multivariate normal leading-order expansion (`leadingMomentsAsymptoticApprox_gaussian_eq`) and banded Toeplitz $M$-dependent specialization (`frobeniusNormSq_bandedToeplitzCov_of_gt`, `frobeniusNormSq_bandedToeplitzCov_isEquivalent`, `multivariateNormalLeadingApprox_mDependent_eq`).

## Verification Scope

- Every theorem and lemma in `Papers.arxiv_2505_20647` and the supporting `PaperLib` modules is proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.
- All numbered results (Lemma 3.3, Lemma 3.4, Proposition 3.1, Corollary 3.2) and displayed derivations in Sections 1, 2, 3.1, 3.2, 3.3.1, 3.3.2 (including Table 1), and 3.4 of `arXiv:2505.20647v1` are formalized. Two minor typographical slips in intermediate displays of `arXiv:2505.20647v1` are documented with counterexamples and repairs in `## Formalization Notes`.
