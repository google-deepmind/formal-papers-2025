# Generalized Derangetropy Functionals for Modeling Cyclical Information Flow (`arXiv:2504.14605v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of Masoud Ataei and Xiaogang Wang, *Generalized Derangetropy Functionals for Modeling Cyclical Information Flow* (`arXiv:2504.14605v1`, published in *Entropy* 27(6), 2025, 608). Every definition, intermediate lemma, contour integral, differential equation, characteristic-function identity, and asymptotic limit is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2504_14605`, with zero custom axioms or external megatheorems. Statement discrepancies in `arXiv:2504.14605v1` (such as interior smoothness domains, Equation (17)'s chain-rule factor and log-odds sign, symbol substitutions, and mass-normalization, local hypotheses around `[0, 1]` and `1/2`, and polynomial $\Theta(1/n)$ variance decay in Theorem 8) are formalized in their mathematically sound amended forms alongside compiling counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2504_14605/ErrataCounterexamples.lean) and [`SpectralHypotheses.lean`](Papers/arxiv_2504_14605/SpectralHypotheses.lean), and documented in `## Formalization Notes`.

## Formalization Notes

The notes below record mathematical statement discrepancies and typographical notes identified while formalizing Masoud Ataei and Xiaogang Wang, *Generalized Derangetropy Functionals for Modeling Cyclical Information Flow* (`arXiv:2504.14605v1`, *Entropy* 27(6), 2025, 608). Every amended statement is formalized in `Papers/arxiv-2504.14605/`, and compiling counterexamples on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (together with explicit $L^2(\mathbb{R})$ densities) are verified in `Papers/arxiv-2504.14605/ErrataCounterexamples.lean` and `Papers/arxiv-2504.14605/SpectralHypotheses.lean` under standard Lean axioms.

---

### 1. Global $C^\infty(\mathbb{R})$ Regularity Claims for Absolutely Continuous $L^2$ Densities

- **Source location (`arXiv:2504.14605v1`, `main.tex`)**:
  - Section 2.2, line 190 (Type-I: *"For any absolutely continuous PDF $f(x)$, the functional $\rho[f](x)$ is a nonlinear operator that belongs to the space $C^{\infty}(\mathbb{R})$"*).
  - Section 3.3, line 331 (Type-II: *"For any absolutely continuous PDF $f(x)$, the derangetropy functional $\tau[f](x)$ is a nonlinear operator that belongs to the space $C^{\infty}(\mathbb{R})$"*).
  - Section 4.2, line 453 (Type-III: *"For any absolutely continuous PDF $\nu(x)$, the Type-III derangetropy functional $\nu[f](x)$ is a nonlinear operator that belongs to the space $C^{\infty}(\mathbb{R})$"* — also printing $\nu(x)$ for the input density $f(x)$).
- **Note**:
  1. Each derangetropy functional multiplies the input density $f(x)$ by a nonzero modulation of the cumulative distribution function $F(x)$. When $f$ is an absolutely continuous $L^2(\mathbb{R})$ probability density function that is continuous and strictly positive on $\mathbb{R}$ yet non-differentiable at a point $x_0$ with $0 < F(x_0) < 1$ — for instance, the standard Laplace density $f(x) = \tfrac{1}{2} e^{-\lvert x \rvert}$ (`TauCeti.Probability.laplacePDFReal 0 1`), which satisfies $F(0) = \tfrac{1}{2}$ — none of $\rho_f$, $\tau_f$, or $\nu_f$ is differentiable at $0$.
  2. Even when $f$ is smooth on the interior of its support, boundary points where $F(x) \in \{0, 1\}$ fail smoothness: for $f = \mathbf{1}_{(0, 1]}$ (`TauCeti.Probability.uniformPDFReal 0 1`), $\rho_f$ and $\tau_f$ have jump discontinuities in their first derivatives at $x = 0$ (left derivative $0$, right derivatives $24/e$ and $e$), while $\nu_f$ is $C^1(\mathbb{R})$ at $0$ ($\nu_f'(0) = 0$) but not $C^2(\mathbb{R})$ (left second derivative $0$, right second derivative $4\pi^2$).
- **Formalized repair and counterexamples**:
  - **Amended regularity**: `contDiffOn_typeIDerangetropy` and `contDiffOn_typeIIDerangetropy` (`EntropyModulated.lean`) prove $C^\infty$ regularity of $\rho_f$ and $\tau_f$ on any open set where $f \in C^\infty$ and $0 < F(x) < 1$; `contDiff_typeIIIDerangetropy` and `contDiff_typeIIIDerangetropyIter` (`TypeIII.lean`) prove global $C^\infty(\mathbb{R})$ regularity of $\nu_f$ and all iterates $\nu_f^{(n)}$ whenever $f \in C^\infty(\mathbb{R})$ (witnessed on standard Gaussian density in `isProbabilityDensity_and_contDiff_typeIIIDerangetropyIter_gaussian`).
  - **Counterexamples (`ErrataCounterexamples.lean`)**: `not_differentiableAt_typeIDerangetropy_laplacePDFReal_zero`, `not_differentiableAt_typeIIDerangetropy_laplacePDFReal_zero`, `not_differentiableAt_typeIIIDerangetropy_laplacePDFReal_zero`, `not_contDiff_typeI_II_III_laplacePDFReal`, `not_differentiableAt_typeIDerangetropy_uniformPDFReal_zero`, `not_differentiableAt_typeIIDerangetropy_uniformPDFReal_zero`, `not_differentiableAt_deriv_typeIIIDerangetropy_uniformPDFReal_zero`, and `not_contDiff_two_typeIIIDerangetropy_uniformPDFReal`.

---

### 2. Log-Odds and Binary Entropy Derivative Formula (Equation 14)

- **Source location (`arXiv:2504.14605v1`, `main.tex`, Section 2.2, Equation (14) at lines 267–269)**:
  $$\frac{d}{d F(x)} \log\left(\frac{1 - F(x)}{F(x)}\right) = \frac{d}{d F(x)} H_B(F(x)) = \frac{1}{F(x)(1 - F(x))}.$$
- **Note**: For $z \in (0, 1)$, the binary Shannon entropy $H_B(z) = -z \log z - (1 - z) \log(1 - z)$ has first derivative
  $$\frac{d}{dz} H_B(z) = \log\left(\frac{1 - z}{z}\right),$$
  while the log-odds function $\log((1 - z)/z)$ is already $H_B'(z)$ and has derivative
  $$\frac{d}{dz} \log\left(\frac{1 - z}{z}\right) = \frac{d^2}{dz^2} H_B(z) = -\frac{1}{z(1 - z)}.$$
  At $z = \tfrac{1}{2}$, the three expressions evaluate to $-4$, $0$, and $4$, respectively.
- **Formalized repair and counterexamples (`ErrataCounterexamples.lean`)**: `deriv_binEntropy_eq_log_odds`, `deriv_log_odds_eq_neg_inv`, and `log_odds_and_binEntropy_deriv_ne_printed_at_half`.

---

### 3. First Derivative of Type-II Derangetropy (Equation 17) and Domain Guards (Equation 26)

- **Source location (`arXiv:2504.14605v1`, `main.tex`, Section 3.3, Equation (17) at lines 332–335, and Section 4.2, Equation (26) at lines 454–457)**:
  $$\frac{d}{dx} \tau_f(x) = \tau_f(x) \left[ \pi \cot(\pi F(x)) + \log\left(\frac{F(x)}{1 - F(x)}\right) + \frac{f'(x)}{f(x)} \right].$$
- **Note**:
  1. Differentiating $\tau_f(x) = \tfrac{e}{\pi} \sin(\pi F(x)) e^{H_B(F(x))} f(x)$ with respect to $x$ via the chain rule $F'(x) = f(x)$ multiplies both $\pi \cot(\pi F(x))$ and $H_B'(F(x)) = \log((1 - F(x))/F(x))$ by $f(x)$, and the sign of the log-odds term is $\log((1 - F(x))/F(x))$ rather than $\log(F(x)/(1 - F(x)))$:
     $$\frac{d}{dx} \tau_f(x) = \tau_f(x) \left[ \left(\pi \cot(\pi F(x)) + \log\left(\frac{1 - F(x)}{F(x)}\right)\right) f(x) + \frac{f'(x)}{f(x)} \right]$$
     on points where $0 < F(x) < 1$ and $f(x) \ne 0$.
  2. In both Equation (17) and the Type-III logarithmic-derivative identity in Equation (26) (lines 454–457), writing $\cot(\pi F(x))$ and $f'(x)/f(x)$ requires $0 < F(x) < 1$ and $f(x) \ne 0$.
- **Formalized repair and counterexamples**:
  - **Amended identities**: `hasDerivAt_typeIIDerangetropy` (`EntropyModulated.lean`) and `hasDerivAt_typeIIIDerangetropy` + unconditional `hasDerivAt_typeIIIDerangetropy_raw` (`TypeIII.lean`).
  - **Counterexamples (`ErrataCounterexamples.lean`)**: `deriv_typeIIDerangetropy_ne_printed_eq17_uniform_zero_one` (evaluating $f = \mathrm{Uniform}(0, 1)$ at $x = \tfrac{1}{4}$, separating the log-odds sign) and `deriv_typeIIDerangetropy_ne_omitted_pdf_factor_uniform_zero_two` (evaluating $f = \mathrm{Uniform}(0, 2)$ at $x = \tfrac{1}{2}$, separating the chain-rule factor $f(x) = \tfrac{1}{2}$).

---

### 4. Typographical Symbol Substitutions in Theorem 4, Type-III Recursion, Theorem 6, and Appendix B

- **Source locations (`arXiv:2504.14605v1`, `main.tex`)**:
  1. **Theorem 4 initial conditions (line 388)**: prints $\left.\rho_f(x)\right\rvert_{F(x)=0} = 0$ and $\left.\frac{d\rho_f(x)}{dF(x)}\right\rvert_{F(x)=0} = e$ in place of $\tau_f(x)$ (copied from Theorem 2; for $\rho_f$ on $\mathrm{Uniform}(0, 1)$, the right-hand derivative at $0$ is $24/e \ne e$).
  2. **Type-III recursive hierarchy (line 474)**: prints $\nu_f^{(n)}(x) = 2 \sin^2(\pi \mathcal{G}_f^{(n-1)}(x)) \tau_f^{(n-1)}(x)$ in place of $\nu_f^{(n-1)}(x)$ (at $n = 2$, $x = \tfrac{1}{2}$ for $\mathrm{Uniform}(0, 1)$, $\nu_f^{(2)}(\tfrac{1}{2}) = 4 \ne 4e/\pi$).
  3. **Theorems 2, 4, and 6 boundary derivatives at $F(x) = 0$ (lines 237, 388, 512)**: on $X \sim \mathrm{Uniform}(0, 1)$, $F(x) = x$ on $[0, 1]$ and $f(x) = 0$ for $x \le 0$, so the initial derivatives $\rho_f'(0^+) = 24/e$, $\tau_f'(0^+) = e$, and $\nu_f''(0^+) = 4\pi^2$ hold as right-hand derivatives along $[0, \infty)$ (while $\nu_f(0) = 0$ and two-sided $\nu_f'(0) = 0$ hold globally).
  4. **Appendix B intermediate cosine integral (Equation (60), line 766)**: substituting $2\sin^2(\pi F(x)) = 1 - \cos(2\pi F(x))$ into $2 \int e^{itx} \sin^2(\pi F(x)) f(x)\,dx$ prints an extra factor of $\tfrac{1}{2}$ before $\int e^{itx} \cos(2\pi F(x)) f(x)\,dx$, which cancels against an omitted $\tfrac{1}{2}$ at Equation (66) (line 790) so that the final Theorem 7 formula is exact.
- **Formalized repairs and counterexamples**:
  - **Repairs**: `typeIDerangetropy_uniformPDFReal_initial_values` and `typeIIDerangetropy_uniformPDFReal_initial_values` (`UniformODEs.lean`), `typeIIIDerangetropyIter` (`Defs.lean`), `typeIIIDerangetropy_uniformPDFReal_initial_values` (`TypeIII.lean`), and `integral_exp_mul_typeIIIDerangetropy_eq_sub_cos` (`SpectralCharFun.lean`).
  - **Counterexamples (`ErrataCounterexamples.lean`)**: `rightDeriv_typeIDerangetropy_uniformPDFReal_zero_ne_exp_one`, `typeIIIDerangetropyIter_two_uniformPDFReal_ne_printed_at_half`, `not_differentiableAt_deriv_typeIIIDerangetropy_uniformPDFReal_zero`, and `appendixB_extra_half_cos_integral_uniform_ne_charFun`.

---

### 5. Spectral Evolution Normalization, Implicit Hypotheses, and Variance Decay Rate in Theorem 8

- **Source location (`arXiv:2504.14605v1`, `main.tex`, Section 4.3, Theorem 8 and proof, lines 592–660)**:
  Theorem 8 states that if a sequence of random variables $X_n$ has characteristic functions evolving via the linear recurrence
  $$\varphi_n(t) = \mathcal{T}[\varphi_{n-1}](t) = \varphi_{n-1}(t) - \frac{1}{2}\left[\varphi_{n-1}(t + 2\pi) + \varphi_{n-1}(t - 2\pi)\right],$$
  then $\widetilde{X}_n := \sqrt{2\pi^2 n}(X_n - m)$ converges in distribution to $\mathcal{N}(0, 1)$ with *"exponential convergence rate $O(e^{-2\pi^2 n})$ in the variance collapse."*
- **Note**:
  1. **Normalization of $\mathcal{T}$ for $n \ge 2$**: By Euler's identity, $\mathcal{T}[\varphi_\mu](t) = \int_{\mathbb{R}} e^{itx} (2\sin^2(\pi x))\,d\mu(x)$, and iterating gives $\mathcal{T}^n[\varphi_\mu](t) = \int_{\mathbb{R}} e^{itx} (2\sin^2(\pi x))^n\,d\mu(x)$. While $\varphi_1 = \mathcal{T}[\varphi_0]$ equals the Type-III characteristic function when $X_0 \sim \mathrm{Uniform}(0, 1)$ (since $F_0(x) = x$ on $[0, 1]$), for $n \ge 2$ the true Type-III recursion updates the CDF $\mathcal{G}_f^{(n-1)}$ nonlinearly, whereas linear iteration of $\mathcal{T}$ multiplies the base measure by $(2\sin^2(\pi x))^n$. For $X_0 \sim \mathrm{Uniform}(0, 1)$, $\mathcal{T}^2[\varphi_0](0) = \int_0^1 (2\sin^2(\pi x))^2\,dx = \tfrac{3}{2} \ne 1$, so $\mathcal{T}^2[\varphi_0]$ is not the characteristic function of any probability measure. More generally, if $\varphi_0, \varphi_1 = \mathcal{T}[\varphi_0], \varphi_2 = \mathcal{T}[\varphi_1]$ are all characteristic functions of probability measures, then $\int (2\sin^2(\pi x) - 1)^2\,d\mu_0(x) = 1 - 2 + 1 = 0$, forcing $2\sin^2(\pi x) = 1$ $\mu_0$-almost everywhere:
     - **No absolutely continuous initial PDF $f_0$** admits probability measures $\mu_1, \mu_2$ with $\varphi_{\mu_1} = \mathcal{T}[\varphi_{\mu_0}]$ and $\varphi_{\mu_2} = \mathcal{T}[\varphi_{\mu_1}]$.
     - **Any probability-measure sequence satisfying $\varphi_n = \mathcal{T}[\varphi_{n-1}]$ for all $n$ is stationary** ($\mu_n = \mu_0$ for all $n$); for instance, the symmetric two-point distribution $\mu_{\mathrm{sym}} = \tfrac{1}{2}\delta_{1/4} + \tfrac{1}{2}\delta_{3/4}$ has median $\tfrac{1}{2}$, satisfies $\mathcal{T}[\varphi_{\mu_{\mathrm{sym}}}] = \varphi_{\mu_{\mathrm{sym}}}$, and has constant variance $\tfrac{1}{16} > 0$, so its variance does not collapse and $\sqrt{2\pi^2 n}(X_n - \tfrac{1}{2})$ does not converge in distribution to $\mathcal{N}(0, 1)$.
  2. **Second-order Taylor expansion at Equation (40) (line 620)**: Substituting $\varphi_n(t + h) + \varphi_n(t - h) = 2\varphi_n(t) + h^2 \varphi_n''(t) + O(h^4)$ ($h = 2\pi$) into $\varphi_n(t) - \tfrac{1}{2}[\varphi_n(t + h) + \varphi_n(t - h)]$ cancels $\varphi_n(t)$ and yields $-2\pi^2 \varphi_n''(t) + O(h^4)$ rather than $\varphi_n(t) - \pi^2 \varphi_n''(t) + O(h^4)$.
  3. **Polynomial $\Theta(1/n)$ vs. exponential $O(e^{-2\pi^2 n})$ variance collapse**: Under the natural mass-normalized spectral operator $\widehat{\mathcal{T}}[\varphi](t) := \mathcal{T}[\varphi](t)/\mathcal{T}[\varphi](0)$ corresponding to the densities $f_n(x) = \sin^{2n}(\pi x) f_0(x) / \int_{\mathbb{R}} \sin^{2n}(\pi y) f_0(y)\,dy$, Laplace's method around $x = \tfrac{1}{2}$ yields $\widetilde{X}_n = \sqrt{2\pi^2 n}(X_n - \tfrac{1}{2}) \xrightarrow{d} \mathcal{N}(0, 1)$ together with the exact polynomial variance asymptotic $2\pi^2 n\,\mathrm{Var}(X_n) \to 1$ (consistent with lines 632 and 643 of the proof, $\mathrm{Var}(X_n) \sim \frac{1}{2\pi^2 n}$), which precludes $O(e^{-2\pi^2 n})$ exponential variance decay.
  4. **Implicit regularity, support, and centering hypotheses for the mass-normalized limit**: Even on valid $L^2(\mathbb{R})$ probability densities $f_0$, Gaussian convergence of $\sqrt{2\pi^2 n}(X_n - \tfrac{1}{2})$ requires four local conditions around $[0, 1]$ and $x = \tfrac{1}{2}$ (`SpectralConvergence.lean`):
     - **Support in $[0, 1]$**: $\mathrm{Uniform}(0, 2)$ (`uniformPDFReal 0 2`) is smooth and positive at $\tfrac{1}{2}$ with median $1$, yet $\sin^2(\pi x)$ peaks equally at $\tfrac{1}{2}$ and $\tfrac{3}{2}$, keeping $\mathrm{Var}(X_n) \ge \tfrac{1}{4}$ and preventing Gaussian convergence for every centering $m \in \mathbb{R}$.
     - **Centering at $\tfrac{1}{2}$ rather than the median $m$**: For $f_0(x) = 2x\,\mathbf{1}_{[0, 1]}(x)$ (`linearUnitPDF`), $f_0$ is supported on $[0, 1]$, smooth and positive at $\tfrac{1}{2}$, and has median $m = 1/\sqrt{2} \ne \tfrac{1}{2}$, yet $\sin^{2n}(\pi x)$ concentrates $X_n$ around $\tfrac{1}{2}$ rather than $m$.
     - **Strict positivity $0 < f_0(\tfrac{1}{2})$**: For $f_0(x) = 12(x - \tfrac{1}{2})^2\,\mathbf{1}_{[0, 1]}(x)$ (`quadZeroHalfPDF`), $f_0$ is supported on $[0, 1]$, smooth at $\tfrac{1}{2}$, and symmetric with median $\tfrac{1}{2}$, yet $f_0(\tfrac{1}{2}) = 0$ induces a bimodal limit whose rescaled density vanishes too rapidly near $0$.
     - **Continuity of $f_0$ at $\tfrac{1}{2}$**: For $f_0(x) = 2\,\mathbf{1}_{[1/4, 1/2]}(x) + \mathbf{1}_{(1/2, 1]}(x)$ (`stepJumpHalfPDF`), $f_0$ is supported on $[0, 1]$, positive at $\tfrac{1}{2}$, and has median $\tfrac{1}{2}$, yet the jump at $\tfrac{1}{2}$ puts asymptotic mass $\tfrac{2}{3} \ne \tfrac{1}{2}$ on $(-\infty, 0]$.
- **Formalized repair and counterexamples**:
  - **Mass-normalized spectral hierarchy and Gaussian limit (`SpectralCharFun.lean`, `SpectralConvergence.lean`)**: `normalizedSpectralOp`, `normalizedSpectralPDF`, `charFun_pdfMeasure_normalizedSpectralPDF_succ`, `tendsto_sqrt_mul_spectralMass`, `tendsto_charFun_rescaledSpectralMeasure`, `tendsto_probabilityMeasure_rescaledSpectralMeasure`, `tendstoInDistribution_rescaledSpectral`, and `tendsto_variance_normalizedSpectralPDF` (plus unconditional specializations to `TauCeti.Probability.uniformPDFReal 0 1`).
  - **Counterexamples (`ErrataCounterexamples.lean`)**: `spectralShiftOp_sq_charFun_uniformMeasure_zero`, `not_exists_probMeasure_charFun_eq_spectralShiftOp_sq_uniformMeasure`, `not_exists_probMeasure_spectralShiftOp_sq_of_isProbabilityDensity`, `unnormalized_spectral_hierarchy_stationary`, `stationary_symmetric_two_point_witness`, `taylor_second_order_spectralShiftOp_discrepancy`, `inv_mul_cube_le_variance_normalizedSpectralPDF_uniform`, and `not_variance_normalizedSpectralPDF_uniform_isBigO_exp`.
  - **Hypothesis necessity counterexamples (`SpectralHypotheses.lean`)**: `not_tendsto_spectral_uniform_zero_two` (with `quarter_le_variance_normalizedSpectralPDF_uniform_zero_two`, `memLp_uniformPDFReal_zero_two`, `realCdf_uniformPDFReal_zero_two_one`), `not_tendsto_charFun_rescaled_linearUnitPDF_at_median` (with `isProbabilityDensity_linearUnitPDF`, `memLp_linearUnitPDF`, `realCdf_linearUnitPDF_inv_sqrt_two`), `not_tendsto_charFun_rescaled_quadZeroHalfPDF` (with `isProbabilityDensity_quadZeroHalfPDF`, `memLp_quadZeroHalfPDF`, `realCdf_quadZeroHalfPDF_half`), and `not_tendsto_charFun_rescaled_stepJumpHalfPDF` (with `isProbabilityDensity_stepJumpHalfPDF`, `memLp_stepJumpHalfPDF`, `realCdf_stepJumpHalfPDF_half`).

## Source & Attribution

- **Title**: *Generalized Derangetropy Functionals for Modeling Cyclical Information Flow*
- **Author(s)**: Masoud Ataei, Xiaogang Wang
- **Copyright**: Copyright © 2025 Masoud Ataei, Xiaogang Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.14605 (`arXiv:2504.14605v1`); DOI: https://doi.org/10.3390/e27060608; arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Canonical Carriers

All definitions and theorems are stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` mathematical carriers:

- **Binary Shannon entropy**: `Real.binEntropy` (`Mathlib.Analysis.SpecialFunctions.BinaryEntropy`).
- **Probability measures, densities, CDFs & characteristic functions**: `InformationTheory.IsProbabilityDensity` (`PaperLib.InformationTheory.Entropy.Euclidean`), `MeasureTheory.Measure.withDensity`, `MeasureTheory.HasPDF`, `ProbabilityTheory.cdf`, `MeasureTheory.charFun`, `ProbabilityTheory.variance`, and `MeasureTheory.TendstoInDistribution`.
- **Canonical reference distributions**: `TauCeti.Probability.uniformPDFReal`, `TauCeti.Probability.uniformMeasure`, `TauCeti.Probability.laplacePDFReal`, and `ProbabilityTheory.gaussianReal`.
- **Complex contour integration & residues**: `TauCeti.Contour.residue`, `TauCeti.Contour.classicalResidueTheorem_nullHomologous`, `TauCeti.Contour.windingNumber_rectBoundary_eq_one`, and `TauCeti.Contour.residue_eq_of_analyticAt_eventuallyEq_pow_sub_smul`.

## Module Structure

| Module | Contents |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2504_14605/Defs.lean) | `InformationTheory.IsProbabilityDensity` bridges, `pdfMeasure`, `realCdf`, probability integral transform identities, `Real.binEntropy` exponential identities, Definitions 1–3 (`typeIDerangetropy`, `typeIIDerangetropy`, `typeIIIDerangetropy`), `L²(ℝ)` liftings, recursive iterates, and `Uniform(0, 1)` bridges. |
| [`ContourResidues.lean`](Papers/arxiv_2504_14605/ContourResidues.lean) | Meromorphicity on the horizontal strip, origin pole residues (`-e⁻¹` and `e / 24`), uniform vertical-edge exponential bounds, and the rectangular Cauchy residue identity. |
| [`ContourIntegrals.lean`](Papers/arxiv_2504_14605/ContourIntegrals.lean) | Logistic substitution and rectangular contour integration proving $\int_0^1 \sin(\pi z) z^{-z}(1 - z)^{-(1 - z)}\,dz = \pi / e$ (Appendix A) and $\int_0^1 \sin(\pi z) z^z(1 - z)^{1 - z}\,dz = \pi e / 24$. |
| [`EntropyModulated.lean`](Papers/arxiv_2504_14605/EntropyModulated.lean) | PDF preservation and recursive $L^2(\mathbb{R})$ hierarchies for Type-I (Theorem 1) and Type-II (Theorem 3) derangetropy, integrating factors $\mu_1, \mu_2$, first derivatives (including amended Equation (17)), and $C^\infty$ regularity on smooth interior CDF loci. |
| [`UniformODEs.lean`](Papers/arxiv_2504_14605/UniformODEs.lean) | Integrating-factor reductions to $v'' + \pi^2 v = 0$ and second-order nonlinear differential equations with right-hand initial values at $0$ for Type-I (Theorem 2) and Type-II (Theorem 4) derangetropy on $\mathrm{Uniform}(0, 1)$. |
| [`TypeIII.lean`](Papers/arxiv_2504_14605/TypeIII.lean) | Unconditional and logarithmic first derivatives, global $C^\infty(\mathbb{R})$ regularity for smooth densities, PDF preservation and closed-form CDF map $z - \sin(2\pi z)/(2\pi)$ (Theorem 5), and the third-order linear ODE $\nu''' + 4\pi^2 \nu' = 0$ with characteristic polynomial $r^3 + 4\pi^2 r$ (Theorem 6). |
| [`SpectralCharFun.lean`](Papers/arxiv_2504_14605/SpectralCharFun.lean) | Phase-modulated Fourier decomposition of the Type-III characteristic function (Theorem 7 and Appendix B), $\mathrm{Uniform}(0, 1)$ closed forms, recursive spectral shift operator $\mathcal{T}$, and mass-normalized spectral hierarchy $\widehat{\mathcal{T}}$ (`normalizedSpectralPDF`). |
| [`SpectralConvergence.lean`](Papers/arxiv_2504_14605/SpectralConvergence.lean) | Laplace-method asymptotic normalizing mass $\sqrt{n}\,Z_n(f_0) \to f_0(\tfrac{1}{2})/\sqrt{\pi}$, pointwise Gaussian characteristic-function limit, convergence in distribution to `ProbabilityTheory.gaussianReal 0 1`, and exact polynomial variance asymptotic $2\pi^2 n\,\mathrm{Var}(X_n) \to 1$ (amended Theorem 8, plus unconditional `Uniform(0, 1)` specializations). |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2504_14605/ErrataCounterexamples.lean) | Compiling counterexamples on `laplacePDFReal 0 1`, `uniformPDFReal 0 1`, `uniformPDFReal 0 2`, `uniformMeasure 0 1`, and `symmetricQuarterThreeQuarterMeasure` for Items 1–5.3 in `## Formalization Notes`. |
| [`SpectralHypotheses.lean`](Papers/arxiv_2504_14605/SpectralHypotheses.lean) | Hypothesis-necessity counterexamples (`uniformPDFReal 0 2`, `linearUnitPDF`, `quadZeroHalfPDF`, `stepJumpHalfPDF`) for Theorem 8 (Item 5.4 in `## Formalization Notes`). |
