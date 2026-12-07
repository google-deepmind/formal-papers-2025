# Formalization of Geoga–Beckman (`arXiv:2503.00492v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records mathematical refutations and statement/proof discrepancies found while formalizing Christopher J. Geoga and Paul G. Beckman, *Fast nonparametric spectral density estimation from irregularly sampled data* (`arXiv:2503.00492v3`, `main.tex`). All counterexamples, disproofs, and amended theorems below are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2503_00492`.

### Refuted Claims

### 1. Literal assumption `(A3)` (`main.tex:1412-1414`, `arXiv:2503.00492v3`)

- **Compiled text**: Assumption `(A3)` treats $H_\alpha(\omega) = \sum_{j=1}^n \alpha_j e^{-2\pi i \omega x_j}$ as equal to $G(\omega) = \int_a^b e^{-2\pi i \omega x} g(x)\,dx$ for $|\omega| < \Omega$.
- **Note**: Both $H_\alpha$ and $G$ extend to entire functions on $\mathbb{C}$. By the identity theorem, agreement on $(-\Omega, \Omega)$ with $\Omega > 0$ implies $H_\alpha(\omega) = G(\omega)$ for all $\omega \in \mathbb{R}$. Since $G(\omega) \to 0$ as $|\omega| \to \infty$ by the Riemann–Lebesgue lemma whereas a finite exponential sum $H_\alpha$ has Cesàro limit $\sum_c |w_c|^2$ for $|H_\alpha(t)|^2$, equality on $(-\Omega, \Omega)$ forces $G \equiv 0$.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2503_00492.exact_A3_refuted` and `Papers.arxiv_2503_00492.exact_A3_impossible` (`Papers/arxiv_2503_00492/Aliasing.lean`).

### 2. Theorem 2 (`\label{thm:aliasing}`, `main.tex:1466-1483`, `arXiv:2503.00492v3`)

- **Compiled statement**: Under assumptions `(A1)`–`(A5)`, for a valid spectral density $S$, i.i.d. sampling locations $x_1, \dots, x_n \sim p$, and weights $\bm{\alpha} \in \mathbb{R}^n$,
  $$P\{\varepsilon(\xi) \ge \beta S(\xi)\} \le 2 \exp\!\left(-\frac{\beta S(\xi)}{2 \|\bm{\alpha}\|_2^2 \int_{E_{\Omega,\xi}} S(\omega)\,d\omega}\right).$$
- **Note**: The proof (`main.tex:2717-2766`) exchanges a finite-sample Chernoff bound at fixed $n$ with the $n, |\omega| \to \infty$ MGF approximation from Lemma 1, and assumes uniform control over all $\omega \in E_{\Omega,\xi}$ (even though $H_\alpha(\omega)$ can stay $\Omega(1)$ uniformly on parts of $E_{\Omega,\xi}$ as $\|\bm{\alpha}\|_2^2 \to 0$).
- **Joint non-vacuity and Lean disproofs**:
  - `Papers.arxiv_2503_00492.standing_hypotheses_aliasing_nonempty` exhibits a symmetric probability density `twoBoxPDF` on $[-101/100, 101/100]$, a valid spectral density `twoBoxSpectralDensity`, $\Omega = 1/4$, $\xi = 0$, $n = 4$, and $\alpha_j = 1/4$ jointly satisfying `(A1)`, `(A2)`, `IsSpectralDensity S`, exact `(A4)` root $\varphi(\Omega) = 0$, `(A5)` ($\|\alpha\|_1 = 1$), $S(0) = 1/100 > 0$, $\int_{E_{\Omega,\xi}} S = 1 > 0$, and exact expected window recovery $\mathbb{E}[H_\alpha(\omega)] = G(\omega)$ for $g = p$.
  - `Papers.arxiv_2503_00492.thm_aliasing_refuted` provides a counterexample to the literal inequality under all standing and local hypotheses (at $n = 4, \beta = 64$, the left-hand probability is $1$ while the right-hand bound is $2 e^{-32/25} < 1$).
  - `Papers.arxiv_2503_00492.thm_aliasing_refuted_for_all_ge_four` proves that for every $n \ge 4$ with uniform weights $\alpha_{n,j} = 1/n$, we have $\|\alpha_n\|_1 = 1$, $\|\alpha_n\|_2^2 = 1/n \to 0$, and $\mathbb{E}[\|H_{\alpha_n} - G\|_{L^2([-\Omega,\Omega])}^2] \le 1/(2n) \to 0$, yet $P\{\varepsilon(0) \ge 64 S(0)\} = 1 > 2 \exp(-8n/25)$ for all $n \ge 4$ while $2 \exp(-8n/25) \to 0$.
- **Downstream results**: Corollary 2 (`\label{cor:rate}`, `main.tex:1683-1694`) cites a variant of Theorem 2 in its informal proof (`main.tex:2768-2805`), but its repaired expectation bound does not depend on Theorem 2 and is proved unconditionally from the $\ell^1$ expectation bound `Papers.arxiv_2503_00492.expectation_aliasingBias_le_norm_one_sq`.

### Amended Statement and Proof Discrepancies

### 3. Theorem 1 (`\label{thm:recovery}`, `main.tex:837-844` and `main.tex:2552-2591`)

- **Discrepancies**:
  1. **Chebyshev exponent**: An $n$-point Chebyshev interpolant has degree $n - 1$, so the Bernstein-ellipse error factor is $\rho^{-(n-1)} = e^{-(n-1)\log \rho}$, not $\rho^{-n}$. At $n = 1, \Omega = 1/20, \rho = 10, x = [0], g = 10\,\mathbf{1}_{[9/10, 1]}$, the stated $\rho^{-n}$ bound has no solution $\alpha \in \mathbb{R}^1$ (`Papers.arxiv_2503_00492.thm_recovery_literal_false_n_one`).
  2. **Complex windows require complex weights**: Theorem 1 states existence of real weights $\bm{\alpha} \in \mathbb{R}^n$ without restricting $g$ to be real-valued. For $g \equiv i$ on $[0, 1]$ with $n = 2, x = [0, 1], \Omega = 1/100, \rho = 100$, even with amended exponent $-(n-1)\log\rho$, no real $\alpha \in \mathbb{R}^2$ satisfies the inequality (`Papers.arxiv_2503_00492.thm_recovery_literal_false_complex_g`).
  3. **NUFT matrix invertibility (`main.tex:2562`)**: The proof asserts that $\mathcal{F} \bm{\alpha} = \bm{b}$ has a unique solution for any $a \le x_1 < \dots < x_n \le b$ and $\Omega > 0$. At $n = 2, x = [0, 1], \Omega = 1/\sqrt{2}$, the Chebyshev nodes $\omega_0 = 1/2, \omega_1 = -1/2$ produce $\mathcal{F}_{01} = e^{-\pi i} = -1 = e^{\pi i} = \mathcal{F}_{11}$, giving $\det \mathcal{F} = 0$ (`Papers.arxiv_2503_00492.nuftMatrix_singular_example`).
  4. **Ellipse imaginary-part factor (`main.tex:2575-2587`)**: Bounding $|z| \le (\rho + \rho^{-1})/2$ on the Bernstein ellipse $E_\rho$ yields $\rho + \rho^{-1}$ in the exponent, whereas $|\mathrm{Im}\,z| \le (\rho - \rho^{-1})/2$ yields the sharper bound $\rho - \rho^{-1}$.
- **Repairs**:
  - `Papers.arxiv_2503_00492.thm_recovery_of_invertible_real` and `Papers.arxiv_2503_00492.thm_recovery_of_invertible_complex` prove the sharp $\rho - \rho^{-1}$ bound whenever $\det \mathcal{F} \ne 0$.
  - `Papers.arxiv_2503_00492.thm_recovery_repaired` and `Papers.arxiv_2503_00492.thm_recovery_repaired_complex` prove the unconditional bound with exponent $-(n-1)\log\rho$ for all strictly increasing nodes $x$ in $[a, b]$ via analytic perturbation of $x$ and a compactness/homogeneity limit argument.

### 4. Corollary 1 (`\label{cor:recovery}`, `main.tex:858-878`)

- **Note**: With the amended exponent $-(n-1)\log \rho$, the proof's choice $\rho = 3$ (`main.tex:874-877`) does not suffice at the boundary: at $n = 36, \Omega(b-a) = 1/5$, the factor $2 \exp(\pi/3 - 35 \log 3)$ exceeds $10^{-16}$.
- **Formalization**: Choosing $\rho = 4$ gives $\frac{17\pi}{40} < \log 4$ and $\frac{4}{3} \cdot 4^{-34} < 10^{-16}$, establishing the corollary with exponent $-(n-1)\log 4$ for all $n > 0$ and $\Omega \le (n - 35)/(5(b-a))$ in `Papers.arxiv_2503_00492.cor_recovery_real` and `Papers.arxiv_2503_00492.cor_recovery_complex`.

### 5. Kaiser window Fourier pair (`\label{eq:kaiser}`, `main.tex:972-981`)

- **Note**: Under $G(\omega) = \int_{-1/2}^{1/2} e^{-2\pi i \omega x} g(x)\,dx$, substituting $u = 2x$ produces phase $-i \pi \omega u$, so the frequency variable in the transform is $\pi \omega$ rather than $2\pi \omega$ (and the piecewise formula requires $0 \le \beta$). At $\beta = 0, \omega = 1/2$, `\eqref{eq:kaiser}` evaluates to $0$ while the true Fourier transform is $2 c_0 / \pi \ne 0$; at $L^2$-normalized $\beta = 1, \omega = \sqrt{\pi^2 + 1}/(2\pi)$, `\eqref{eq:kaiser}` gives $0$ while the true transform is strictly positive (`Papers.arxiv_2503_00492.kaiserWindow_paper_formula_false`).
- **Formalization**: `Papers.arxiv_2503_00492.windowFourier_kaiserWindow` and `Papers.arxiv_2503_00492.windowFourier_kaiserWindow_cases`.

### 6. GPSS $L^2$ norm exponent (`main.tex:1222-1225`)

- **Note**: The inline sentence after `\eqref{eq:GEP-matrices}` writes the unsquared $L^2$ norm $\Vert \sum_{j=1}^n \beta_j e^{-2\pi i \omega x_j} \Vert_{L^2([-W,W])} = \bm{\beta}^* \bm{A} \bm{\beta}$, missing the square. At $n = 1, x = [0], \beta = [1], W = 1$, the unsquared norm is $\sqrt{2} \ne 2 = \beta^* A \beta$ (`Papers.arxiv_2503_00492.gpss_text_missing_sq_counterexample`).
- **Formalization**: `Papers.arxiv_2503_00492.sincKernelMatrix_quadForm`.

### 7. Corollary 2 (`\label{cor:rate}`, `main.tex:1683-1694`, `main.tex:2785`)

- **Note**: The theorem statement only assumes $\xi_n < \Omega_n$, whereas the proof (`main.tex:2785`) assumes $\xi_n \ge 0$. For negative sequences such as $\xi_n = -\Omega_n$ with $\Omega_n = n + 1$, the uncontrolled band $E_{\Omega_n, \xi_n}$ contains $(0, \infty)$ (`Papers.arxiv_2503_00492.uncontrolledBand_tail_integral_lower_bound`), so $\mathbb{E}[\varepsilon(\xi_n)] \ge 1$ fails to decay even under `(A1)`–`(A2)`, `(A5)`, and $\varphi(\Omega_n) = 0$ (`Papers.arxiv_2503_00492.cor_rate_literal_false_neg_xi`).
- **Formalization**: Assuming $|\xi_n| < \Omega_n$ and $\Omega_0 < \Omega_n - |\xi_n|$ yields $\mathbb{E}[\varepsilon(\xi_n)] \le K^2 C_0 (\Omega_n - |\xi_n|)^{-2\nu}/\nu$ (`Papers.arxiv_2503_00492.cor_rate_repaired` and `Papers.arxiv_2503_00492.cor_rate_repaired_nonneg`).

### 8. Lemma 1 (`\label{lemma:dist}` and `\eqref{eq:H_mgf}`, `main.tex:2595-2634`)

- **Discrepancies**:
  1. **Standardization**: Under `(A5)` ($\sup_n \|\bm{\alpha}_n\|_1 < \infty$), any Lyapunov/Feller condition $\max_j |\alpha_{n,j}|/\|\bm{\alpha}_n\|_2 \to 0$ forces $\|\bm{\alpha}_n\|_2 \to 0$ (`Papers.arxiv_2503_00492.norm_l2_tendsto_zero_of_l1_bounded_lyapunov`), so the unstandardized sum $H_{\alpha_n}(\omega_n)$ collapses to $0$ and its unstandardized MGF converges to $1$ for all $t \in \mathbb{R}$ (`Papers.arxiv_2503_00492.tendsto_unstandardized_mgf_one`); a non-degenerate limit requires standardizing by $\|\bm{\alpha}_n\|_2^{-1}$.
  2. **Missing Lyapunov condition**: `(A2)` and `(A5)` alone do not yield a complex-normal limit or `\eqref{eq:H_mgf}`; for $p = \frac{1}{2}\mathbf{1}_{[-1,1]}$ and $\alpha_n = (1, 0, \dots, 0)$, $|H_{\alpha_n}(\omega)|^2 \equiv 1$ gives MGF $e^{1/2} \ne 2$ at $t = 1/2$ (`Papers.arxiv_2503_00492.lemma_dist_literal_false_without_lyapunov`).
  3. **Fixed-frequency covariance vs. high-frequency collapse**: At fixed $\omega \in \mathbb{R}$, centering by the exact mean $(\sum_j \alpha_{n,j}) \varphi(\omega)$ (which has imaginary part $(\sum_j b_{n,j}) \varphi(\omega)$ when $\alpha$ is complex) and standardizing by $\|\alpha_n\|_2^{-1}$ yields a centered bivariate normal limit with covariance $S_0 = \lim_n \|\alpha_n\|_2^{-2} \Sigma_n(\omega)$ under Lyapunov regularity (`Papers.arxiv_2503_00492.lemma_dist_clt_fixed`, and automatically for real weights via `Papers.arxiv_2503_00492.lemma_dist_clt_fixed_real`). Dropping the centering and collapsing $S_0 \to \frac{1}{2} I_2$ further requires $|\omega_n| \to \infty$ and $\|\alpha_n\|_2^{-1} \|\alpha_n\|_1 |\varphi(\omega_n)| \to 0$ (`Papers.arxiv_2503_00492.lemma_dist_clt`). (Note also the typographical `"\omega \to 0"` for $\omega \to \infty$ at `main.tex:2712-2713`.)
  4. **Standardization and frequency-growth role in MGF convergence (`t < 1`)**: Under the asymptotic hypotheses of `lemma:dist` (`(A2)`, `(A5)`, Lyapunov regularity, $|\omega_n| \to \infty$, and $\|\alpha_n\|_2^{-1} \|\alpha_n\|_1 |\varphi(\omega_n)| \to 0$), the standardized MGF $\mathbb{E}[\exp(t \|\alpha_n\|_2^{-2} |H_{\alpha_n}(\omega_n)|^2)]$ converges to $(1 - t)^{-1}$ for **all** $t < 1$ (`Papers.arxiv_2503_00492.lemma_dist_mgf`). Note that the informal proof (`main.tex:2700-2706`) argues uniform integrability from the unstandardized bound $|H_\alpha(\omega)| \le \|\alpha\|_1 = O(1)$ (which gives only the trivial limit $1$ for the unstandardized MGF; uniform integrability of the *standardized* exponential moments for all $t < 1$ uses $|\omega_n| \to \infty$ via asymptotic sub-Gaussian cosine control). Moreover, `Papers.arxiv_2503_00492.lemma_dist_standardized_mgf_three_spike_blowup` shows that $|\omega_n| \to \infty$ cannot be weakened to fixed frequency $\omega = 1$ with $\varphi(1) = \varphi(2) = 0$: there exists a symmetric three-spike PDF with $\varphi(1) = \varphi(2) = 0$ and uniform weights $\alpha_{m,j} = 1/(3(m+1))$ satisfying `(A2)`, `(A5)`, and the Lyapunov condition for which the standardized MGF at $\omega = 1$ and $t = 19/20 < 1$ diverges to $+\infty$.

## Source & Attribution

- **Title**: *Fast nonparametric spectral density estimation from irregularly sampled data*
- **Author(s)**: Christopher J. Geoga, Paul G. Beckman
- **Copyright**: Copyright © 2025 Christopher J. Geoga, Paul G. Beckman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.00492 (`arXiv:2503.00492v3`); arXiv stat.ME (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This Lean 4 formalization covers the mathematical definitions, window-recovery analysis, Kaiser and GPSS kernel properties, aliasing-bias decompositions, distributional asymptotics, and statement counterexamples/repairs in `main.tex` (`arXiv:2503.00492v3`), proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2503_00492`.

Two central theoretical claims in the source paper—the exact equality form of assumption `(A3)` and the finite-sample exponential aliasing concentration bound (`thm:aliasing`)—do not hold as stated under all stated standing and local hypotheses and are formally disproved rather than assumed or wrapped; the remaining discrepancies in `thm:recovery`, `cor:recovery`, `eq:kaiser`, the `eq:GPSS-optimization` text, `cor:rate`, and `lemma:dist` / `eq:H_mgf` are documented via explicit counterexamples and proved in amended form (see `## Formalization Notes`). Sections 2.4 (complexity discussion and Table 1), Section 3 (numerical runtime and accuracy experiments and figures), Section 4 (discussion), and Appendix 3 (additional numerical experiments) describe empirical computations and software (`IrregularSpectra.jl`) rather than formal mathematical theorems.

## Module Map

- `Papers/arxiv_2503_00492.lean`: Public umbrella module importing all eight leaf modules.
- `Papers/arxiv_2503_00492/Defs.lean`: Core definitions and APIs—`windowFourierComplex`, `windowFourier`, `weightedFourierSumComplex`, `weightedFourierSum`, `weightedFourierSumPos`, `chebFreqNodes`, `nuftMatrix`, `irTrapWeights` (and telescoping sum), `sincKernelMatrix` (and $L^2$ quadratic form identity), `IsSpectralDensity`, `spectralCovariance`, `spectralEstimator`, `uncontrolledBand`, `aliasingBias`, expected estimator convolution formula (`expectation_spectralEstimator_eq`), `IsSymmetricSamplingPDF`, `samplingCharFun`, and Riemann–Lebesgue decay (`tendsto_samplingCharFun_cocompact`).
- `Papers/arxiv_2503_00492/Recovery.lean`: Unit-box window Fourier transform (`windowFourier_unit_eq_sinc`, `discreteWindowSum_eq_windowFourier_unit`), strict spectral concentration bound (`spectralConcentration_lt_one`), sine matrix rank bound (`rank_sin_sub_matrix_le_two`), complex Bernstein-ellipse Chebyshev interpolation bound (`norm_sub_chebyshevZeroInterpolant_complex_le`), literal `thm:recovery` counterexamples (`nuftMatrix_singular_example`, `thm_recovery_literal_false_n_one`, `thm_recovery_literal_false_complex_g`), repaired window recovery theorems (`thm_recovery_of_invertible_real`, `thm_recovery_of_invertible_complex`, `thm_recovery_repaired`, `thm_recovery_repaired_complex`), and `cor:recovery` via $\rho = 4$ (`cor_recovery_real`, `cor_recovery_complex`).
- `Papers/arxiv_2503_00492/WindowKaiser.lean`: $L^2$-normalized Kaiser window existence (`kaiserWindow_exists_l2_normalized`), exact Fourier transform pair (`windowFourier_kaiserWindow`, `windowFourier_kaiserWindow_cases`), counterexample to the factor-of-2 typo in `eq:kaiser` (`kaiserWindow_paper_formula_false`), GPSS sinc kernel quadratic form, PSD property, monotonicity (`sincKernelMatrix_quadForm`, `sincKernelMatrix_posSemidef`, `sincKernelMatrix_quadForm_mono`), and missing-square counterexample (`gpss_text_missing_sq_counterexample`).
- `Papers/arxiv_2503_00492/Aliasing.lean`: Bias decomposition (`expectation_spectralEstimator_decomp`, `expectation_spectralEstimator_controlled_split`, `aliasingBias_eq_lower_add_upper`), exact expectations (`expectation_weightedFourierSum_norm_sq`, `expectation_aliasingBias_eq`), $\ell^1$ bound (`expectation_aliasingBias_le_norm_one_sq`), `(A3)` impossibility (`exact_A3_refuted`, `exact_A3_impossible`), joint non-vacuity (`standing_hypotheses_aliasing_nonempty`), `thm:aliasing` refutations (`thm_aliasing_refuted`, `thm_aliasing_refuted_for_all_ge_four`), negative-frequency counterexample (`uncontrolledBand_tail_integral_lower_bound`, `cor_rate_literal_false_neg_xi`), and repaired decay rate (`cor_rate_repaired`, `cor_rate_repaired_nonneg`).
- `Papers/arxiv_2503_00492/DistributionMoments.lean`: $2 \times 2$ covariance matrix `distCovMatrix`, exact first/second moments (`lemma_dist_moments`), PSD property (`lemma_dist_covMatrix_posSemidef`), multivariate Gaussian quadratic-form MGF (`mgf_norm_sq_multivariateGaussian`, `mgf_norm_sq_multivariateGaussian_two_smul`), and `toEuclideanTwo` embedding helpers.
- `Papers/arxiv_2503_00492/DistributionCounterexamples.lean`: Counterexamples demonstrating necessity of the Lyapunov regularity condition (`lemma_dist_literal_false_without_lyapunov`) and of the $|\omega_n| \to \infty$ frequency-growth condition (`lemma_dist_standardized_mgf_three_spike_blowup`, diverging at $t = 19/20 < 1$ when $\omega = 1$ is held fixed), together with $\ell^1$-bounded Lyapunov norm collapse (`norm_l2_tendsto_zero_of_l1_bounded_lyapunov`).
- `Papers/arxiv_2503_00492/DistributionCLT.lean`: Repaired standardized multivariate Lindeberg–Feller CLTs—fixed-frequency centered bivariate CLT with normalized `distCovMatrix` (`lemma_dist_clt_fixed`, real-weight specialization `lemma_dist_clt_fixed_real`) and high-frequency $|\omega_n| \to \infty$ CLT (`lemma_dist_clt`).
- `Papers/arxiv_2503_00492/Distribution.lean`: Repaired standardized MGF convergence for all $t < 1$ (`lemma_dist_mgf`) and unstandardized MGF collapse to $1$ (`tendsto_unstandardized_mgf_one`).

## Source-to-Lean Correspondence

| Source label (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2503_00492.*`) | Notes |
|:--- |:--- |:--- |
| `eq:sdf`, `eq:shat`, `eq:quad-g` | `IsSpectralDensity`, `spectralCovariance`, `spectralEstimator`, `weightedFourierSum`, `windowFourier` | Canonical Wiener–Khinchin and estimator definitions |
| `eq:Gn_int` | `windowFourier_unit_eq_sinc`, `windowFourier_unit_int`, `discreteWindowSum_eq_windowFourier_unit` | Unit box Fourier transform and DFT match |
| `eq:bias_decomp` | `expectation_spectralEstimator_eq`, `expectation_spectralEstimator_decomp`, `expectation_spectralEstimator_controlled_split`, `aliasingBias_eq_lower_add_upper` | Expectation convolution and controlled/aliasing split |
| `eq:irtrap` | `irTrapWeights`, `sum_irTrapWeights` | Irregular trapezoidal rule and telescoping sum |
| `eq:weights_linsys`, `thm:recovery` | `chebFreqNodes`, `nuftMatrix`, `norm_sub_chebyshevZeroInterpolant_complex_le`, `nuftMatrix_singular_example`, `thm_recovery_literal_false_n_one`, `thm_recovery_literal_false_complex_g`, `thm_recovery_of_invertible_real`, `thm_recovery_of_invertible_complex`, `thm_recovery_repaired`, `thm_recovery_repaired_complex` | Literal counterexamples and amended bounds (`## Formalization Notes`) |
| `cor:recovery` | `cor_recovery_real`, `cor_recovery_complex` | Proved via $\rho = 4$ (`## Formalization Notes`) |
| `eq:conc` | `spectralConcentration`, `spectralConcentration_lt_one` | Strictly sub-unit spectral concentration |
| `eq:kaiser` | `kaiserWindow`, `kaiserWindow_exists_l2_normalized`, `windowFourier_kaiserWindow`, `windowFourier_kaiserWindow_cases`, `kaiserWindow_paper_formula_false` | Exact $\pi \omega$ pair and counterexample (`## Formalization Notes`) |
| `eq:GPSS-optimization`, `eq:GEP-matrices` | `sincKernelMatrix`, `sincKernelMatrix_quadForm`, `sincKernelMatrix_posSemidef`, `sincKernelMatrix_quadForm_mono`, `gpss_text_missing_sq_counterexample` | PSD quadratic forms and missing-square counterexample (`## Formalization Notes`) |
| `main.tex:1317` | `rank_sin_sub_matrix_le_two` | Rank $\le 2$ bound on sine factor matrix |
| `(A1)`–`(A5)`, `eq:epsj` | `IsSymmetricSamplingPDF`, `samplingCharFun`, `uncontrolledBand`, `aliasingBias`, `exact_A3_refuted`, `exact_A3_impossible` | Sampling assumptions and `(A3)` impossibility (`## Formalization Notes`) |
| `thm:aliasing` | `standing_hypotheses_aliasing_nonempty`, `thm_aliasing_refuted`, `thm_aliasing_refuted_for_all_ge_four` | Refuted under all standing hypotheses (`## Formalization Notes`) |
| `cor:rate` | `uncontrolledBand_tail_integral_lower_bound`, `cor_rate_literal_false_neg_xi`, `cor_rate_repaired`, `cor_rate_repaired_nonneg` | Negative-frequency counterexample and repaired rate (`## Formalization Notes`) |
| `lemma:dist`, `eq:H_mgf`, `eq:mvn_qform_mgf` | `distCovMatrix`, `lemma_dist_moments`, `lemma_dist_covMatrix_posSemidef`, `mgf_norm_sq_multivariateGaussian`, `lemma_dist_literal_false_without_lyapunov`, `lemma_dist_standardized_mgf_three_spike_blowup`, `norm_l2_tendsto_zero_of_l1_bounded_lyapunov`, `lemma_dist_clt_fixed`, `lemma_dist_clt_fixed_real`, `lemma_dist_clt`, `lemma_dist_mgf`, `tendsto_unstandardized_mgf_one` | Exact moments, fixed-frequency and high-frequency standardized CLTs, necessity counterexamples, and MGF for $t < 1$ (`## Formalization Notes`) |

## Build and Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2503_00492'
lake exe axioms --module 'Papers.arxiv_2503_00492'
```
