# Applying the Spectral Method for Modeling Linear Filters: Butterworth, Linkwitz--Riley, and Chebyshev Filters (`arXiv:2508.07206v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Konstantin A. Rybakov and Egor D. Shermatov, *Applying the Spectral Method for Modeling Linear Filters: Butterworth, Linkwitz--Riley, and Chebyshev Filters* (`arXiv:2508.07206v2`, *Franklin Open* 2026, 14, 100508), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

During the formalization of Konstantin A. Rybakov and Egor D. Shermatov, *Applying the Spectral Method for Modeling Linear Filters: Butterworth, Linkwitz--Riley, and Chebyshev Filters* (`arXiv:2508.07206v2`, `Article_arXiv_v2.tex`), two statement discrepancies were identified in the compiled LaTeX source and resolved with explicit counterexamples and amended formulations.

### 1. Proportional Block Upper Integration Limit (Section 3, line 217 vs. lines 239--240)

- **Source statement**: Line 217 introduces the proportional block matrix $A$ with gain $a(t) = \chi_{[0, T-\tau]}(t)$ (the indicator function of $[0, T - \tau]$), which is subsequently used in Section 5 (lines 599--616) to compute truncated $L_2([0, T - \tau_\varphi])$ error norms. However, the closed-form matrix entries printed on lines 239--240 evaluate $\int_0^\tau q(i, t) q(j, t)\,dt$ (with upper integration limit $\tau$ rather than $T - \tau$).
- **Counterexample**: Taking $T = 1$, $\tau = 1/4$, and $i = j = 0$ (where $q(0, t) = 1$), the true entry for $a(t) = \chi_{[0, T-\tau]}(t)$ is
  $$A_{00} = \int_0^{1 - 1/4} 1\,dt = \frac{3}{4},$$
  whereas the printed formula $A_{00} = \tau / T$ evaluates to $1/4 \neq 3/4$.
- **Lean formalization**:
  - Counterexample: `Papers.arxiv_2508_07206.erratum_propBlockIndicator_counterexample` in [`SignalModels.lean`](Papers/arxiv_2508_07206/SignalModels.lean).
  - Exact formulas for both indicators: `propBlockEntry_indicator_Icc` (for $\chi_{[0, \tau]}$) and `propBlockEntry_indicator_Icc_sub` (for $\chi_{[0, T - \tau]}$, replacing $\tau$ by $T - \tau$) in [`ElementaryBlocks.lean`](Papers/arxiv_2508_07206/ElementaryBlocks.lean).

### 2. Error Spectrum Formula (Section 5, line 601 vs. line 603)

- **Source statement**: Line 601 defines the output error signal $\delta(t) = x^*(t) - u(t)$ and its non-stationary spectral characteristic $\Delta = \mathbb{S}[\delta]$, where $U = \mathbb{S}[u]$ is the spectrum of the useful signal and $G = \mathbb{S}[g] = U + V$ is the spectrum of the noisy input $g(t) = u(t) + v(t)$ (line 558). Line 603 then writes $\Delta = X^* - G$ instead of $\Delta = X^* - U$, before line 607 reverts to $\mathcal{E} = \sqrt{(X^* - U)^\trans A (X^* - U)}$.
- **Counterexample**: By linearity of $\mathbb{S}$, $\mathbb{S}[x^* - u] = X^* - U$, whereas $X^* - G = X^* - U - V = \Delta - V$, which differs from $\Delta$ whenever $V \neq 0$. Specifically, for $T = 1$, $u(t) = \sin(10\pi t)$, $v(t) = 1$, $g = u + v$, and $x^* = u$, the $0$-th spectral coordinate satisfies $\Delta_0 = \mathbb{S}[u - u]_0 = 0$, whereas $(X^* - G)_0 = \mathbb{S}[u]_0 - \mathbb{S}[u + 1]_0 = -1 \neq 0$.
- **Lean formalization**:
  - Counterexample: `Papers.arxiv_2508_07206.erratum_deltaSpectrum_counterexample` in [`SignalModels.lean`](Papers/arxiv_2508_07206/SignalModels.lean).
  - Linearity identity `spectralTransform_sub` in [`SpectralOperators.lean`](Papers/arxiv_2508_07206/SpectralOperators.lean) and truncated inner-product and quadratic error identities `tsum_spectralTransform_mul_truncIndicatorLp`, `tsum_spectralTransform_truncIndicatorLp_sq`, `tsum_truncIndicatorLp_mul_propBlock_eq_intervalErrorSq`, and `tsum_sub_mul_propBlock_eq_intervalErrorSq` in [`SignalModels.lean`](Papers/arxiv_2508_07206/SignalModels.lean).

## Source & Attribution

- **Title**: *Applying the Spectral Method for Modeling Linear Filters: Butterworth, Linkwitz--Riley, and Chebyshev filters*
- **Author(s)**: Konstantin A. Rybakov, Egor D. Shermatov
- **Copyright**: Copyright © 2026 Konstantin A. Rybakov, Egor D. Shermatov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.07206 (`arXiv:2508.07206v2`); DOI: https://doi.org/10.1016/j.fraope.2026.100508; *Franklin Open* 2026, 14, 100508
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Formalizes all mathematical formulations, algebraic equivalences, integral identities, spectral operator formulas, filter characterizations, error norms, and statistical estimators in Sections 2--5 and the Appendix of `Article_arXiv_v2.tex` (`arXiv:2508.07206v2`), together with concrete counterexamples and repairs for two formula discrepancies documented in `## Formalization Notes`. Floating-point numerical tables and figures in Section 5 and the Appendix serve as empirical visualizations and are not formalized as theorem statements.

## Module Structure

- [`Papers/arxiv-2508.07206.lean`](Papers/arxiv_2508_07206/): Top-level export module importing all submodules below.
- [`Defs.lean`](Papers/arxiv_2508_07206/Defs.lean): Continuous-time signal spaces $L_2(\mathbb{T})$ and $L_2(\mathbb{T}^2)$ on $\mathbb{T} = (0, T]$, orthonormal cosine basis $\{q(i, t)\}_{i=0}^\infty$, spectral transforms, rational and factored transfer functions/operators, elementary block integrals, and pole-zero definitions for Butterworth, Linkwitz--Riley, and Chebyshev Type I/II filters.
- [`SpectralOperators.lean`](Papers/arxiv_2508_07206/SpectralOperators.lean): Cosine `HilbertBasis` Parseval and reconstruction identities, two-dimensional product cosine basis on $L_2(\mathbb{T}^2)$, Volterra integral operator matrix identity $X = W G$ (including causal LTI kernels), Laplace convolution law, and algebraic equivalence of rational and factored transfer functions and spectral operators.
- [`ElementaryBlocks.lean`](Papers/arxiv_2508_07206/ElementaryBlocks.lean): Closed-form cosine-basis entries and algebraic properties of the proportional block $A$ (symmetry, constant gain $A = c E$, and indicator gains $\chi_{[0, \tau]}$ and $\chi_{[0, T - \tau]}$), the integral block $P^{-1}$, the derivative block $P$, and mutual invertibility $P P^{-1} = P^{-1} P = E$.
- [`ShiftBlocks.lean`](Papers/arxiv_2508_07206/ShiftBlocks.lean): Closed-form cosine-basis entries of the natural-extension pure time-shift block $S(\tau)$ (including $S(0) = E$) and the Appendix zero-extension time-advance and time-delay blocks $S^+(\tau)$ and $S^-(\tau)$.
- [`BlockActions.lean`](Papers/arxiv_2508_07206/BlockActions.lean): Spectral matrix action laws for the proportional block $A$, integral block $P^{-1}$, derivative block $P$, and natural-extension pure time-shift block $S(\tau)$, together with integral-block rewriting of rational spectral transfer operators.
- [`SignalModels.lean`](Papers/arxiv_2508_07206/SignalModels.lean): Closed-form spectral characteristics of $\sin(\omega t)$ and $\cos(\omega t)$ (including resonant modes $i \pi = T \omega$), i.i.d. $\mathcal{N}(0, 1)$ characterization of the spectral transform of standard Gaussian white noise via isonormal Gaussian processes, divergence $\mathbb{E}[(\mathcal{E}_0^+)^2] = \sigma^2 L \to \infty$, phase delay $\tau_\varphi$, group delay $\tau_g$, truncated $L_2(\mathbb{T}^*)$ error norms $\mathcal{E}$ and $\mathcal{E}_0 \le \mathcal{E}_0^+$, $A$-matrix quadratic expansions, finite cosine projection convergence, Monte Carlo sample mean and standard deviation estimators, and counterexamples for `## Formalization Notes`.
- [`FilterFamilies.lean`](Papers/arxiv_2508_07206/FilterFamilies.lean): Cutoff frequency scaling ($\hat H$, $\check H$, $\hat W$, $\check W$), ideal low-pass and high-pass complementarity, Butterworth Hurwitz stability, unit-circle root characterization, complex-conjugate pairing, quadratic factorization, squared magnitude responses $|H^{\mathrm{BW}}(i\omega)|^2 = (1 + \omega^{2n})^{-1}$, $|\hat H^{\mathrm{BW}}(i\omega)|^2$, $|\check H^{\mathrm{BW}}(i\omega)|^2$, and Linkwitz--Riley cascade properties.
- [`ChebyshevTypeI.lean`](Papers/arxiv_2508_07206/ChebyshevTypeI.lean): Chebyshev Type I Hurwitz stability, ellipse locus, Joukowski transformation formula, radical and Chebyshev characteristic root equations, quadratic factorization, and squared magnitude responses $|H^{\mathrm{CI}}(i\omega)|^2$, $|\hat H^{\mathrm{CI}}(i\omega)|^2$, and $|\check H^{\mathrm{CI}}(i\omega)|^2$.
- [`ChebyshevTypeII.lean`](Papers/arxiv_2508_07206/ChebyshevTypeII.lean): Chebyshev Type II inversion coordinates, imaginary-axis zeros, inverted Joukowski representation, Hurwitz stability, characteristic root equivalences, quadratic factorizations, exact DC and frequency-axis squared magnitude responses for prototype, low-pass, and high-pass filters (even and odd orders), second-order pole/zero witness, and a non-degenerate $4 \times 4$ spectral matrix instantiation witness.
