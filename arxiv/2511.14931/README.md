# Information Criteria Fail for Dynamical Systems: Sampling Rate and Dimension Dependence

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical theory, ordinary differential equation models, Gaussian
likelihood and Akaike Information Criterion (AIC) reductions, discrete and continuum signal-variance
analysis, and sampling-rate and system-dimension crossover laws from `arXiv:2511.14931v1`.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing the compiled LaTeX source
`Utkarsh.tex` of:

* Kumar Utkarsh and Daniel M. Abrams, *"Information Criteria Fail for Dynamical Systems: Sampling
  Rate and Dimension Dependence"*, `arXiv:2511.14931` (`arXiv:2511.14931v1`, submitted 2025-11-18).

Each item below cites the exact compiled location in `Utkarsh.tex` (`arXiv:2511.14931v1`), explains
the mathematical discrepancy under the paper's standing assumptions, points to a compiling Lean 4
counterexample on positive system parameters, and points to the proved amended statement.

---

### 1. Exponent of $x_0$ in Upper Crossover Eq. (3) and Critical Sample Size Eq. (4)

- **Compiled source location (`arXiv:2511.14931v1`)**:
  - Section II, Eq. (3) (`Utkarsh.tex` line 93) and Figure 1 caption
    (`Utkarsh.tex` line 102):
    $$f_c^{(2)} = \frac{M^{3/2}\lambda x_0^2}{4\sqrt{3}\sigma}.$$
  - Section II, Eq. (4) (`Utkarsh.tex` line 112), immediately
    following the inline equation $f = M^{3/2}\lambda x_0 / (4\sqrt{3}\sigma)$ on line 110:
    $$M_c = \left(\frac{4\sqrt{3}\sigma f}{\lambda x_0^2}\right)^{2/3}.$$
- **Note**:
  In Appendix A.1.2 (`Utkarsh.tex` lines 286--293), the high-frequency residual sum of squares
  difference is $\Delta\mathrm{RSS} \approx x_0^2 M^3 \lambda^2 / (12 f^2)$, and setting
  $\Delta\mathrm{AIC} \approx 4 - \Delta\mathrm{RSS}/\sigma^2 = 0$ gives
  $f^2 = M^3 \lambda^2 x_0^2 / (48 \sigma^2)$. Taking the positive square root yields
  $$f_c^{(2)} = \frac{M^{3/2}\lambda |x_0|}{4\sqrt{3}\sigma}$$
  (matching Appendix A.1.2 line 292 and Section II line 110 for $x_0 > 0$), with $|x_0|$ to the
  first power rather than $x_0^2$. Solving $4 - x_0^2 M^3 \lambda^2 / (12 f^2 \sigma^2) = 0$ for
  $M > 0$ at fixed $f > 0$ likewise gives
  $$M_c = \left(\frac{4\sqrt{3}\sigma f}{\lambda |x_0|}\right)^{2/3}$$
  rather than dividing by $x_0^2$. (In Figure 1, the numerical parameter choice $x_0 = 1$ gives
  $x_0^2 = x_0 = 1$, leaving the formula's evaluation at $x_0 = 1$ unaffected; for any $x_0 > 0$
  with $x_0 \neq 1$, substituting either printed formula into
  $4 - x_0^2 M^3 \lambda^2 / (12 f^2 \sigma^2)$ yields $4(1 - x_0^{-2}) \neq 0$.)
- **Lean counterexamples**:
  - `Papers.arxiv_2511_14931.decayHighFreqDeltaAIC_printed_upperCrossover_ne_zero` and concrete
    positive witness `Papers.arxiv_2511_14931.decayHighFreqDeltaAIC_printed_upperCrossover_witness`
    at $(M, x_0, \lambda, \sigma) = (12, 2, 1, 8)$ (`Papers/arxiv_2511_14931/DecaySampling.lean`).
  - `Papers.arxiv_2511_14931.decayHighFreqDeltaAIC_printed_criticalSampleSize_ne_zero` and
    concrete positive witness
    `Papers.arxiv_2511_14931.decayHighFreqDeltaAIC_printed_criticalSampleSize_witness` at
    $(x_0, \lambda, \sigma, f) = (2, 1, 8, 10)$ (`Papers/arxiv_2511_14931/DecaySampling.lean`).
- **Amended Lean statements**:
  - `Papers.arxiv_2511_14931.decayUpperCrossoverFreq`,
    `Papers.arxiv_2511_14931.decayUpperCrossoverFreq_of_pos`, and
    `Papers.arxiv_2511_14931.decayHighFreqDeltaAIC_eq_zero_iff`
    (`Papers/arxiv_2511_14931/DecaySampling.lean`).
  - `Papers.arxiv_2511_14931.decayCriticalSampleSize`,
    `Papers.arxiv_2511_14931.decayCriticalSampleSize_of_pos`, and
    `Papers.arxiv_2511_14931.decayHighFreqDeltaAIC_eq_zero_iff_sampleSize`
    (`Papers/arxiv_2511_14931/DecaySampling.lean`).

---

### 2. Discrete Low-Frequency Variance Regime Condition ($\lambda \ll f \ll M\lambda$ vs. $f \ll \lambda$)

- **Compiled source location (`arXiv:2511.14931v1`)**:
  - Section II (`Utkarsh.tex` line 85) and Appendix A.1.1 heading and derivation (`Utkarsh.tex`
    lines 258--263): states under the heading $f \ll \lambda$ (with sample indices
    $j = 0, 1, \dots, M - 1$ specified on line 254) that "only the first $\sim f/\lambda$ points
    contain significant signal" and $\mathrm{Var}[e^{-j\lambda/f}] \approx f / (2 M \lambda)$.
- **Note**:
  For the continuous-time variance function $g(\Lambda)$ (`signalVarianceG`), the asymptotic
  $g(\Lambda) \sim 1 / (2\Lambda) = f / (2 M \lambda)$ holds whenever $\Lambda = \lambda M / f \to
  \infty$ (`tendsto_mul_signalVarianceG_atTop`). For the discrete 0-indexed sample variance over
  $j = 0, \dots, M - 1$ at fixed $M \ge 2$, however, taking $f / \lambda \to 0^+$ leaves the $j = 0$
  sample equal to $e^0 = 1$ while all $j \ge 1$ samples tend to $0$, so
  $\mathrm{Var}[e^{-j\lambda/f}] \to (M - 1) / M^2 > 0$ whereas $f / (2 M \lambda) \to 0$. Having
  $\sim f / \lambda$ signal-bearing points requires $1 \ll f / \lambda \ll M$ (equivalently
  $\lambda / f \to 0$ and $M \lambda / f \to \infty$, as in Figure 1 where $\lambda = 0.1$,
  $f_c^{(1)} = 5 = 50\lambda$, and $M = 2000$), in which regime the discrete variance is indeed
  asymptotic to $f / (2 M \lambda)$.
- **Lean counterexample**:
  - `Papers.arxiv_2511_14931.tendsto_empiricalVariance_sampledDecay_ultra_sparse` and
    `Papers.arxiv_2511_14931.tendsto_empiricalVariance_sampledDecay_div_ultra_sparse`
    (`Papers/arxiv_2511_14931/DecaySampling.lean`).
- **Amended Lean statements**:
  - `Papers.arxiv_2511_14931.tendsto_empiricalVariance_sampledDecay_intermediate_sparse` and
    `Papers.arxiv_2511_14931.tendsto_deltaRSS_sampledDecay_intermediate_sparse`
    (`Papers/arxiv_2511_14931/DecaySampling.lean`).

---

### 3. Fixed-Total-Effort (Case 2, $M N = C$) Crossover Equations and Existence Threshold

- **Compiled source location (`arXiv:2511.14931v1`)**:
  - Section III, enumerated item 2 (`Utkarsh.tex` line 188):
    `($MN = C$), $N = 2/[C\ln(1 + S/\sigma^2)]$ (here $S$ depends on $M = C/N$ so $\Ncrit^{(MN)}$ is implicit; two positive solutions exist);`
  - Appendix B, Case 2 (`Utkarsh.tex` lines 330, 335, and 347): after writing
    $\Delta\mathrm{AIC} = 2 - C \ln[1 + x(0)^2 g(\lambda C \Delta t / N) / \sigma^2]$ on line 330,
    line 335 substitutes $g(\alpha) \approx 1/(2\alpha)$ to write
    $$N_{\mathrm{crit}}^{(\mathrm{low})} \approx
      \frac{2}{C \ln\!\left(1 + \frac{x(0)^2}{2\lambda C \Delta t \sigma^2}\right)},$$
    and line 347 states that Case 2 exhibits two crossovers.
- **Note**:
  1. Substituting $M N = C$ into Eq. (7) $\Delta\mathrm{AIC} = 2 - N M \ln(1 + S(N)/\sigma^2) = 0$
     replaces the product $N M$ by $C$, yielding $C \ln(1 + S(N)/\sigma^2) = 2$, i.e.,
     $2 / [C \ln(1 + S(N)/\sigma^2)] = 1$ rather than $N = 2 / [C \ln(1 + S(N)/\sigma^2)]$. At any
     crossover dimension $N_{\mathrm{crit}} \neq 1$ (including both crossovers on Figure 3's
     parameters $(C, x_0, \lambda, \Delta t, \sigma) = (1250, 2, 1, 1/10, 8)$), the right-hand side
     equals $1 \neq N_{\mathrm{crit}}$.
  2. Substituting $g(\alpha) \approx 1/(2\alpha)$ with $\alpha = \lambda C \Delta t / N$ gives
     $g(\lambda C \Delta t / N) \approx N / (2\lambda C \Delta t)$; inserting this into line 330's
     equation $2 - C \ln(1 + x(0)^2 g(\lambda C \Delta t / N) / \sigma^2) = 0$ yields
     $$N_{\mathrm{crit}}^{(\mathrm{low})} =
       \frac{2\lambda C \Delta t \sigma^2}{x(0)^2}\left(e^{2/C} - 1\right),$$
     which agrees with line 335's expression only to leading order $4\lambda \Delta t \sigma^2 /
     x(0)^2$ when both $2/C \ll 1$ and $x(0)^2 / (2\lambda C \Delta t \sigma^2) \ll 1$.
  3. Because $g : (0, \infty) \to \mathbb{R}$ is bounded above by its unique global maximum
     $g(\alpha_*) \approx 0.06614$ at $\alpha_* \in (3, 4)$, the equation
     $2 - C \ln(1 + x_0^2 g(\lambda C \Delta t / N) / \sigma^2) = 0$ admits two distinct positive
     solutions if and only if $C \ln(1 + x_0^2 g(\alpha_*) / \sigma^2) > 2$ (which holds for
     Figure 3's budget $C = 1250$, whereas smaller positive budgets such as $C = 100$ with the same
     $(x_0, \lambda, \Delta t, \sigma) = (2, 1, 1/10, 8)$ satisfy $\Delta\mathrm{AIC}(N) > 0$ for
     all $N > 0$ and have zero positive crossovers).
- **Lean counterexamples**:
  - `Papers.arxiv_2511_14931.erratum_case2_fixedPoint_eq_one` and
    `Papers.arxiv_2511_14931.erratum_section3_case2_counterexample`
    (`Papers/arxiv_2511_14931/DimensionDependence.lean`).
  - `Papers.arxiv_2511_14931.erratum_appendixB_lowN_counterexample`
    (`Papers/arxiv_2511_14931/DimensionDependence.lean`).
  - `Papers.arxiv_2511_14931.erratum_case2_subcritical_no_roots`
    (`Papers/arxiv_2511_14931/DimensionDependence.lean`).
- **Amended Lean statements**:
  - `Papers.arxiv_2511_14931.case2_supercritical_existsUnique`,
    `Papers.arxiv_2511_14931.case2_critical_root_set`,
    `Papers.arxiv_2511_14931.case2_subcritical_pos`, and
    `Papers.arxiv_2511_14931.fig3_case2_supercritical`
    (`Papers/arxiv_2511_14931/DimensionDependence.lean`).
  - `Papers.arxiv_2511_14931.critDimFixedTotalLow`,
    `Papers.arxiv_2511_14931.case2_lowN_asymptotic_eq_zero_iff`, and
    `Papers.arxiv_2511_14931.tendsto_critDimFixedTotalLow_atTop`
    (`Papers/arxiv_2511_14931/DimensionDependence.lean`).

## Source & Attribution

- **Title**: *Information Criteria Fail for Dynamical Systems: Sampling Rate and Dimension Dependence*
- **Author(s)**: Kumar Utkarsh, Daniel M. Abrams
- **Copyright**: Copyright © 2025 Kumar Utkarsh, Daniel M. Abrams (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.14931 (`arXiv:2511.14931`, version `arXiv:2511.14931v1`,
  2025-11-18); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations are organized under `namespace Papers.arxiv_2511_14931` and proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms:

- **Analytical coverage**: Formalizes every analytical model, identity, limit, and crossover formula
  in Sections I--III and Appendices A--B of `Utkarsh.tex` (`arXiv:2511.14931v1`), including Gaussian
  joint log-likelihoods on `ProbabilityTheory.gaussianPDFReal`, maximum-likelihood noise variance
  concentration, stochastic residual expectations under `ProbabilityTheory.gaussianReal`, first-order
  exponential relaxation ($\dot{x} = -\lambda x$), simple harmonic oscillation
  ($\ddot{x} = -\omega^2 x$), the continuum variance function $g(\alpha)$ and its global unimodality,
  discrete geometric and Dirichlet sample moments, sampling-rate crossovers ($f_c^{(1)}$,
  $f_c^{(2)}$, $M_c$, $f_c$, and $(\sigma/A)_c$), and $N$-dimensional equilibration crossovers under
  fixed per-dimension sample count ($M$), fixed total effort ($MN = C$), and combinatorial scaling
  ($M/N = C$).
- **Empirical / external boundaries**: Monte Carlo simulation curves in Figures 1--3 and the
  empirical Lorenz simulation exponent ($\alpha \approx 0.51$ in Section II, explicitly noted as
  empirical in the source) are numerical experiments; for general trajectories with convergent
  discrete sample variance we prove the universal $\sqrt{t_{\max} f}$ critical-noise scaling law
  (`tendsto_ergodic_criticalNoiseStd_div_sqrt`). The external supplement PDF
  `Utkarsh_Abrams_supplement.pdf` referenced via `\includepdf` at the end of `Utkarsh.tex` is absent
  from the staged LaTeX archive.
- **Source statement discrepancies**: Three statement discrepancies in `Utkarsh.tex`
  (`arXiv:2511.14931v1`)—the exponent of $x_0$ in Eqs. (3)--(4), the intermediate-sparse domain
  $\lambda \ll f \ll M\lambda$ for the 0-indexed discrete low-frequency variance approximation, and
  the Case 2 ($MN = C$) implicit/low-$N$ equations and two-root threshold—are documented with
  compiling Lean counterexamples and amended theorems in `## Formalization Notes`.

## Module Overview

| Module | Paper Sections | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2511_14931/GaussianAIC.lean` | Sections I--III, Appendix A.1 | `empiricalVariance`, `gaussianLogLikelihood` bridged to `ProbabilityTheory.gaussianPDFReal`, `gaussianNLL`, `akaikeInfoCriterion`, `gaussianAIC`, MLE scale optimality (`mleNoiseStd`, `gaussianNLL_mleNoiseStd_le`), $\dot{x} = -\lambda x$ uniqueness (`decayTrajectory`, `eq_decayTrajectory_of_hasDerivAt`), `aicDecay`, `aicNoise`, `dimDeltaAIC`, and `ProbabilityTheory.gaussianReal` residual expectation theorems |
| `Papers/arxiv_2511_14931/SignalVariance.lean` | Appendix B, Eq. (B1) | `signalVarianceG`, interval-integral representations, hyperbolic `sinh`/`cosh` factorization and strict positivity, $O(\alpha^2/12)$ short-window and $1/(2\alpha)$ long-window limits, exact-square derivative of $\alpha g(\alpha)$, strict monotonicity of $\alpha^2 \ln(1 + r g(\alpha))$, and unimodality on $(0, \infty)$ (`signalVarianceGPeak`, `signalVarianceGMax`) |
| `Papers/arxiv_2511_14931/DecaySampling.lean` | Section II (equilibration), Appendix A.1 | Closed-form geometric moments and variance of `sampledDecay`, continuum convergence to `signalVarianceG`, intermediate-sparse vs. ultra-sparse low-frequency limits, discrete linear-trend and high-frequency limits, `decayLowerCrossoverFreq`, `decayUpperCrossoverFreq`, `decayCriticalSampleSize`, intermediate selection band, Fig. 1 benchmark, and Eq. (3)/(4) discrepancy witnesses |
| `Papers/arxiv_2511_14931/HarmonicOscillator.lean` | Section II (oscillation & bounded variance), Appendix A.2 | $\ddot{x} = -\omega^2 x$ energy conservation and IVP uniqueness (`shoTrajectory`, `eq_shoTrajectory_of_second_order_ode`), exact Dirichlet sample mean and second moment of `sampledSHO`, quantitative $O(1/M)$ convergence to $A^2/2$ under $\sin\varphi \neq 0$, strobe and Nyquist aliasing counterexamples, fixed-$M$ oversampling collapse, `shoCriticalFreq`, `shoCriticalNoiseRatio`, $\sqrt{f}$ scaling, Fig. 2 benchmarks, and ergodic-variance critical-noise scaling |
| `Papers/arxiv_2511_14931/DimensionDependence.lean` | Section III, Appendix B | Multi-dimensional uniform-IC relaxation (`channelSignalVariance_uniform`), Case 1 `critDimFixedM`, Case 2 `dimDeltaAICFixedTotal` three-regime classification (`case2_supercritical_existsUnique`, `case2_critical_root_set`, `case2_subcritical_pos`, `fig3_case2_supercritical`), `critDimFixedTotalHigh`, `critDimFixedTotalLow`, Case 2 discrepancy witnesses, and Case 3 unconditional unique crossover `critDimCombinatorial` |
| `Papers/arxiv_2511_14931.lean` | Umbrella | Re-exports all modules of the formalization |
