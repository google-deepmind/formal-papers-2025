# The Modified Odd Burr XII-G Family of Distributions: Properties and Applications

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, probability distributions, analytical
properties, series expansions, quantile functionals, regression model, and log-likelihood
identities from:

> Alexsandro A. Ferreira and Gauss M. Cordeiro, *The modified odd Burr XII-G family of
> distributions: Properties and applications*, `arXiv:2510.17567v1` (2025).

## Formalization Notes

The notes below record five mathematical statement discrepancies identified in the compiled LaTeX
source (`artigo_MOBXII-G.tex`) of Alexsandro A. Ferreira and Gauss M. Cordeiro, *The modified odd
Burr XII-G family of distributions: Properties and applications* (`arXiv:2510.17567v1`), together
with the compiling counterexamples on genuine carriers and amended theorems proved in
`Papers/arxiv_2510_17567/Errata.lean`, `SpecialModels.lean`, `Expansions.lean`,
`MixtureUnitCase.lean`, `MixtureConvergence.lean`, `MomentsAndLikelihood.lean`, and
`LikelihoodAndResiduals.lean` under standard Lean axioms.

### 1. Missing Jacobian Scale Factor $\sigma^{-1}$ in the MOBXIIN Density (Section 2.3)

- **Compiled location**: `artigo_MOBXII-G.tex`, lines 158–162 (Section 2.3, unnumbered display for
  the MOBXIIN density).
- **Statement in `arXiv:2510.17567v1`**: Substituting the $N(\mu, \sigma^2)$ baseline ($\mu \in
  \mathbb{R}$, $\sigma > 0$) with $z = (x - \mu)/\sigma$, standard normal density $\phi$, and
  standard normal CDF $\Phi$ into Equation (3), the paper writes
  $$f(x) = \frac{2^\tau \tau \lambda \phi(z) [2 + \Phi(z)^2] \Phi(z)^{\tau - 1}}
  {\{2 - \Phi(z)[1 + \Phi(z)]\}^{\tau + 1}}
  \left\{1 + \left[\frac{2\Phi(z)}{2 - \Phi(z)[1 + \Phi(z)]}\right]^\tau\right\}^{-(\lambda + 1)}.$$
- **Analysis**: Because $G(x) = \Phi((x - \mu)/\sigma)$, the baseline density is
  $g(x) = G'(x) = \sigma^{-1}\phi((x - \mu)/\sigma)$ rather than $\phi((x - \mu)/\sigma)$. Without
  the factor $\sigma^{-1}$, the displayed function equals $\sigma$ times the true derivative of the
  MOBXIIN CDF and integrates to $\sigma$ rather than $1$ whenever $\sigma \neq 1$.
- **Formal counterexample and repair**:
  - `mobxiinPdfPaperUnscaled_ne_mobxiinPdf_at_zero` and
    `not_hasDerivAt_mobxiinCdf_paperUnscaled` (`Errata.lean`): at $(\tau, \lambda, \mu, \sigma) =
    (1, 1, 0, 2)$ and $x = 0$, the unscaled formula `mobxiinPdfPaperUnscaled` does not equal the
    true density `mobxiinPdf` and is not the derivative of `mobxiinCdf`.
  - `mobxiiPdf_gaussian_eq` and `hasDerivAt_mobxiinCdf` (`SpecialModels.lean`): including the
    factor $\sigma^{-1}$ matches `ProbabilityTheory.gaussianPDFReal μ (Real.toNNReal (σ ^ 2))` and
    gives the exact derivative of `mobxiinCdf` for all $\sigma > 0$ and $x \in \mathbb{R}$.

### 2. Divergence of the Series $b_m(\tau)$ for Non-Integer $\tau > 0$ (Section 3.1, Equation 9)

- **Compiled location**: `artigo_MOBXII-G.tex`, lines 200–207 (Equation 9).
- **Statement in `arXiv:2510.17567v1`**: Expanding $G(x)^\tau = \{1 - [1 - G(x)]\}^\tau$ by the
  binomial theorem and then expanding $(1 - G(x))^\ell$ and exchanging the order of summation, the
  paper writes $G(x)^\tau = \sum_{m=0}^\infty b_m(\tau) G(x)^m$ with
  $$b_m(\tau) = \sum_{\ell = m}^\infty (-1)^{\ell + m} \binom{\tau}{\ell} \binom{\ell}{m}.$$
- **Analysis**: Using $\binom{\tau}{\ell}\binom{\ell}{m} = \binom{\tau}{m}\binom{\tau - m}{\ell - m}$,
  the inner sum is $\binom{\tau}{m}\sum_{k=0}^\infty (-1)^{k + 2m}\binom{\tau - m}{k}$, which is
  the binomial series $(1 - 1)^{\tau - m}$ evaluated at the boundary point $1$ of its disk of
  convergence. When $\tau \notin \mathbb{N}$, $\binom{\tau}{m} \neq 0$ for all $m \in \mathbb{N}$,
  and once $m > \tau$ (so $\tau - m < 0$), the general term $(-1)^k \binom{\tau - m}{k} =
  \binom{m - \tau + k - 1}{k}$ has constant sign and magnitude $\Theta(k^{m - \tau - 1})$ (in
  particular $\ge 1$ whenever $m \ge \tau + 1$), so the series defining $b_m(\tau)$ diverges in
  $\mathbb{R}$. When $\tau = n \in \mathbb{N}$, the inner sum is finite and collapses to the
  Kronecker delta $\delta_{m, n}$.
- **Formal counterexample and repair**:
  - `abs_mobxiiBCoeffTerm_half_two_ge` and `not_summable_mobxiiBCoeffTerm_half_two`
    (`Errata.lean`): at $\tau = 1/2 > 0$ and $m = 2$, every summand ($k \in \mathbb{N}$) has
    absolute value at least $1/8$, so `mobxiiBCoeffTerm (1 / 2) 2` is not summable in $\mathbb{R}$.
  - `mobxiiBCoeff_natCast`, `hasSum_mobxiiBCoeff_natCast_mul_pow`, and
    `tsum_mobxiiBCoeff_natCast_mul_pow` (`Expansions.lean`): for all natural shape parameters
    $\tau = n \in \mathbb{N}$, $b_m(n) = \delta_{m, n}$ and $\sum_{m=0}^\infty b_m(n) u^m = u^n$
    converges for every $u \in \mathbb{R}$.

### 3. Divergence of the Exponentiated-G Mixture Series on $(0, 1)$ at $\tau = 2$ (Section 3.1, Equations 10–12)

- **Compiled location**: `artigo_MOBXII-G.tex`, lines 213–236 (Equations 10–12).
- **Statement in `arXiv:2510.17567v1`**: Equations (10)–(12) express the MOBXII-G CDF and PDF for
  arbitrary $\tau > 0, \lambda > 0$, and $x$ with $0 < G(x) < 1$ as infinite linear combinations
  of exponentiated-$G$ CDFs $H_{m+1}(x) = G(x)^{m+1}$ and densities $h_{m+1}(x) = (m+1) g(x)
  G(x)^m$ with coefficients $\omega_m$ and $\vartheta_m$ derived from the formal power series
  quotient $(1 + W(u)^\tau)^{-1} = \sum_{m=0}^\infty \omega_m u^m$.
- **Analysis**: Even when $\tau = n \in \mathbb{N}$ (so $b_m(n) = \delta_{m, n}$ is well defined),
  the denominator polynomial $D_n(z) = \sum_{m=0}^{2n} d_m(n) z^m = [1 - z(1+z)/2]^n + z^n$ can have
  complex roots inside the open unit disk $\mathbb{D}$. Specifically, at $\tau = 2$, $D_2(z) =
  [1 - z(1+z)/2]^2 + z^2$ factors into two quadratics whose roots in the upper half-plane satisfy
  $z_0^2 + (1 - 2i)z_0 - 2 = 0$, giving $|z_0| \approx 0.9051 < 19/20 < 1$. Hence the power series
  $\sum_{m=0}^\infty \omega_m(2) u^m$ has radius of convergence $|z_0| < 1$ and diverges for
  $u \in (|z_0|, 1)$. By contrast, at $\tau = 1$ the denominator $D_1(u) = 1 + u/2 - u^2/2 =
  (1 + u)(2 - u)/2$ has roots $u = -1$ and $u = 2$, so the radius of convergence at $\tau = 1$ is
  $1$ and Equations (10)–(12) converge on all of $(0, 1)$. For
  general integers $n \ge 1$ and $\lambda \in \mathbb{R}$, geometric coefficient bounds yield a
  positive radius $r_0 > 0$ on which Equations (10)–(12) converge uniformly.
- **Formal counterexample and repair**:
  - `not_summable_mobxiiFamilyOmegaCoeff_two_at_nineteen_twentieths` (`Errata.lean`): proves via the
    Intermediate Value Theorem that $D_2(z_0) = 0$ for a root $z_0 \in \mathbb{C}$ with
    $\|z_0\| < 19/20$, and deduces that $m \mapsto \omega_m(2) (19/20)^m$ is not summable in
    $\mathbb{R}$.
  - `mobxiiCdf_one_eq_one_sub_tsum_rpow`, `mobxiiCdf_one_one_eq_one_sub_tsum`, and
    `mobxiiPdf_one_one_eq_tsum_expG` (`MixtureUnitCase.lean`): proves convergence of Equations
    (10)–(12) for all $G(x) \in (0, 1)$ when $\tau = 1$.
  - `exists_pos_radius_mobxiiNatCast_expansions` (`MixtureConvergence.lean`): proves geometric
    bounds on $|\omega_m(n)|$ and $|\vartheta_m(n, \lambda)|$ and uniform convergence of Equations
    (10)–(12) on $\{x \mid 0 < G(x) < r_0\}$ for all integers $n \ge 1$ and $\lambda \in \mathbb{R}$.

### 4. Divergence of the Full Moment Series $\mu_r'$ (Section 3.3, line 275)

- **Compiled location**: `artigo_MOBXII-G.tex`, lines 274–277 (Section 3.3, unnumbered display for
  the $r$th ordinary moment $\mu_r'$).
- **Statement in `arXiv:2510.17567v1`**: Substituting the formal mixture density (Equation 12)
  into $\mu_r' = \int_{-\infty}^\infty x^r f(x)\,dx$ and exchanging summation and integration
  term-by-term over $(0, 1)$, the paper writes
  $$\mu_r' = \sum_{m=0}^\infty \vartheta_m (m + 1) \int_0^1 Q_G(u)^r u^m\,du.$$
- **Analysis**: Because the mixture weights $\vartheta_m$ come from expanding rational functions
  whose poles lie at $|u| = 1$ (for $\tau = 1$, at $u = -1$) or strictly inside $(0, 1)$ (for
  $\tau = 2$), integrating term-by-term up to the upper endpoint $u = 1$ fails to converge even in
  the simplest unit-parameter case $\tau = 1, \lambda = 1, r = 1$ with standard uniform baseline
  $G(u) = u$. There $\vartheta_m(1, 1) = \omega_m(1) = +\frac{2}{3}[(-1)^m - 2^{-m}]$ for $m \ge 1$
  and $\int_0^1 u \cdot u^m\,du = \frac{1}{m + 2}$, so the $m$th term has magnitude
  $\frac{2}{3}\frac{m + 1}{m + 2}|(-1)^{m+1} - 2^{-(m+1)}| \ge \frac{1}{6}$ and does not tend to
  $0$. By contrast, the quantile integral $\mu_r' = \int_0^1 Q_{\mathrm{MOBXII}}(u)^r\,du$
  converges unconditionally whenever $x \mapsto x^r$ is integrable under `mobxiiMeasure`, and for
  upper limits $z$ with $G(z) < r_0$ (in particular for all $G(z) \in (0, 1)$ when $\tau = 1$)
  the incomplete-moment series $m_r(z)$ converges absolutely.
- **Formal counterexample and repair**:
  - `abs_mobxiiMomentTerm_one_one_uniform_ge`, `not_summable_mobxiiMomentTerm_one_one_uniform`,
    and `mobxiiMomentSeries_one_one_uniform_ne_integral` (`Errata.lean`): proves on the canonical
    uniform baseline `kumaraswamyMeasure 1 1` at $\tau = 1, \lambda = 1, r = 1$ that the moment
    series diverges while the true integral first moment is strictly positive.
  - `integral_pow_mobxiiMeasure_eq_setIntegral_mobxiiQuantile`,
    `mobxiiIncompleteMomentSeries_one_one_eq_integral`, and
    `exists_pos_radius_hasSum_mobxiiIncompleteMomentTerm` (`MomentsAndLikelihood.lean`): proves
    the unconditional quantile-integral representation for `mobxiiMeasure` and convergence of the
    incomplete-moment series to $\int_{(-\infty, z]} x^r f(x)\,dx$ on $0 \le G(z) < 1$ for
    $\tau = 1, \lambda = 1$ and locally on $0 \le G(z) < r_{n, \lambda}$ for all integers
    $n \ge 1$ (without requiring $G(0) = 0$ or endpoint derivatives).

### 5. Omitted Terms in the Sample Log-Likelihood Display (Section 3.4, Equation 14)

- **Compiled location**: `artigo_MOBXII-G.tex`, lines 305–309 (Equation 14).
- **Statement in `arXiv:2510.17567v1`**: For an i.i.d. sample $x_1, \ldots, x_n$ from Equation (3),
  Equation (14) prints
  $$\ell(\bm{\theta}) = n[\tau\log(2) + \log(\tau) + \log(\lambda)] + \sum_{i=1}^n \log[2 + G(x_i)^2]
  + (\tau - 1)\sum_{i=1}^n \log G(x_i)$$
  $$- (\tau + 1)\sum_{i=1}^n \log\{2 - G(x_i)[1 + G(x_i)]\}
  - \sum_{i=1}^n \log\left\{1 + \left[\frac{2 G(x_i)}{2 - G(x_i)[1 + G(x_i)]}\right]^\tau\right\}.$$
- **Analysis**: Taking $\sum_{i=1}^n \log f(x_i)$ directly from Equation (3), the factor $g(x_i)$
  contributes $+\sum_{i=1}^n \log g(x_i)$ (which depends on the baseline parameter vector
  $\bm{\xi}$ inside $\bm{\theta} = (\tau, \lambda, \bm{\xi})^\top$), and the exponent
  $-(\lambda + 1)$ contributes the multiplier $-(\lambda + 1)$ rather than $-1$ on the final sum
  (matching the analogous censored log-likelihood display in Equation 17, line 336). Note also a
  minor subscript typo in Equation (17) (line 336), where the last `z` inside
  the sum over $i \in F$ omits the subscript $i$.
- **Formal counterexample and repair**:
  - `mobxiiSampleLogLik_ne_paperPrinted_kumaraswamy` (`Errata.lean`): at $n = 1$, canonical uniform
    baseline `kumaraswamyMeasure 1 1`, observation $x_0 = 1/2$, and $(\tau, \lambda) = (1, 1)$, the
    true sample log-likelihood `mobxiiSampleLogLik` differs from `mobxiiSampleLogLikPaperPrinted`
    by $-\log(9/5) \neq 0$.
  - `mobxiiSampleLogLik_eq_expanded` and `mobxiiSampleLogLikExpanded_sub_paperPrinted`
    (`LikelihoodAndResiduals.lean`): proves the exact expanded sample log-likelihood identity
    including $+\sum_{i=1}^n \log g(x_i)$ and $-(\lambda + 1)$ on the final sum, and records the
    exact algebraic difference from the printed display.

## Source & Attribution

- **Title**: *The modified odd Burr XII-G family of distributions: Properties and applications*
- **Author(s)**: Alexsandro A. Ferreira, Gauss M. Cordeiro
- **Copyright**: Copyright © 2025 Alexsandro A. Ferreira, Gauss M. Cordeiro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.17567 (`arXiv:2510.17567v1`); arXiv stat.ME (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, lemmas, and theorems live inside `namespace Papers.arxiv_2510_17567`
and depend only on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with
zero custom axioms, megatheorems, or open conjecture hypotheses.

Every analytical and distributional claim across Sections 1–4 and Section 6.3 of
`arXiv:2510.17567v1` is formalized on canonical probability, calculus, and measure-theory carriers
from Mathlib, TauCeti, and PaperLib. Monte Carlo numerical simulation tables (Section 5,
Tables 1–2), empirical dataset fits on dengue, immigrant length-of-stay, and COVID-19 datasets
(Section 6, Tables 3–8), and R-generated density/hazard/residual plots (Figures 1–9) are empirical
and numerical illustrations rather than mathematical theorems; the analytical quantile-residual
definition and probability-integral-transform identity used in Section 6.3
($qr_i = \Phi^{-1}(F_Z(\hat{z}_i))$) are formalized in `LikelihoodAndResiduals.lean`. Five
statement discrepancies in the compiled preprint (`arXiv:2510.17567v1`)—including exact radii of
convergence and boundary/pole obstructions for the Section 3.1 exponentiated-G mixtures and
Section 3.3 full moment series—are documented in `## Formalization Notes` together with formal counterexamples
on genuine carriers and amended theorems in `Errata.lean`, `MixtureUnitCase.lean`,
`MixtureConvergence.lean`, and `MomentsAndLikelihood.lean`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2510_17567/Defs.lean` | Modified odd generator link $W(u) = \frac{2u}{2 - u(1 + u)}$, Burr XII generator PDF $r(v; \tau, \lambda)$, T-X generator integral evaluation (Eq. 1), MOBXII-G CDF, PDF, survival function, and hazard rate function (Eqs. 2–4), and MOLL-G special case ($\lambda = 1$). |
| `Papers/arxiv_2510_17567/Family.lean` | `ProbabilityTheory.IsCdf` validity of `mobxiiCdf`, induced Lebesgue–Stieltjes Borel probability measure `mobxiiMeasure`, exact differentiation `hasDerivAt_mobxiiCdf` yielding Eq. 3, hazard rate ratio identity (Eq. 4), and $\lambda = 1$ reduction to MOLL-G. |
| `Papers/arxiv_2510_17567/SpecialModels.lean` | Section 2 special models: MOBXIIW (Weibull, Eq. 5), MOBXIIK (Kumaraswamy, Eq. 6), and MOBXIIN (Normal), bridged to `TauCeti.Probability.weibullMeasure`, `TauCeti.Probability.kumaraswamyMeasure`, and `ProbabilityTheory.gaussianReal`, with `IsCdf` and `HasDerivAt` proofs. |
| `Papers/arxiv_2510_17567/Expansions.lean` | Section 3.1 coefficient definitions and algebraic recurrences: symmetric ratio CDF representation (Eq. 7), convergent double-binomial expansion $\{1 - u(1+u)/2\}^\tau = \sum_{m=0}^\infty a_m(\tau) u^m$ (Eq. 8), natural-exponent binomial identity for $b_m(n)$ (Eq. 9), Cauchy quotient recurrence $\omega_m$, Miller–Munir power-series recurrence $\vartheta_m$ and $\lambda = 1$ reduction, and finite-sum exponentiated-G ($\text{exp-G}$) algebra. |
| `Papers/arxiv_2510_17567/MixtureUnitCase.lean` | Closed-form $\tau = 1$ mixture coefficients $\omega_m(1) = +\frac{2}{3}[(-1)^m - 2^{-m}]$ ($m \ge 1$) and unconditional `HasSum` / `tsum` / termwise derivative proofs of the $\text{exp-G}$ expansions (Eqs. 10–12) for all $G(x) \in (0, 1)$. |
| `Papers/arxiv_2510_17567/MixtureConvergence.lean` | Geometric upper bounds on $|\omega_m(n)|$ and $|\vartheta_m(n, \lambda)|$ via majorizing power series and uniform local analytic convergence of Eqs. 10–12 on $\{x \mid 0 < G(x) < r_0\}$ for all integer shape parameters $\tau = n \ge 1$ and $\lambda \in \mathbb{R}$. |
| `Papers/arxiv_2510_17567/Quantile.lean` | Section 3.2 quantile analysis: closed-form link inverse `mobxiiLinkQuantile` and family quantile `mobxiiQuantile` (Eq. 13), two-sided inverse identities, exact `ProbabilityTheory.genInvCdf` composition theorem, Bowley skewness $\mathcal{B}$, and Moors kurtosis $\mathcal{M}$ (boundedness, nonnegativity, and positive-affine invariance). |
| `Papers/arxiv_2510_17567/MomentsAndLikelihood.lean` | Section 3.3 moments, incomplete moments, unconditional `mobxiiMeasure` quantile-integral representations, convergent incomplete-moment series to $\int_{(-\infty, z]} x^r f(x)\,dx$ for $\tau = 1, \lambda = 1$ on $0 \le G(z) < 1$ and locally on $0 \le G(z) < r_{n,\lambda}$ for integer $\tau = n \ge 1$, and Bonferroni and Lorenz curves. |
| `Papers/arxiv_2510_17567/LikelihoodAndResiduals.lean` | Section 3.4 expanded i.i.d. sample log-likelihood (Eq. 14) and Section 6.3 LMOBXIIW quantile residuals and normal-CDF inversion identity. |
| `Papers/arxiv_2510_17567/Regression.lean` | Section 4 log-MOBXIIW (`LMOBXIIW`) location-scale and standard distributions (Eq. 15), Jacobian transformation from `mobxiiwPdf`, linear location-scale regression model (Eq. 16), and right-censored log-likelihood identity (Eq. 17). |
| `Papers/arxiv_2510_17567/Errata.lean` | Formal counterexamples on genuine carriers and adjusted formulations for the five statement discrepancies in `arXiv:2510.17567v1` (see `## Formalization Notes`). |
