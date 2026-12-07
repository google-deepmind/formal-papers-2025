# Quadrature formulas from rational approximations (`arXiv:2507.14971v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework, quadrature error bounds, application analyses, and statement discrepancy repairs for Andrew Horning and Lloyd N. Trefethen, *Quadrature formulas from rational approximations* (`arXiv:2507.14971v1`).

## Formalization Notes

All items below refer to the compiled source `p.tex` (`arXiv:2507.14971v1`, Andrew Horning and Lloyd N. Trefethen, *Quadrature formulas from rational approximations*). Compiling Lean counterexamples and amended statements are provided in [`Errata.lean`](Papers/arxiv_2507_14971/Errata.lean) inside `namespace Papers.arxiv_2507_14971`.

### 1. Sign of the Cauchy Transform in Eq. (17) (Section 9, lines 938–944)

- **Source statement**: For the unit circle $\gamma = S = \{z \in \mathbb{C} : \lvert z\rvert = 1\}$ (oriented positively, as in eq. (16) on line 927) and weight function $w(z) = 1/(2\pi i)$, eq. (17) displays
  $$\mathcal{C}(s) = \begin{cases} 1 & s \text{ interior to } \gamma, \\ 0 & s \text{ exterior to } \gamma. \end{cases}$$
- **Note**: Substituting $w(z) = 1/(2\pi i)$ into the Cauchy transform definition (4) (line 171), $\mathcal{C}(s) = \int_\gamma \frac{w(z)\,dz}{s - z}$, yields
  $$\mathcal{C}(s) = \frac{1}{2\pi i} \oint_{\lvert z\rvert = 1} \frac{dz}{s - z} = -\frac{1}{2\pi i} \oint_{\lvert z\rvert = 1} \frac{dz}{z - s} = \begin{cases} -1 & \lvert s\rvert < 1, \\ 0 & \lvert s\rvert > 1, \end{cases}$$
  because the kernel $(s - z)^{-1} = -(z - s)^{-1}$ carries a minus sign relative to Cauchy's integral formula. Notably, line 964 of the preprint's own MATLAB snippet (`F = [zeros(size(S)); -ones(size(S))];`) uses the correct value `-1` on the interior circle `0.5*S`.
- **Lean verification**:
  - Counterexample: `cauchyTransform_unitCircle_eq_neg_indicator`, `cauchyTransform_unitCircle_zero_eq_neg_one`, `cauchyTransform_unitCircle_zero_ne_one`, and `twoCircle_cauchyJump_posSign_inv_eq_neg_one` (showing that using `+1` inside $S$ gives $-1$ rather than $+1$ for $f(z) = z^{-1}$).
  - Amended statement: `twoCircle_cauchyJump_repaired` proves that integrating $f(s)$ against $-1_{\{\lvert s\rvert < 1\}}$ over $rS - r^{-1}S$ recovers $(2\pi i)^{-1} \oint_{\lvert z\rvert = 1} f(z)\,dz$.

### 2. Normalization and Orientation Sign in Eq. (14) and Test Integral (Section 7, lines 694–701, 740–755)

- **Source statement**: Eq. (14) writes
  $$I = \int_\gamma e^z f(z)\,dz \approx \sum_{k=1}^n c_k f(z_k)$$
  without a $(2\pi i)^{-1}$ prefactor, and lines 740–755 state that the test integrand $f(z) = -e^1 / (1 + z)$ has integral $1$, matching the quadrature sum $\sum_{k=1}^n c_k f(z_k) \approx 0.99999999999937$.
- **Note**: In the paper's general framework (eqs. (5) and (8), lines 180 and 203), a rational approximant $r_n(s) = \sum_{k=1}^n c_k / (s - z_k)$ with residues $c_k$ produces the quadrature sum $\sum_{k=1}^n c_k f(z_k) = \frac{1}{2\pi i} \int_\Gamma f(s) r_n(s)\,ds$, which requires the $(2\pi i)^{-1}$ normalization factor. Furthermore, for $f(z) = -e^1 / (1 + z)$ and $r_n(s) \approx e^s$, the quadrature sum evaluates to $\sum_{k=1}^n c_k (-e^1/(1 + z_k)) = e^1 r_n(-1) \approx e^1 e^{-1} = +1$. On a positively oriented (counterclockwise) contour $\Gamma$ wrapping around $(-\infty, 0]$ from $-\infty - 0i$ around $0$ to $-\infty + 0i$ (as in lines 699–701 and 718–719) and enclosing the pole $z = -1$ with winding number $+1$, Cauchy's integral formula gives
  $$\frac{1}{2\pi i} \oint_\Gamma e^z \frac{-e^1}{1 + z}\,dz = -1,$$
  whereas $+1$ corresponds to the clockwise (negatively oriented) contour $-\Gamma$ wrapping around $(-\infty, 0]$ from $-\infty + 0i$ around $0$ to $-\infty - 0i$.
- **Lean verification**:
  - Counterexample: `hankelBox_test_integrand_eq_neg_two_pi_I` ($-2\pi i \ne 1$ without $(2\pi i)^{-1}$) and `hankelBox_test_integrand_normalized_eq_neg_one` ($-1 \ne 1$ under counterclockwise orientation), together with `rational_quadrature_hankel_test_identity` ($\sum_k c_k f(z_k) = e^1 r(-1)$).
  - Amended statement: `hankelBox_repaired_clockwise_eq_one` proves $(2\pi i)^{-1} \int_{-\Gamma} e^z (-e^1/(1+z))\,dz = 1$.

### 3. Unit-Circle Integral of $f(z) = -2\sqrt{z^2 - 1/4}$ (Section 9, lines 976–983)

- **Source statement**: Lines 976–983 test the unit-circle quadrature approximation (16), $(2\pi i)^{-1} \oint_S f(z)\,dz$, on $f(z) = -2\sqrt{z^2 - 1/4}$ and state that the exact value of the normalized integral is $1$.
- **Note**: For the continuous branch of $f(z) = -2\sqrt{z^2 - 1/4}$ analytic on $\{z \in \mathbb{C} : \lvert z\rvert > 1/2\}$ and asymptotic to $-2z$ as $z \to +\infty$, expanding $f(z) = -2z(1 - (4z^2)^{-1})^{1/2}$ at $\infty$ gives the Laurent series
  $$f(z) = -2z + \frac{1}{4z} + O(z^{-3}),$$
  so the $z^{-1}$ Laurent coefficient is $1/4$ (equivalently, $\operatorname{Res}(f, \infty) = -1/4$):
  $$\frac{1}{2\pi i} \oint_{\lvert z\rvert = 1} f(z)\,dz = \frac{1}{4} \ne 1.$$
  (The opposite exterior branch $+2z\sqrt{1 - (4z^2)^{-1}}$ has normalized integral $-1/4$, while the literal principal branch $-2\,\mathrm{Complex.sqrt}(z^2 - 1/4)$ is even and has normalized integral $0$.) Multiplying by $4$ gives $g(z) = -8\sqrt{z^2 - 1/4}$, whose normalized unit-circle integral equals $1$.
- **Lean verification**:
  - Counterexamples: `branchSqrtQuart_unitCircle_integral_eq_quarter` ($1/4 \ne 1$), `branchSqrtQuart_opp_unitCircle_integral_eq_neg_quarter` ($-1/4 \ne 1$), and `principalSqrtQuart_unitCircle_integral_eq_zero` ($0 \ne 1$).
  - Amended statement: `branchSqrtQuart_scaled_unitCircle_integral_eq_one` proves $(2\pi i)^{-1} \oint_{\lvert z\rvert = 1} (-8z\sqrt{1 - (4z^2)^{-1}})\,dz = 1$.

## Source & Attribution

- **Title**: *Quadrature formulas from rational approximations*
- **Author(s)**: Andrew Horning, Lloyd N. Trefethen
- **Copyright**: Copyright © 2026 Andrew Horning, Lloyd N. Trefethen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.14971 (`arXiv:2507.14971v1`); DOI: https://doi.org/10.1093/imanum/draf138; IMA Journal of Numerical Analysis
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theorems are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

- **Formalized mathematics (Sections 2–10)**: The formalization covers every analytical and algebraic theorem in the preprint: Cauchy transform holomorphicity and decay at infinity, the Fubini–Cauchy dual contour integral identity, residue calculus reduction of simple-pole rational approximants to quadrature rules, uniform and $L^1$ contour error bounds on arcs and closed annular cycles, the explicit logarithmic Cauchy transform and Bernstein ellipse geometry for Gauss–Legendre quadrature, holomorphicity domains for nearby rational/logarithmic singularities, integrability and Cauchy transform analyticity for singular Jacobi and gapped-support weights, oscillatory integral error bounds and stationary-phase derivative orders, Hankel contour Cauchy identities, two-contour and exterior-decay Hankel quadrature bounds, and sectorial decay, Zolotarev sign-to-indicator rescaling, Laurent monomial exactness of the unit-circle trapezoidal rule, genuine annular two-circle error bounds, Dunford resolvent reduction to shifted linear solves, Hermitian spectral-interval $\ell^2$-resolvent bounds, and rectangular spectral enclosures.
- **Empirical MATLAB/AAA experiments**: Floating-point numerical runs produced with Chebfun's `aaa.m` and `quadgk` in Sections 3–10 are computational illustrations in the preprint and are not formalized as theorems.
- **Source statement discrepancies**: Three sign/normalization discrepancies in `arXiv:2507.14971v1` are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2507_14971/Errata.lean).

## Paper Section-to-Module Mapping

| Paper Section (`p.tex`) | Topic | Lean Module(s) |
|:--- |:--- |:--- |
| Section 1 | Introduction and literature overview (expository) | — |
| Section 2 (eqs. `(1)`–`(10)`) | Cauchy transform, dual contour identity, residue quadrature formula, uniform/$L^1$ bounds, closed contours | [`CauchyQuadrature.lean`](Papers/arxiv_2507_14971/CauchyQuadrature.lean) |
| Section 3 (eq. `(11)`) | Gauss–Legendre quadrature, $\mathcal{C}(s) = \log((s+1)/(s-1))$, Bernstein ellipse $\rho = 1/\sqrt{20} + \sqrt{21/20}$, stadium domain | [`IntervalApplications.lean`](Papers/arxiv_2507_14971/IntervalApplications.lean) |
| Section 4 | Nearby rational and logarithmic singularities ($1/(1+100z^2)$ and $\log((z-0.01i)i) + \log((z-(0.5-0.01i))/i)$) | [`IntervalApplications.lean`](Papers/arxiv_2507_14971/IntervalApplications.lean) |
| Section 5 (eq. `(12)`) | Singular asymmetric Jacobi weight $(1+z)^{3/2}(1-z)^{-1/2}$ and disjoint-interval weight $\sqrt{1-z^2}$ on $0.5 \le \lvert z\rvert \le 1$ | [`IntervalApplications.lean`](Papers/arxiv_2507_14971/IntervalApplications.lean) |
| Section 6 (eq. `(13)`) | Oscillatory integrals $\int_{-1}^1 f(z) e^{i\omega g(z)}\,dz$, linear phase ($\omega = 25\pi$), and quartic stationary point of order $3$ | [`IntervalApplications.lean`](Papers/arxiv_2507_14971/IntervalApplications.lean) |
| Section 7 (eq. `(14)`) | Hankel contours for inverse Laplace transforms, entire exponential weight $e^z$, and sectorial decay | [`ContourAndMatrixApplications.lean`](Papers/arxiv_2507_14971/ContourAndMatrixApplications.lean), [`Errata.lean`](Papers/arxiv_2507_14971/Errata.lean) |
| Section 8 | Zolotarev sign rational approximation on disjoint contours and rescaling to indicator approximants | [`ContourAndMatrixApplications.lean`](Papers/arxiv_2507_14971/ContourAndMatrixApplications.lean) |
| Section 9 (eqs. `(15)`–`(18)`) | Periodic trapezoidal rule on the unit circle, Laurent monomial exactness, two-circle error bound, strip integrand $-\sqrt{(z-1)/(z+1)}$ | [`ContourAndMatrixApplications.lean`](Papers/arxiv_2507_14971/ContourAndMatrixApplications.lean), [`Errata.lean`](Papers/arxiv_2507_14971/Errata.lean) |
| Section 10 (eq. `(19)`) | Matrix functions $f(A)$ via Dunford integrals, shifted linear solves, Hermitian spectral-interval $\ell^2$ bounds, rectangular spectral enclosure | [`ContourAndMatrixApplications.lean`](Papers/arxiv_2507_14971/ContourAndMatrixApplications.lean) |
| Section 11 | Discussion and open theoretical questions (expository) | — |

## Shared Mathematical Infrastructure

The general contour-integral and resolvent-quadrature theorems underlying Section 2 and Section 10 are housed in `PaperLib/NumericalAnalysis/Quadrature/`:

- `PaperLib.NumericalAnalysis.Quadrature.Dunford`: simple-pole rational Dunford resolvent quadrature operator, Banach-valued residue identity, two-contour Dunford error bounds, matrix shifted-solve reduction, and Hermitian spectral-interval $\ell^2$-resolvent bounds.
- `PaperLib.NumericalAnalysis.Quadrature.CauchyTransform`: weighted arc/interval Cauchy transforms, holomorphicity off the contour trace, decay at infinity, Fubini–Cauchy dual contour representation, uniform/$L^1$ quadrature bounds, and closed-contour two-cycle jump identities.
