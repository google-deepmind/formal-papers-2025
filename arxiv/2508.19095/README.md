# Approximating Functions on $\mathbb{R}^+$ by Exponential Sums (`arXiv:2508.19095v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical foundations, uniqueness and reality theory, recursive
Thiele–Stieltjes continued-fraction algorithm, and analytical benchmark models from Alexey
Kuznetsov and Armin Mohammadioroojeh, *Approximating functions on $\mathbb{R}^+$ by exponential
sums*, `arXiv:2508.19095v2` (`revised_version.tex`).

## Formalization Notes

Source: Alexey Kuznetsov and Armin Mohammadioroojeh, *Approximating functions on $\mathbb{R}^+$ by exponential sums*, `arXiv:2508.19095v2` (`revised_version.tex`, DOI: `10.1016/j.cam.2026.117756`).

### Section 3.2, line 587 — Analyticity disk radius for the Binet remainder kernel $f(x)$

In `revised_version.tex` (Section 3.2, line 587, `arXiv:2508.19095v2`), immediately after defining
\[
f(x):= \frac{\mathrm{e}^{-x}}{x^3}\left[\frac{1}{2}\coth\left(\frac{x}{2}\right) - \frac{1}{x} - \frac{x}{12}\right], \quad x > 0,
\]
a parenthetical remark notes that $f$ is analytic in the disk $|x| < 4\pi$. Because $\sinh(z / 2)$ vanishes at $z = \pm 2\pi\mathrm{i}$ ($|\pm 2\pi\mathrm{i}| = 2\pi < 4\pi$) with nonzero residue there, this parenthetical remark has a factor-of-$2$ radius slip:

- **Sharp radius ($|z| < 2\pi$)**: The canonical holomorphic partial-fraction extension `Papers.arxiv_2508_19095.LaplaceTransform.complexGammaBarnesKernel` agrees with $f$ on $\mathbb{R}$ (`Papers.arxiv_2508_19095.LaplaceTransform.complexGammaBarnesKernel_ofReal`) and with the closed-form $\coth$ formula on $\{z \in \mathbb{C} : |z| < 2\pi,\, z \ne 0\}$ (`Papers.arxiv_2508_19095.LaplaceTransform.complexGammaBarnesKernel_eq_coth_of_mem_ball`), and is complex analytic on the maximal open disk $|z| < 2\pi$ (`Papers.arxiv_2508_19095.LaplaceTransform.analyticOnNhd_complexGammaBarnesKernel_ball_two_pi` in `Papers/arxiv-2508.19095/BarnesLogarithm.lean`).
- **Non-extension to $|z| < 4\pi$**: `Papers.arxiv_2508_19095.LaplaceTransform.not_exists_analyticOnNhd_ball_four_pi_extending_gammaBarnesKernel` (and its local refinement `Papers.arxiv_2508_19095.LaplaceTransform.not_exists_analyticOnNhd_ball_four_pi_extending_gammaBarnesKernel_Ioo` on $(0, 2\pi)$) proves that no complex-analytic function on $|z| < 4\pi$ agrees with $f$ on $(0, \infty)$, due to the simple pole at $z = 2\pi\mathrm{i} \in \{z \in \mathbb{C} : |z| < 4\pi\}$.

This parenthetical radius remark is purely illustrative and does not affect any subsequent identity, bound, or theorem in the paper.

## Source & Attribution

- **Title**: *Approximating functions on ${\mathbb R}^+$ by exponential sums*
- **Author(s)**: Alexey Kuznetsov, Armin Mohammadioroojeh
- **Copyright**: Copyright © 2026 Alexey Kuznetsov, Armin Mohammadioroojeh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.19095 (`arXiv:2508.19095v2`, `revised_version.tex`); DOI: https://doi.org/10.1016/j.cam.2026.117756; Elsevier Mathematics Journals
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

All formalized definitions, identities, lemmas, propositions, and theorems in
`namespace Papers.arxiv_2508_19095` are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), without custom axioms or `sorry`. Empirical
floating-point timings, 100-digit numerical optimization runs, and graphical plots in Section 3 are
computational experiments rather than mathematical theorems and are not formalized.

As documented in `## Formalization Notes`, a parenthetical remark in Section 3.2
(`revised_version.tex`, line 587) notes that the Binet remainder kernel $f(x)$ is analytic in
$|x| < 4\pi$; because $\sinh(z / 2)$ vanishes at $z = \pm 2\pi\mathrm{i}$ with nonzero residue,
`Papers.arxiv_2508_19095.BarnesLogarithm` proves both analyticity on the sharp maximal disk
$|z| < 2\pi$ and non-extension to $|z| < 4\pi$. This illustrative parenthetical remark does not
affect any subsequent identity, bound, or theorem in the paper.

## Module Map

- **`Papers.arxiv_2508_19095.ExponentialSumLaplace`** (`Papers/arxiv-2508.19095/ExponentialSumLaplace.lean`):
  Complex exponential sums $\phi(x) = \sum_{j=1}^M c_j \mathrm{e}^{-\lambda_j x}$, derivatives,
  $L^1$/$L^p$ integrability on $(0, \infty)$, unilateral complex and real Laplace transforms,
  partial-fraction Laplace identity $R(z) = \sum_{j=1}^M c_j / (z + \lambda_j)$, forward $L^1$ and
  Hölder $L^p$ Laplace error bounds, converse Bromwich vertical-line $L^1$ inversion bound, the
  piecewise-linear sector-boundary curve $\gamma_{A,B}$ and equidistant conjugate-symmetric nodes
  $z_1, \dots, z_p$, and Section 4 exponentially shifted Laplace transforms and complete
  monotonicity of $(1 + x)^{-1}$.
- **`Papers.arxiv_2508_19095.MultipointPadeProblem`** (`Papers/arxiv-2508.19095/MultipointPadeProblem.lean`):
  Specialization of Watson's lemma on canonical closed right-half-plane sectors
  `Complex.closedSector θ` to real Laplace transforms, three-way equivalence between rational
  matching at $\infty$, derivative matching at $0$, and $f(x) - \phi(x) = O(x^{n_\infty})$ as
  $x \to 0^+$, Proposition 1 (`LaplaceTransform.prop_unique_and_real_laplaceMultipointPade`:
  uniqueness at $p + n_\infty = 2 M$, conjugation invariance, real polynomial coefficients, real
  values on $\mathbb{R}$, and descent to `RatFunc ℝ`), the worked degree-$[1/2]$ rational form
  $R(z) = (z + 1) / (z^2 - z + 1)$, and a concrete non-degenerate $L^1(0, \infty)$ witness.
- **`Papers.arxiv_2508_19095.ContinuedFractionAlgorithm`** (`Papers/arxiv-2508.19095/ContinuedFractionAlgorithm.lean`):
  Section 2 recursive Thiele–Stieltjes continued-fraction algorithm and Algorithm Steps (i)–(v) for
  solving the multi-point Padé Laplace problem: finite-point linear fractional reduction
  $R(z) = a_1 / (1 + (z - z_1) R_1(z))$, explicit series coefficient equations and Case 1
  ($b_0 = 0, b_1 \neq 0$) / Case 2 ($b_0 \neq 0$) recurrences at $\infty$, terminal order
  $K \in \{n_\infty, n_\infty - 1\}$ and alternating $\gamma_0^{(s)}$ parity, pole-avoidance
  equivalence, Stieltjes C-fraction expansion at $\infty$, exact degree $[M - 1 / M]$, uniqueness
  and reality via Proposition 1, simple-pole residue recovery of $\phi(x)$, Remark 1 $[L / L]$
  Baker Padé identification for $R_p^*(w) = R_p(1 / w)$, and algorithmic verification on the
  worked degree-$[1/2]$ example and damped trigonometric witness.
- **`Papers.arxiv_2508_19095.TakahasiMoriQuadrature`** (`Papers/arxiv-2508.19095/TakahasiMoriQuadrature.lean`):
  Section 3 Takahasi–Mori double-exponential transformation $x = \exp(u - \mathrm{e}^{-u})$ and
  rapid Laplace quadrature summability, Section 3.1 Gaussian profile $\mathrm{e}^{-x^2}$, and
  Section 3.3 Gompertz–Makeham mortality density and survival function bridged for general
  $a \ge 0$ to `ProbabilityTheory.gompertzMakehamPDFReal` and
  `ProbabilityTheory.gompertzMakehamMeasure` (and at $a = 0$ to
  `TauCeti.Probability.gompertzPDFReal`).
- **`Papers.arxiv_2508_19095.LognormalPiecewiseModels`** (`Papers/arxiv-2508.19095/LognormalPiecewiseModels.lean`):
  Section 3.4 lognormal density $g_\sigma(x)$ bridged to `TauCeti.Probability.logNormalPDFReal`,
  vanishing right-hand derivatives at $0^+$, complementary survival function
  $f(x) = \int_x^\infty g_\sigma(y)\,\mathrm{d}y$ identified with $1 - \mathrm{cdf}$ of
  `TauCeti.Probability.logNormalMeasure`, differentiated exponential sum
  $\widetilde{\phi}(x) = -\phi'(x)$, integration-by-parts identity $F(z) = (1 - G(z)) / z$, and
  Section 3.5 hockey stick function $h(x) = \max(1 - x, 0)$, unit step function
  $H(x) = \mathbf{1}_{\{x \le 1\}}$, closed-form Laplace transforms, and random-variable CDF
  approximation via Laplace transforms.
- **`Papers.arxiv_2508_19095.BarnesLogarithm`** (`Papers/arxiv-2508.19095/BarnesLogarithm.lean`):
  Section 3.2 complex Barnes $G$-function recurrence $G(z + 1) = \Gamma(z) G(z)$ complementing the
  canonical holomorphic logarithm `Complex.logBarnesG` on $\mathbb{C} \setminus (-\infty, 0]$,
  smooth Binet remainder kernel $f(x) = \frac{\mathrm{e}^{-x}}{x^3}\bigl[\frac{1}{2}\coth(\frac{x}{2}) - \frac{1}{x} -
  \frac{x}{12}\bigr]$ with sharp $|z| < 2\pi$ analyticity and $|z| < 4\pi$ non-extension, and
  complex Binet-type integral representations for $\log \Gamma(z)$ and $\log G(z)$ on
  $\mathrm{Re}(z) > 0$.
- **`Papers.arxiv_2508_19095.GammaBarnesApproximation`** (`Papers/arxiv-2508.19095/GammaBarnesApproximation.lean`):
  Section 3.2 weighted Laplace transform $\Phi(z) = \int_0^\infty \mathrm{e}^{-z x} x \phi(x)\,\mathrm{d}x
  = \sum_{j=1}^M c_j / (z + \lambda_j)^2$, logarithmic approximations $\log \widehat{\Gamma}(z)$
  and $\log \widehat{G}(z)$, error profiles $\eta_1$ and $\eta_2$, and uniform half-plane error
  bounds $|\log \Gamma(z) - \log \widehat{\Gamma}(z)| \le \epsilon_1$ and
  $|\log G(z) - \log \widehat{G}(z)| \le \epsilon_2$ for $\mathrm{Re}(z) \ge 3 / 2$.

## Building

```bash
lake build
```
