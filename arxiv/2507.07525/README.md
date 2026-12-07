# Asymptotic Equivalence of Planar Markov Random Flight Marginals and the Goldstein–Kac Telegraph Process (`arXiv:2507.07525`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Alexander D. Kolesnik's paper *"Marginals of the planar symmetric Markov random flight on long time intervals behave like the Goldstein-Kac telegraph process"* (`arXiv:2507.07525v1`, source file `Telegraph-Projection2D.tex`).

## Formalization Notes

Source file: `Telegraph-Projection2D.tex` (`arXiv:2507.07525v1`).

### 1. Non-strict vs. strict inequality at $x = 0$ in Eq. (13)

- **Location**: Section 3, proof of Theorem 1, Eq. (13) (lines 317–321 of `Telegraph-Projection2D.tex`).
- **Compiled statement**: For $x \in (-ct, ct)$ and $t > 0$ (with $c > 0, \lambda > 0$), the paper states the uniform strict inequality
  $$\exp\left( -\lambda t + \lambda t \sqrt{1 - \frac{x^2}{c^2 t^2}} \right) < 1.$$
- **Mathematical issue**: At the origin $x = 0 \in (-ct, ct)$, the exponent vanishes:
  $$-\lambda t + \lambda t \sqrt{1 - \frac{0^2}{c^2 t^2}} = -\lambda t + \lambda t = 0,$$
  so the left-hand side equals $\exp(0) = 1$, violating the strict inequality $< 1$.
- **Formalization**:
  - Counterexample at $c = 1, \lambda = 1, t = 1, x = 0$: [`Papers.arxiv_2507_07525.counterexample_unEst_strict_at_zero`](Papers/arxiv_2507_07525/Examples.lean).
  - Sharp uniform bound $\le 1$ on all of $(-ct, ct)$ (which suffices unchanged for the proof of Theorem 1) and strict inequality $< 1$ on $(-ct, ct) \setminus \{0\}$: [`Papers.arxiv_2507_07525.repaired_unEst_le_one`](Papers/arxiv_2507_07525/Examples.lean), [`Papers.arxiv_2507_07525.repaired_unEst_lt_one_of_ne_zero`](Papers/arxiv_2507_07525/Examples.lean), [`Papers.arxiv_2507_07525.exp_neg_add_sqrt_one_sub_le_one`](Papers/arxiv_2507_07525/Asymptotics.lean), and [`Papers.arxiv_2507_07525.exp_neg_add_sqrt_one_sub_lt_one_of_ne_zero`](Papers/arxiv_2507_07525/Asymptotics.lean).

## Source & Attribution

- **Title**: *Marginals of the planar symmetric Markov random flight on long time intervals behave like the Goldstein-Kac telegraph process*
- **Author(s)**: Alexander D. Kolesnik
- **Copyright**: Copyright © 2025 Alexander D. Kolesnik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.07525 (`arXiv:2507.07525v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

Consider a one-dimensional Goldstein–Kac telegraph process $X(t)$ moving with finite speed $c > 0$ and reversing direction at rate $\lambda > 0$ of a homogeneous Poisson process, and an independent planar symmetric Markov random flight $\mathbf{X}(t) = (X_1(t), X_2(t))$ in $\mathbb{R}^2$ moving with speed $c > 0$ and choosing a new uniform direction on the unit circle at rate $\lambda > 0$ of a homogeneous Poisson process.

For any fixed interior point $x \in (-ct, ct)$ and $t > 0$, the absolutely continuous transition density $f_{\mathrm{ac}}(x, t)$ of $X(t)$ and the coordinate marginal density $g(x, t)$ of $X_1(t)$ (equivalently $X_2(t)$) share the same leading $I_0$ term. Subtracting it reduces $f_{\mathrm{ac}}(x, t) - g(x, t)$ to $R(x, t) - Q(x, t)$, where:
- **Theorem 1** (Eqs. 10–11) establishes the large-time expansions
  $$R(x, t) = \frac{1}{2c}\sqrt{\frac{\lambda}{2\pi t}} + O(t^{-3/2}), \qquad Q(x, t) = \frac{1}{2c}\sqrt{\frac{\lambda}{2\pi t}} + O(t^{-1}) \qquad (t \to \infty).$$
- **Theorem 2** (Eq. 16) deduces the asymptotic equivalence
  $$|f_{\mathrm{ac}}(x, t) - g(x, t)| = O(t^{-1}) \qquad (t \to \infty),$$
  so $|f_{\mathrm{ac}}(x, t) - g(x, t)| \le C / t$ for large $t$.

## Module Map

- [`Papers/arxiv_2507_07525.lean`](Papers/arxiv_2507_07525/): Top-level umbrella module re-exporting the paper formalization.
- [`Papers/arxiv_2507_07525/Defs.lean`](Papers/arxiv_2507_07525/Defs.lean): Definitions of `telegraphAcDensity` ($f_{\mathrm{ac}}$), `telegraphLaw` ($f$), `planarFlightAcDensity` ($p_{\mathrm{ac}}$), `planarMarginalDensity` ($g$), `telegraphRemainder` ($R$), and `marginalRemainder` ($Q$), nonnegativity on the light cone, Bessel/Struve power-series identities (Eq. 7), equivalence of the time-derivative and $I_0/I_1$ forms of $f_{\mathrm{ac}}$ (Eqs. 3–4), and the common-$I_0$ cancellation $f_{\mathrm{ac}}(x, t) - g(x, t) = R(x, t) - Q(x, t)$ (Eqs. 8–9).
- [`Papers/arxiv_2507_07525/Asymptotics.lean`](Papers/arxiv_2507_07525/Asymptotics.lean): Proof that $f_{\mathrm{ac}}$ solves the hyperbolic telegraph PDE $\partial_t^2 f + 2\lambda \partial_t f - c^2 \partial_x^2 f = 0$ on $0 < t$ and $|x| < ct$ (Eq. 1), derivation of the 1D marginal density $g(x, t)$ by projecting the 2D planar flight distribution onto the coordinate axis (Eqs. 5–6), uniform exponent estimates (Eq. 13), Neumann–Bessel expansion of $\mathbf{L}_0$ (Eq. 14), singular arc decay (Eq. 15), **Theorem 1** (Eqs. 10–11; `theorem_1_telegraphRemainder`, `theorem_1_marginalRemainder`, `theorem_1`), and **Theorem 2** (Eq. 16; `theorem_2`, `theorem_2_eventually_bound`).
- [`Papers/arxiv_2507_07525/Examples.lean`](Papers/arxiv_2507_07525/Examples.lean): Section 4 numerical benchmark setup at $\lambda = 1, c = 2, x = 5, t \ge 5$ (Table 1), exact closed-form density difference and strict ordering $f_{\mathrm{ac}}(0, t) < g(0, t)$ at the origin $x = 0$, and a compiling counterexample and adjusted formulation for the strict inequality in Eq. (13).
- [`PaperLib/Analysis/SpecialFunctions/ModifiedStruveAsymptotics.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecialFunctions/ModifiedStruveAsymptotics.lean): Reusable special-function prerequisites for `Real.modStruveL 0`, including the integral identity $I_0(x) - \mathbf{L}_0(x) = \frac{2}{\pi}\int_0^{\pi/2} e^{-x\cos\theta}\,d\theta \le x^{-1}$, the large-argument asymptotic bound $\left|\mathbf{L}_0(x) - (2\pi x)^{-1/2}e^x\right| \le C x^{-3/2} e^x$, and the Neumann–Bessel series $\mathbf{L}_0(x) = \frac{4}{\pi}\sum_{k=0}^\infty \frac{(-1)^k}{2k+1} I_{2k+1}(x)$ (NIST DLMF 11.4.29 and 11.6.1).

## Scope & Verification

All definitions, intermediate lemmas, and main theorems (Section 2 identities and telegraph PDE, Section 3 Theorems 1 and 2, and Section 4 benchmark and origin properties) are formalized and proved in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms. Illustrative shape plots in Section 4 (Figures 1–2) are graphical visualizations of the densities $f$ and $g$ and contain no separate mathematical claims. See `## Formalization Notes` for a minor origin ($x = 0$) correction in Eq. (13).
