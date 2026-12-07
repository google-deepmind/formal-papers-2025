# Evaluating Gaussianity of Heterogeneous Fractional Brownian Motion

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete formalization in Lean 4 of *Evaluating Gaussianity of heterogeneous fractional Brownian motion* by Michał Balcerek, Adrian Pacheco-Pozo, Agnieszka Wyłomańska, and Diego Krapf (`arXiv:2501.10472v2`, DOI: `10.1088/1751-8121/adc9e5`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Foundations

All analytical definitions, identities, and theorems in Sections 2–4, Section 6, and Appendices A–B of `Manuscript_after_review_arxiv.tex` (`arXiv:2501.10472v2`) are formalized under standard Lean axioms without additional axioms or unproved assumptions:

- **Section 2 (Equations 1–3)**: Riemann–Liouville fractional kernel `L²` integrability, Lévy fractional Brownian motion `B_H(t)` via Wiener integration (Equation 1), Gaussian law `N(0, 2 D t^{2H})`, second and fourth moments, and heterogeneous fractional Brownian motion `X(t)` with fluctuating diffusivity `D(t)` (Equation 3).
- **Section 3 (Equations 4–13)**: Gaussian kurtosis baseline `K(t) = 3` (Equation 4), conditional mean-squared displacement (Equation 5), conditional fourth moment as a double time integral via the Gaussian fourth-moment (Isserlis) identity (Equations 7 and 11), unconditional moments (Equations 5 and 12), and the general kurtosis formula `K(t)` (Equation 13).
- **Section 4 (Equations 14–27)**: Finite mean dwell time `τ` for exponential dwell times (Equations 14 and 16) versus divergence of the first moment for power-law / Pareto dwell times with `0 < α < 1` (Equations 15 and 27), stationary probabilities `p_± = τ_± / (τ_+ + τ_-)` (Equation 18), inverse correlation time `1 / t_c = 1 / τ_+ + 1 / τ_-` (Equation 25), Laplace-domain transition probabilities and covariance (Equations 20–24), Kolmogorov projective-limit realization of the stationary two-state continuous-time Markov switching process, and the exact kurtosis series formula (Equation 26).
- **Section 5 (Equation 28) & Appendix A (Equations 30–35)**: Two-component zero-mean Gaussian mixture kurtosis `K(p, c) = 3 (p c² + (1 - p)) / (p c + (1 - p))²` (Equation 33), super-Gaussian lower bound `K(p, c) ≥ 3` (with equality iff `p = 0`, `p = 1`, or `c = 1`), and extremal upper bound `K_max(c) = 3 (c + 1)² / (4 c)` (Equations 28 and 35) achieved uniquely at `p_max = 1 / (c + 1)` for `c ≠ 1` (Equation 34). Monte Carlo simulation figures in Section 5 are empirical plots rather than mathematical claims.
- **Section 6 (Equation 29)**: Squared Hellinger distance `H²(p, q) = 1 - ∫_ℝ √(p(x) q(x)) dx` (Equation 29), symmetry, `[0, 1]` bounds, definiteness up to Lebesgue almost-everywhere equality, and closed-form evaluation for centered Gaussian densities.
- **Appendix B (Equations 36–60)**: Gamma and Pochhammer rising-factorial identities, alternating binomial partial-fraction summation (Equation 54), triangle-symmetry double-integral evaluation (Equations 46–55), and the full series derivation of Equation 26.

## Module Map

- [`Papers/arxiv_2501_10472.lean`](Papers/arxiv_2501_10472/): root import file exporting all modules of the formalization.
- [`Papers/arxiv_2501_10472/Defs.lean`](Papers/arxiv_2501_10472/Defs.lean): kurtosis functional, Riemann–Liouville fractional kernels, Markovian switching parameters and Laplace-domain quantities, Pochhammer rising factorials, Markovian kurtosis series, two-component Gaussian mixtures, and PDF squared Hellinger distance.
- [`Papers/arxiv_2501_10472/GaussianMixture.lean`](Papers/arxiv_2501_10472/GaussianMixture.lean): Gaussian baseline kurtosis (`K = 3`), squared Hellinger distance properties and closed-form Gaussian Hellinger distance (Section 6), two-component Gaussian mixture kurtosis bounds and extremal maximizer (Section 5 & Appendix A), and verification of the Appendix A numerical evaluation note.
- [`Papers/arxiv_2501_10472/GeneralKurtosis.lean`](Papers/arxiv_2501_10472/GeneralKurtosis.lean): Lévy FBM and heterogeneous FBM constructed via Wiener integrals of Riemann–Liouville kernels, conditional and unconditional second and fourth moments, and the general kurtosis formula `K(t)` (Sections 2–3).
- [`Papers/arxiv_2501_10472/MarkovianProcess.lean`](Papers/arxiv_2501_10472/MarkovianProcess.lean): exponential vs Pareto dwell-time moment dichotomy, Laplace-domain renewal/Markov identities, and Kolmogorov projective-limit construction of the stationary dichotomous Markov switching process (Section 4).
- [`Papers/arxiv_2501_10472/MarkovianKurtosis.lean`](Papers/arxiv_2501_10472/MarkovianKurtosis.lean): binomial–Pochhammer–Gamma double-integral series expansion, exact kurtosis series for Markovian switching FBM (Section 4.1 & Appendix B), and homogeneous and short-time limits.
- `## Formalization Notes`: record of a typographical slip in the numerical evaluation at `c = 10` in Appendix A (`arXiv:2501.10472v2`).

## Formalization Notes

The notes below record mathematical discrepancies identified in `Manuscript_after_review_arxiv.tex` (`arXiv:2501.10472v2`, *Evaluating Gaussianity of heterogeneous fractional Brownian motion* by Michał Balcerek, Adrian Pacheco-Pozo, Agnieszka Wyłomańska, and Diego Krapf) during Lean 4 formalization.

### 1. Maximizing Mixing Weight `p_max` at `c = 10` in Appendix A

- **Compiled Location**: `Manuscript_after_review_arxiv.tex`, Appendix A (immediately following Equation 35).
- **Compiled Statement**: For a two-component zero-mean Gaussian mixture $f(x) = p f_1(x) + (1 - p) f_2(x)$ with component variances $\sigma_1^2 = 2 D_+$, $\sigma_2^2 = 2 D_-$, and ratio $c = \sigma_1^2 / \sigma_2^2$, Equation 34 states $p_{\max} = \frac{1}{c + 1} = \frac{\sigma_2^2}{\sigma_1^2 + \sigma_2^2}$ and Equation 35 states $K_{\max} = 3 \frac{(c + 1)^2}{4 c}$. The prose immediately following Equation 35 then evaluates $c = 10$ as:
  > "For the values $\sigma_1^2 = 2D_+, \sigma_2^2 = 2D_-$ considered in the article, $c=10$ and thus $p_{\max}=\frac{10}{11},$ for which the kurtosis is equal to $K = 3\cdot \frac{121}{40} \approx 9$."
- **Note**: Under $c = \sigma_1^2 / \sigma_2^2 = 10$, Equation 34 gives
  $$p_{\max} = \frac{1}{c + 1} = \frac{1}{11}$$
  for the weight $p$ of the larger-variance component $f_1$ (while $1 - p_{\max} = \frac{10}{11}$ is the weight of the smaller-variance component $f_2$). Evaluating the mixture kurtosis $K(p, c) = 3 \frac{p c^2 + (1 - p)}{(p c + (1 - p))^2}$ (Equation 33) at $p = \frac{10}{11}$ and $c = 10$ yields
  $$K\!\left(\frac{10}{11}, 10\right) = 3 \cdot \frac{\frac{10}{11} \cdot 100 + \frac{1}{11}}{\left(\frac{10}{11} \cdot 10 + \frac{1}{11}\right)^2} = \frac{33033}{10201} \neq \frac{363}{40} = 3 \cdot \frac{121}{40},$$
  whereas evaluating at $p = \frac{1}{11}$ and $c = 10$ yields $K\!\left(\frac{1}{11}, 10\right) = \frac{363}{40} = K_{\max}(10)$.
- **Formal Verification & Repair**:
  - `Papers.arxiv_2501_10472.gaussianMixtureKurtosisRatio_eq_max_iff` in [`Papers/arxiv_2501_10472/GaussianMixture.lean`](Papers/arxiv_2501_10472/GaussianMixture.lean) proves that for all $0 \le p \le 1$ and $c > 0$ with $c \ne 1$, $K(p, c) = K_{\max}(c)$ holds if and only if $p = \frac{1}{c + 1}$.
  - `Papers.arxiv_2501_10472.gaussianMixtureKurtosisRatio_ten_at_true_argmax` proves $K(1/11, 10) = 363/40 = K_{\max}(10)$.
  - `Papers.arxiv_2501_10472.gaussianMixtureKurtosisRatio_ten_at_ten_elevenths_ne` provides the explicit counterexample $K(10/11, 10) = 33033/10201 \neq 3 \cdot (121/40)$.

## Source & Attribution

- **Title**: *Evaluating Gaussianity of heterogeneous fractional Brownian motion*
- **Author(s)**: Michał Balcerek, Adrian Pacheco-Pozo, Agnieszka Wyłomańska, Diego Krapf
- **Copyright**: Copyright © 2025 Michał Balcerek, Adrian Pacheco-Pozo, Agnieszka Wyłomańska, Diego Krapf (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.10472 (`arXiv:2501.10472v2`); DOI: https://doi.org/10.1088/1751-8121/adc9e5; arXiv cond-mat.stat-mech (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
