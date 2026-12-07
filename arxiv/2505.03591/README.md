# Candidate Voter Dynamics (`arXiv:2505.03591v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model and analytical derivations in *Candidate Voter Dynamics* by Christoph Borgers, Natasa Dragovic, and Arkadz Kirshtein (`arXiv:2505.03591v2`).

## Source & Attribution

- **Title**: *Candidate Voter Dynamics*
- **Author(s)**: Christoph Borgers, Natasa Dragovic, Arkadz Kirshtein
- **Copyright**: Copyright © 2025 Christoph Borgers, Natasa Dragovic, Arkadz Kirshtein (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.03591 (`arXiv:2505.03591v2`); arXiv physics.soc-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, theorems, and proofs are verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2505_03591`.

The formalization covers every analytical definition, formula, integral evaluation, derivative identity, conservation law, weak-convergence statement, and switching-boundary property in Sections 2, 3, 3.1, 5.1, and Appendix 7.1 of `arXiv:2505.03591v2`. Numerical ODE simulation trajectories and parameter sweep plots in Section 4 and the Figure 6 numerical simulation in Section 5.1 (Figures 1–6) are computational experiments outside the scope of formal proof.

## Module Structure

- `Papers/arxiv_2505_03591.lean` — Root export module re-exporting all formalization submodules.
- `Papers/arxiv_2505_03591/Defs.lean` — Bounded-confidence interaction kernel $\eta_\nu$, empirical Dirac and Gaussian-smoothed opinion measures, uniform Riemann-sum grid discretization, cubic Hermite initial density, particle and continuous Hegselmann–Krause equations, and two- and three-candidate vote shares and steepest-ascent dynamics.
- `Papers/arxiv_2505_03591/VoterDynamics.lean` — Section 2 results: interaction-kernel monotonicity and decay, probability measure verification, weak convergence in `MeasureTheory.ProbabilityMeasure ℝ` of Riemann-sum Dirac discretizations and Gaussian mollifications, particle weighted-mean conservation, cubic Hermite uniqueness and $C^1$ unit-mass regularity, skew-symmetry of the continuous velocity pairing, and non-degenerate equilibrium witnesses.
- `Papers/arxiv_2505_03591/TwoCandidate.lean` — Sections 3–3.1 and Appendix 7.1 results: closed-form Gaussian–error-function evaluations for $S_L(\ell, r)$ and $S_R(\ell, r)$, exact partial derivatives $\partial S_L / \partial \ell$ and $\partial S_R / \partial r$, reflection symmetry, collision switching-boundary velocity continuity and separation rates, and non-degenerate two-cluster global witnesses.
- `Papers/arxiv_2505_03591/ThreeCandidate.lean` — Section 5.1 results: closed-form evaluations for $S_L(\ell, m, r)$, $S_M(\ell, m, r)$, and $S_R(\ell, m, r)$, exact partial derivatives $\partial S_L / \partial \ell$, $\partial S_M / \partial m$ (repaired), and $\partial S_R / \partial r$, a non-degenerate two-cluster global witness, and a counterexample demonstrating the sign discrepancies in printed Equation (28).

## Formalization Notes

- **Sign discrepancies in printed Equation (28) for $\partial S_M / \partial m$ (`Candidate_voter_arxiv_version.tex:556-570`, `arXiv:2505.03591v2`)**: In Section 5.1, the middle candidate's vote share for the Gaussian-smoothed opinion density $f(x, t) = \sum_{i=1}^n w_i \frac{e^{-(x - X_i)^2/(2\sigma^2)}}{\sqrt{2\pi\sigma^2}}$ is given in Equation (25) (`Candidate_voter_arxiv_version.tex:535-539`) by
  $$S_M(\ell, m, r, t) = \gamma \sum_{i=1}^n w_i \frac{e^{-\frac{(X_i - m)^2}{2\xi^2}}}{2\xi} \left[ \mathrm{erf}\!\left(-\frac{\frac{\gamma}{\sigma}\left(\frac{\ell+m}{2} - X_i\right) - \frac{\sigma}{\gamma}\frac{m-\ell}{2}}{\sqrt{2}\xi}\right) - \mathrm{erf}\!\left(-\frac{\frac{\gamma}{\sigma}\left(\frac{r+m}{2} - X_i\right) + \frac{\sigma}{\gamma}\frac{r-m}{2}}{\sqrt{2}\xi}\right) \right],$$
  with $\xi = \sqrt{\gamma^2 + \sigma^2}$. Differentiating $S_M$ with respect to $m$ yields
  $$\begin{aligned}
  \frac{\partial S_M}{\partial m}(\ell, m, r, t)
  &= \gamma \sum_{i=1}^n w_i \frac{e^{-\frac{(X_i - m)^2}{2\xi^2}}(X_i - m)}{2\xi^3} \left[ \mathrm{erf}\!\left(-\frac{\frac{\gamma}{\sigma}\left(\frac{\ell+m}{2} - X_i\right) - \frac{\sigma}{\gamma}\frac{m-\ell}{2}}{\sqrt{2}\xi}\right) - \mathrm{erf}\!\left(-\frac{\frac{\gamma}{\sigma}\left(\frac{m+r}{2} - X_i\right) + \frac{\sigma}{\gamma}\frac{r-m}{2}}{\sqrt{2}\xi}\right) \right] \\
  &\quad - \gamma \sum_{i=1}^n w_i \frac{e^{-\frac{(X_i - m)^2}{2\xi^2}}}{\sqrt{8\pi}\xi^2} \left(\frac{\gamma}{\sigma} - \frac{\sigma}{\gamma}\right) \exp\!\left[-\frac{\left(\frac{\gamma}{\sigma}\left(\frac{\ell+m}{2} - X_i\right) - \frac{\sigma}{\gamma}\frac{m-\ell}{2}\right)^2}{2\xi^2}\right] \\
  &\quad + \gamma \sum_{i=1}^n w_i \frac{e^{-\frac{(X_i - m)^2}{2\xi^2}}}{\sqrt{8\pi}\xi^2} \left(\frac{\gamma}{\sigma} - \frac{\sigma}{\gamma}\right) \exp\!\left[-\frac{\left(\frac{\gamma}{\sigma}\left(\frac{m+r}{2} - X_i\right) + \frac{\sigma}{\gamma}\frac{r-m}{2}\right)^2}{2\xi^2}\right].
  \end{aligned}$$
  In printed Equation (28) (`Candidate_voter_arxiv_version.tex:556-570`), the signs of the $\frac{\sigma}{\gamma}\frac{m-\ell}{2}$ terms (lines 559 and 567) and the $\frac{\sigma}{\gamma}\frac{r-m}{2}$ terms (lines 563 and 570) are reversed, and the leading signs of both Gaussian boundary terms are reversed (`+` instead of `-` in line 565, and `-` instead of `+` in line 568).
  - **Counterexample**: `Papers.arxiv_2505_03591.threeCandidateDerivMEvalPaper_ne_true_deriv` (from `Papers.arxiv_2505_03591.threeCandidateDerivMEvalPaper_lt_true_deriv` in `Papers/arxiv_2505_03591/ThreeCandidate.lean`) instantiates the valid configuration $n = 1$, $w_0 = 1$, $X_0 = 1$, $\gamma = 2$, $\sigma = 1$, $\ell = -1$, $m = 0$, $r = 1$ (satisfying $\ell < m < r$, $\gamma > 0$, $\sigma > 0$, $w_0 \ge 0$, $\sum_i w_i = 1$) and proves that the verbatim printed expression `threeCandidateDerivMEvalPaper` is strictly smaller than the true partial derivative $\partial S_M / \partial m$ at $m = 0$.
  - **Repaired derivative**: `Papers.arxiv_2505_03591.threeCandidateDerivMEval` and `Papers.arxiv_2505_03591.hasDerivAt_threeCandidateShareM` prove the exact derivative identity above, and `Papers.arxiv_2505_03591.hasDerivAt_of_isThreeCandidateSol_smooth` applies it to the three-candidate ODE system.
