# Random Positive Linear Operators and Their Applications to Nonparametric Statistics (`arXiv:2508.13931v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, theorems, corollaries, and proofs of `arXiv:2508.13931v1` inside `namespace Papers.arxiv_2508_13931`.

## Source & Attribution

- **Title**: *Random positive linear operators and their applications to nonparametric statistics*
- **Author(s)**: José A. Adell, J. T. Alcalá, C. Sangüesa
- **Copyright**: Copyright © 2025 José A. Adell, J. T. Alcalá, C. Sangüesa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.13931 (`arXiv:2508.13931v1`); DOI: https://doi.org/10.1007/s11749-025-00984-8; *Test*, 34, 981–1011 (2025).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint `arXiv:2508.13931v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem in `Papers.arxiv_2508_13931` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproved conjecture or preprint hypotheses. In particular, Păltănea's second-modulus Bernstein estimates, Bernstein–Kantorovich contraction and Kullback–Leibler localization bounds, and Massart's (1990) tight Dvoretzky–Kiefer–Wolfowitz inequality with prefactor $2$ are proved in full from `Mathlib` and `TauCeti` foundations in `PaperLib`.

All analytical results of Sections 2–7 and Appendix A of `arXiv:2508.13931v1` are formalized; the empirical Monte Carlo simulation plots in Figures 1–3 of Section 7 are non-theorem numerical illustrations, while Lemma 7.1, the explicit smoothness and degree bounds for $F_\beta(x) = x^\beta$ and $\rho_\beta(x) = \beta x^{\beta - 1}$, and concrete product-measure non-vacuity instances at $\beta \in \{3/2, 2, 5/2, 3\}$ are proved in `PowerDistributions.lean`. Statement discrepancies encountered during formalization are documented with compiling counterexamples in [Formalization Notes](#formalization-notes).

## Module Map

- [`Papers/arxiv_2508_13931.lean`](Papers/arxiv_2508_13931/): Top-level umbrella exporting all modules of the formalization.
- [`Papers/arxiv_2508_13931/Defs.lean`](Papers/arxiv_2508_13931/Defs.lean): Empirical Bernstein estimators $B_m(Y_n; \cdot)$ and $B_m^{(k)}(Y_n; \cdot)$, variance profile $\sigma^2(F)$, shifted-binomial derivative variance operator $L_{m, k}(\rho; \cdot)$, and explicit finite-sample constants $l_{k, \alpha}(m)$, $q_m(x)$, $l_\alpha$, $d_k$, $r_k(m)$, and $s_k(m)$.
- [`Papers/arxiv_2508_13931/RandomOperators.lean`](Papers/arxiv_2508_13931/RandomOperators.lean): Section 2 — product probability space independence, deterministic random-argument positive linear operators and weak-convergence limits, Bernstein and Weierstrass–Hermite operator examples (Examples 1–2: Rodrigues' formula, derivative intertwining, and $L^2(\gamma)$ Wiener–Hermite expansion), random positive linear operators, quantile equality in law, random Weierstrass kernel CDF estimators, and monotonicity preservation.
- [`Papers/arxiv_2508_13931/BernsteinKantorovich.lean`](Papers/arxiv_2508_13931/BernsteinKantorovich.lean): Section 3 — B-spline / Irwin–Hall representation of forward differences, Bernstein derivative identities, Theorem 3.1 (equations (27)–(28)), Theorem 3.2 (equations (32)–(33)) proved via contraction scaling (equation (34)), and Theorem 3.3 exponential localization.
- [`Papers/arxiv_2508_13931/ConfidenceBands.lean`](Papers/arxiv_2508_13931/ConfidenceBands.lean): Section 4 — Kolmogorov–Smirnov operator-norm control via Massart's tight DKW inequality (equation (40)), minimal degree `bandMinDegree`, Theorem 4.1 (equations (41)–(43)), Corollary 4.2 (equations (44)–(45)), Corollary 4.3 (equations (46)–(47)), and Corollary 4.4 (equations (49)–(50)) with exact MSE and MISE for the degree-$2$ uniform estimator.
- [`Papers/arxiv_2508_13931/ConfidenceIntervalsCdf.lean`](Papers/arxiv_2508_13931/ConfidenceIntervalsCdf.lean): Section 5 and Appendix Lemma A.1 — Bennett rate lower bounds (equation (51)), MGF and tail concentration for weighted sums of independent bounded processes, Theorem 5.1 (equations (52)–(53)), Corollary 5.2 (equation (54)), and Corollary 5.3 (equations (56)–(58)) with minimal degree `cdfIntervalMinDegree` and Hölder / locally-constant degree bounds.
- [`Papers/arxiv_2508_13931/ConfidenceIntervalsDeriv.lean`](Papers/arxiv_2508_13931/ConfidenceIntervalsDeriv.lean): Section 6 and Appendix Lemma A.2 — step and centered forward-difference kernels, exact second-moment identity, smooth-CDF counterexample to the centered kernel bound $|Z(x)| \le d_k$ of Appendix Lemma A.2 at $k = 2$, uncentered Bennett concentration bridge preserving all source constants, Theorem 6.1 (equation (65)), Theorem 6.2 (equations (66)–(70)), and Corollary 6.3 (equations (71)–(72)).
- [`Papers/arxiv_2508_13931/PowerDistributions.lean`](Papers/arxiv_2508_13931/PowerDistributions.lean): Section 7 — power distribution family $F_\beta(x) = x^\beta$ and $\rho_\beta(x) = \beta x^{\beta - 1}$, Lemma 7.1 (equations (74)–(75)) exact first and second moduli of continuity, explicit Bernstein and Bernstein–Kantorovich error bounds, and concrete intended-domain joint non-vacuity witnesses across $\beta \in \{3/2, 2, 5/2, 3\}$.

## Companion `PaperLib` Modules

- `PaperLib.Analysis.Approximation.Paltanea`: Jacobi step-weight, Ditzian–Totik weighted second modulus of smoothness, contraction scaling, Shannon entropy barrier, and Păltănea's $3/2$ pointwise and $2$ / $5/2$ uniform Bernstein bounds.
- `PaperLib.Analysis.Approximation.BernsteinKantorovich`: Iterated forward differences via Irwin–Hall B-spline integrals, real Bernstein derivative intertwining, shifted-binomial and Bernstein–Kantorovich positive linear maps, and Bernoulli Kullback–Leibler exponential localization.
- `PaperLib.Statistics.Nonparametric.MassartDkwExt`: Massart's (1990) tight finite-sample one-sided and two-sided Dvoretzky–Kiefer–Wolfowitz inequalities for empirical distribution functions and Kolmogorov–Smirnov distances, plus $n = 1$ exactness and sharpness witnesses.

## Formalization Notes

Source: José A. Adell, J. T. Alcalá, and C. Sangüesa, *"Random positive linear operators and their applications to nonparametric statistics"*, `arXiv:2508.13931v1` (*Test* 34, 981–1011, 2025; `randlindArxiv.tex`).

### 1. Centered vs. Uncentered Kernel Bound in Appendix Lemma A.2

- **Compiled location**: `randlindArxiv.tex`, Appendix A, Lemma A.2 (lines 967–986).
- **Statement in `arXiv:2508.13931v1`**: For $1 \le k < m$ and $0 \le x \le 1 - k / m$, Appendix Lemma A.2 defines
  $$Z(x) = G(x) - \Delta_{1/m}^k F(x), \qquad G(x) = \sum_{j=0}^{k-1} \binom{k-1}{j} (-1)^{k-1-j} \bigl(S_1(F(x + (j+1)/m)) - S_1(F(x + j/m))\bigr),$$
  and states the uniform bound $|Z(x)| \le d_k := \binom{k-1}{\lfloor k/2 \rfloor}$.
- **Discrepancy**: Because $S_1(t) = \mathbf{1}_{U \le t}$ jumps at most once across the disjoint intervals $(F(x + j/m), F(x + (j+1)/m)]$, the uncentered step kernel satisfies $|G(x)| \le d_k$ (`abs_derivStepKernel_le`). At $k = 1$, $G(x) \in \{0, 1\}$ and $\Delta_{1/m}^1 F(x) \in [0, 1]$, so $|Z(x)| \le 1 = d_1$ holds (`abs_derivCenteredKernel_one_le`). For $k \ge 2$, however, subtracting the nonzero deterministic forward difference $\Delta_{1/m}^k F(x)$ can push $|Z(x)|$ strictly above $d_k$: at $k = 2$ ($d_2 = 1$), whenever $\Delta_{1/m}^2 F(x) < 0$ and the observation falls in $(x + 1/m, x + 2/m]$ so that $G(x) = 1$, one has $Z(x) = 1 - \Delta_{1/m}^2 F(x) > 1 = d_2$.
- **Counterexample**: `Papers.arxiv_2508_13931.exists_smooth_cdf_counterexample_lemma_A2` (in `Papers/arxiv_2508_13931/ConfidenceIntervalsDeriv.lean`) constructs the Borel probability measure $Q$ on $[0, 1]$ with smooth strictly increasing distribution function $F(t) = 1 - (1 - t)^8 \in C^2([0, 1])$ and positive density $F^{(1)}(t) = 8(1 - t)^7 > 0$ on $(0, 1)$, and proves that at $k = 2$, $m = 4$, and $x = 1/8 \in [0, 1 - 2/4]$, $Q(|Z(1/8)| > d_2) > 0$.
- **Resolution**: In `Papers/arxiv_2508_13931/ConfidenceIntervalsDeriv.lean`, Appendix Lemma A.2 is formalized via `abs_derivStepKernel_le` ($|G(x)| \le d_k$), `abs_derivCenteredKernel_one_le` ($|Z(x)| \le d_1$ at $k = 1$), `abs_derivCenteredKernel_le_two_mul` ($|Z(x)| \le 2 d_k$ for all $k \ge 1$), and the exact second-moment identity `integral_sq_derivStepKernel_eq`. Moreover, `integral_exp_mul_sub_integral_le_exp_bennettPhi` and `measureReal_abs_sum_weighted_centered_ge_le` establish the Bennett moment-generating-function bound $\mathbb{E}[\exp(\pm \beta (G - \mathbb{E}[G]))] \le \exp((\Phi(\beta d_k) / d_k^2) \mathbb{E}[G^2])$ directly from the uncentered bound $|G(x)| \le d_k$ (`0 < d_k`), so Theorem 6.1, Theorem 6.2, and Corollary 6.3 hold in full with all constants $d_k$, $r_k(m)$, and $s_k(m)$ unchanged.

### 2. Homogeneity Factor $\beta$ in Section 7 Density Modulus Bound

- **Compiled location**: `randlindArxiv.tex`, Section 7 (*Simulations*), unnumbered display equation immediately following equation (77) (line 626).
- **Statement in `arXiv:2508.13931v1`**: For $\rho_\beta(x) = \beta x^{\beta - 1}$ with $1 < \beta < 2$, the unnumbered display following equation (77) writes
  $$|B_{m, 1}(\rho_\beta; x) - \rho_\beta(x)| \le 2 \omega\!\left(\rho_\beta; \frac{1}{m}\right) + \frac{3}{2} \omega_2\!\left(\rho_\beta; \frac{\sigma(x)}{\sqrt{m}}\right) \le \frac{2\beta}{m^{\beta - 1}} + \frac{3}{2} (2 - 2^{\beta - 1}) \frac{\sigma(x)^{\beta - 1}}{m^{(\beta - 1)/2}}.$$
- **Discrepancy**: Since $\rho_\beta = \beta F_{\beta - 1}$, Lemma 7.1 (equation (75)) gives $\omega_2(\rho_\beta; h) = \beta \omega_2(F_{\beta - 1}; h) = \beta (2 - 2^{\beta - 1}) h^{\beta - 1}$ for $0 \le h \le 1/2$, whereas the second summand on the right-hand side of that display omits the factor $\beta > 1$ (leaving the asymptotic rate $m \sim n^{1/\beta}$ in equation (77) unaffected).
- **Counterexample**: `Papers.arxiv_2508_13931.gt_modulus_sum_powerDensityUnitInterval_without_beta` (in `Papers/arxiv_2508_13931/PowerDistributions.lean`) proves that for every $1 < \beta < 2$, $m \ge 2$, and $x \in (0, 1)$, the printed right-hand side is strictly smaller than the middle modulus sum $2 \omega(\rho_\beta; 1/m) + \frac{3}{2} \omega_2(\rho_\beta; \sigma(x)/\sqrt{m})$.
- **Resolution**: `Papers.arxiv_2508_13931.abs_bernsteinKantorovichMap_one_powerDensityUnitInterval_le_of_le_two` proves the bound with the $\beta$ factor restored:
  $$|B_{m, 1}(\rho_\beta; x) - \rho_\beta(x)| \le \frac{2\beta}{m^{\beta - 1}} + \frac{3}{2} \beta (2 - 2^{\beta - 1}) \frac{\sigma(x)^{\beta - 1}}{m^{(\beta - 1)/2}}.$$

### 3. Minimal Degree Condition $m > k$ vs. $m > 1$ in Theorem 6.2

- **Compiled location**: `randlindArxiv.tex`, Section 6, opening paragraph and Theorem 6.2 (equations (68)–(70)).
- **Clarification**: The opening paragraph of Section 6 fixes $k \in \mathbb{N}$ and assumes $m > k$, which is required for the operators $B_{m, k}$ (equation (31)) and $L_{m, k}$ (equation (63)) to be well-defined. The statement of Theorem 6.2 writes "where $m > 1$ is the first positive integer" satisfying equations (69) and (70); for $k \ge 2$, this is read subject to Section 6's standing assumption $m > k$. Accordingly, `Papers.arxiv_2508_13931.derivIntervalMinDegree` (in `Papers/arxiv_2508_13931/ConfidenceIntervalsDeriv.lean`) selects the minimal integer $m > k$ satisfying equations (69)–(70), which coincides with $m > 1$ when $k = 1$ (Corollary 6.3).
