# Limiting Distributions of Ratios of Binomial Random Variables (`arXiv:2506.13071v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Adriel Barretto and Zachary Lubberts, *Limiting distributions of ratios of Binomial random
variables* (`arXiv:2506.13071v1`, *The Oculus*, 2025, pp. 80–91).

## Formalization Notes

1. **Transposed exponents in the displayed definition of $R$ in Theorem 1**
   (`main.tex`, Section 2, Theorem 1, lines 98–119, `arXiv:2506.13071v1`):

   - **Note**: In the displayed equation inside the statement of Theorem 1 (lines 101–103),
     the ratio is written
     $$R = \frac{X^r}{(X + Y)^s},$$
     whereas the Abstract (line 33), Section 1 (line 41), Equation (1) (line 48), the Section 2
     Taylor derivation (lines 91–94), Section 3 (line 356), and all three limit formulas inside
     Theorem 1 itself (lines 108, 112, 116) define and analyze
     $$R = \frac{X^s}{(X + Y)^r}.$$

   - **Counterexample to the literal display**: If $R$ is taken literally as $R_{\mathrm{lit}} =
     X^r / (X + Y)^s$ (with $0 / 0 = 0$), the universal convergence statement in Theorem 1 does not
     hold under the stated scaling and centering. Specifically, taking $r = 1$, $s = 2$, $p = 1/2$,
     $\alpha = 1$, and $n_k = m_k = k + 1$ with independent $X_k \sim \mathrm{Binomial}(k + 1, 1/2)$
     and $Y_k \sim \mathrm{Binomial}(k + 1, 1/2)$ on the product probability space
     $\mathrm{Binomial}(k + 1, 1/2) \otimes \mathrm{Binomial}(k + 1, 1/2)$, we have
     $R_{\mathrm{lit}, k} = X_k / (X_k + Y_k)^2 \le 1$ everywhere, so the centered and scaled random
     variable
     $$W_k = (k + 1)^{-1/2} \left(R_{\mathrm{lit}, k} - \frac{k + 1}{4}\right)$$
     satisfies $W_k \le (k + 1)^{-1/2}(1 - (k + 1)/4) \to -\infty$ pointwise as $k \to \infty$,
     and therefore cannot converge in distribution to the centered Normal law
     $\mathcal{N}(0, 5/32)$ (or to any centered Normal distribution).

   - **Formal disproof and repaired formalization**:
     - Disproof of the literal exponent-transposed statement in
       [`CounterexampleAndFilters.lean`](Papers/arxiv_2506_13071/CounterexampleAndFilters.lean):
       `Papers.arxiv_2506_13071.binomialRatioLiteral`,
       `Papers.arxiv_2506_13071.exists_counterexample_literal_exponent_swap`, and
       `Papers.arxiv_2506_13071.thm_main_literal_exponent_swap_counterexample`.
     - Amended statements with $R = X^s / (X + Y)^r$ (`binomialRatio s r`) in
       [`MainTheorem.lean`](Papers/arxiv_2506_13071/MainTheorem.lean):
       `Papers.arxiv_2506_13071.thm_main_case_i`,
       `Papers.arxiv_2506_13071.thm_main_case_ii`,
       `Papers.arxiv_2506_13071.thm_main_case_iii`, and
       `Papers.arxiv_2506_13071.thm_main` (together with sequential and bivariate specializations
       `thm_main_seq_i`, `thm_main_seq_ii`, `thm_main_seq_iii`, `thm_main_bivariate_i`,
       `thm_main_bivariate_ii`, and `thm_main_bivariate_iii`).

## Source & Attribution

- **Title**: *Limiting distributions of ratios of Binomial random variables*
- **Author(s)**: Adriel Barretto, Zachary Lubberts
- **Copyright**: Copyright © 2025 Adriel Barretto, Zachary Lubberts (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.13071 (`arXiv:2506.13071v1`, 2025-06-16); *The Oculus*, 2025, pp. 80–91
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Axioms and completeness**: All definitions, analytic estimates, probabilistic concentration
  lemmas, and asymptotic normality theorems are proved under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external pillar axioms.
- **Exponent convention in Theorem 1**: In `main.tex` (Section 2,
  Theorem 1), the displayed definition writes $R = X^r / (X + Y)^s$, whereas the Abstract,
  Section 1, Equation (1), Section 2 prose, Section 3, and the limit expressions in Theorem 1
  itself all use $R = X^s / (X + Y)^r$. The main convergence theorems in `MainTheorem.lean`
  formalize the intended ratio $R = X^s / (X + Y)^r$ (`binomialRatio s r`), while
  `CounterexampleAndFilters.lean` (`thm_main_literal_exponent_swap_counterexample`) gives a
  complete formal counterexample refuting the literal exponent-transposed display (see
  `## Formalization Notes`).
- **Zero-denominator convention**: On the event $\{X + Y = 0\}$ (which has probability
  $(1 - p)^{n + m} \to 0$ when $p \in (0, 1)$ and $n, m \to \infty$), `binomialRatio s r` evaluates
  to `0` via Lean's totalized division `0 / 0 = 0`. Theorem
  `tendstoInDistribution_binomialRatio_congr_zero` proves that any measurable random variable
  agreeing with $X^s / (X + Y)^r$ whenever $X + Y \neq 0$ has the exact same limiting distribution
  in all regimes.
- **Omitted empirical simulations**: The Monte Carlo numerical experiments and empirical plots in
  Section 3 (Subsections 3.1–3.4, Figures 1–4) are omitted as numerical simulations, while the
  discrete Kullback–Leibler divergence and Gibbs' inequality from Equations (4)–(5) of Section 3
  are formalized in `Defs.lean`. Section 4 (Conclusion) is narrative commentary with no formal
  theorems.

## Module & Source Correspondence

- [`Papers/arxiv_2506_13071.lean`](Papers/arxiv_2506_13071/): Top-level umbrella module exporting
  all five submodules below.
- [`Defs.lean`](Papers/arxiv_2506_13071/Defs.lean) (*Section 1, Section 2 Eq. (1), Section 3 Eqs. (4)–(5)*):
  - `binomialRatioFun`, `binomialRatio`, `binomialRatioLiteral`: deterministic ratio
    $f(x, y) = x^s / (x + y)^r$, ratio random variable $X^s / (X + Y)^r$, and literal
    exponent-transposed expression $X^r / (X + Y)^s$.
  - `binomialRatioGrad`, `binomialRatioHessian`, `binomialRatioLinear`, `binomialRatioRemainder`,
    `binomialRatioFun_eq_add_linear_add_remainder`: first-order Taylor linearization and
    quadratic remainder decomposition around $(np, mp)$.
  - `discreteKLDiv`, `discreteKLDiv_nonneg`: discrete Kullback–Leibler divergence
    $D_{\mathrm{KL}}(A \parallel B) = \sum_{x} A(x)[\log A(x) - \log B(x)]$ and Gibbs'
    inequality.
  - `measurable_binomialRatioFun`, `measurable_binomialRatio`, `aemeasurable_binomialRatio`,
    `measurable_binomialRatioLinear`, `measurable_binomialRatioRemainder`: Borel measurability.
- [`MatrixConcentration.lean`](Papers/arxiv_2506_13071/MatrixConcentration.lean) (*Section 2: Lemma 1, Eq. (2) spectral bound, Binomial concentration & CLT*):
  - `exists_abs_eigenvalue_le_row_sum`, `abs_eigenvalue_le_sum_abs`,
    `opNorm_toEuclideanCLM_le_sum_abs`: Gershgorin eigenvalue bound and Euclidean operator norm
    bound $\|\nabla^2 f(x, y)\|_2 \le \sum_{i,j} |(\nabla^2 f(x, y))_{ij}|$ for real symmetric
    matrices.
  - `slutsky_add`: Slutsky's theorem (Section 2, Lemma 1).
  - `measureReal_abs_sub_binomial_gt_sqrt_log_le`: Hoeffding concentration tail bound
    $\mathbb{P}[|X - np| > C \sqrt{n \log n}] \le C n^{-2}$ for $C \ge 2$ and $n \ge 1$.
  - `tendstoInDistribution_linear_comb_binomial`: Gaussian central limit theorem via
    characteristic functions for linear combinations $a_i (X_i - n_i p) + b_i (Y_i - m_i p)$ of
    independent Binomial random variables.
- [`TaylorHessian.lean`](Papers/arxiv_2506_13071/TaylorHessian.lean) (*Section 2: Eq. (2) & Eq. (3) Taylor–Lagrange remainder bound*):
  - `contDiffOn_binomialRatioFun_segment`, `exists_taylor_approx_binomialRatioFun`,
    `exists_taylor_approx_binomialRatioFun_mean`: $C^2$ regularity along line segments in
    $(0, \infty) \times [0, \infty)$ and second-order Taylor expansion with Lagrange remainder.
  - `opNorm_binomialRatioHessian_le`, `abs_binomialRatioRemainder_le_hessian`,
    `abs_binomialRatioRemainder_le`: Hessian operator-norm bound and deterministic remainder bound
    $|Q(x, y)| \le K n^{s - 2} \log(n + m) / (n + m)^{r - 1}$ on concentration boxes
    $|x - np| \le C\sqrt{n \log n}$, $|y - mp| \le C\sqrt{m \log m}$ (Equations (2)–(3)).
- [`CounterexampleAndFilters.lean`](Papers/arxiv_2506_13071/CounterexampleAndFilters.lean) (*Section 2: parameter-regime filters & Theorem 1 display counterexample*):
  - `bivariateRatioFilter_i`, `bivariateRatioFilter_ii`, `bivariateRatioFilter_iii`: restricted
    bivariate filters on $\mathbb{N} \times \mathbb{N}$ for the three growth regimes of $(n, m)$,
    with `Filter.NeBot` and `Filter.IsCountablyGenerated` instances.
  - `exists_counterexample_literal_exponent_swap`,
    `thm_main_literal_exponent_swap_counterexample`: formal counterexample disproving the literal
    exponent-transposed display $R = X^r / (X + Y)^s$ in Theorem 1.
- [`MainTheorem.lean`](Papers/arxiv_2506_13071/MainTheorem.lean) (*Section 2: Theorem 1 & specializations*):
  - `binomialRatioFun_mean_eq`: centering identity
    $\frac{(np)^s}{(np + mp)^r} = \frac{n^s}{(n + m)^r} p^{s - r}$ for $p > 0$.
  - `tendstoInProb_scaled_remainder_i`, `tendstoInProb_scaled_remainder_ii_iii`: convergence in
    probability of the scaled quadratic remainder to $0$ in all three regimes.
  - `thm_main_linear_i`, `thm_main_linear_ii_iii`: Gaussian central limit theorems for the scaled
    first-order Taylor linearization.
  - `thm_main_case_i`, `thm_main_case_ii`, `thm_main_case_iii`, `thm_main`: main asymptotic
    normality theorems across Regimes (i), (ii), and (iii) along arbitrary countably generated
    filters.
  - `tendstoInDistribution_binomialRatio_congr_zero`: invariance under redefinition on
    $\{X + Y = 0\}$.
  - `thm_main_seq_i`, `thm_main_seq_ii`, `thm_main_seq_iii`, `thm_main_bivariate_i`,
    `thm_main_bivariate_ii`, `thm_main_bivariate_iii`: sequential (`atTop` on $\mathbb{N}$) and
    bivariate (`bivariateRatioFilter_*` on $\mathbb{N} \times \mathbb{N}$) specializations.
  - `thm_main_nonvacuity_witness`: explicit joint non-vacuity witness constructing independent
    product-space $\mathrm{Binomial}(n_k, 1/2)$ and $\mathrm{Binomial}(m_k, 1/2)$ sequences with
    $r = 3/2$, $s = 2$, $\alpha = 1$ and strictly positive limiting variances across all three
    regimes.
