# A Complete Asymptotic Expansion for the Semi-Exponential Post--Widder Operators (`arXiv:2509.12270`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Ulrich Abel, Octavian Agratini, and Radu Păltănea, *"A complete asymptotic expansion for the semi-exponential Post-Widder operators"*, `arXiv:2509.12270` (`semi-exp-type-PW-V12-arXiv.tex`).

### 1. Equation (8) (`\label{associated Stirling number-GF}`, line 330): Signed vs. Unsigned Bivariate Generating Function

- **Source statement**: Section 2 introduces the nonnegative $2$-associated Stirling numbers of the first kind $s_2(\ell, \ell - m)$ via Equation (7) (`\label{associated Stirling numbers of the first kind}`, lines 314--324),
  $$\left[\begin{matrix} r \\ r - m \end{matrix}\right] = \sum_{\ell = m}^{2m} s_2(\ell, \ell - m) \binom{r}{\ell} \qquad (0 \le m \le r)$$
  (for example, $s_2(2, 1) = 1$, $s_2(3, 1) = 2$, $s_2(4, 2) = 3$), and then writes in Equation (8) (`\label{associated Stirling number-GF}`, line 330):
  $$\sum_{i, j = 0}^{\infty} s_2(i, j) \frac{t^i}{i!} u^j = e^{-t u} (1 + t)^u.$$
- **Note**: Because $\ln(1 + t) - t = -\frac{t^2}{2} + \frac{t^3}{3} - \frac{t^4}{4} + \cdots$ has alternating coefficients, the closed form $e^{-t u}(1 + t)^u = \exp(u(\ln(1 + t) - t))$ is the bivariate generating function of the signed numbers $(-1)^{i + j} s_2(i, j)$ (matching L. Comtet, *Advanced Combinatorics*, 1974, p. 295, Ex. \*20, where Stirling numbers of the first kind are signed). For the unsigned numbers $s_2(i, j) \ge 0$ defined by Equation (7) and used in Equation (9), Theorem 1, Corollary 2, and Lemma 5, the bivariate generating function on $|t| < 1$ is instead
  $$\sum_{i, j = 0}^{\infty} s_2(i, j) \frac{t^i}{i!} u^j = e^{-t u} (1 - t)^{-u} = \exp\!\bigl(u(-\ln(1 - t) - t)\bigr).$$
  Equation (8) is cited only as background exposition and is not used in the paper's proofs, so all main formulas (`coeffA`, `coeffC`, Theorem 1, Corollary 2, and Lemma 5) hold as printed with the unsigned numbers $s_2(i, j)$.
- **Formalized theorems & witness**:
  - `Papers.arxiv_2509_12270.signed_vs_unsigned_assoc_stirling_gf` (`Moments.lean`) proves both double generating-function identities for $|t| < 1$ and $u \in \mathbb{R}$.
  - `Papers.arxiv_2509_12270.associatedStirling_gf_discrepancy_at_half` (`AsymptoticExpansion.lean`) evaluates both at $(t, u) = (1/2, 1)$ ($|t| < 1$), showing that the unsigned series sums to $2 e^{-1/2} > 1$ whereas $e^{-1/2}(1 + 1/2)^1 = \frac{3}{2} e^{-1/2} < 1$.

## Source & Attribution

- **Title**: *A complete asymptotic expansion for the semi-exponential Post-Widder operators*
- **Author(s)**: Ulrich Abel, Octavian Agratini, Radu Paltanea
- **Copyright**: Copyright © 2025 Ulrich Abel, Octavian Agratini, Radu Paltanea (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.12270 (`arXiv:2509.12270v1`); arXiv math.CA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, and corollaries of the compiled source (`semi-exp-type-PW-V12-arXiv.tex`, `arXiv:2509.12270`) are formalized in Lean 4 inside `namespace Papers.arxiv_2509_12270` and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorem axioms and no conditional conjecture hypotheses.

## Mathematical Overview

For $\beta \ge 0$, $n \in \mathbb{N} = \{1, 2, \dots\}$, and $x > 0$, the semi-exponential Post--Widder operators act on locally integrable functions $f \in E[0, \infty) = \bigcup_{A > 0} E_A[0, \infty)$ of exponential growth on $[0, \infty)$ (for $n > A x$, extended by $(P_n^\beta f)(0) = f(0)$) via

$$(P_n^\beta f)(x) = e^{-\beta x} \sum_{\nu=0}^{\infty} \frac{(\beta x)^\nu}{\nu! \, \Gamma(n + \nu)} \int_0^\infty t^{n - 1 + \nu} e^{-t} f\!\left(\frac{x t}{n}\right) dt = \int_0^\infty W_\beta(n, x, t) f(t)\, dt.$$

The formalization establishes:

1. **Analytic properties and special-function representations** (`Defs.lean`, `AnalyticProps.lean`): the $\mathbb{R}$-submodules $E_A[0, \infty)$ and $E[0, \infty)$, integrability and series summability for $n > A x$, equivalence of the rescaled series, unrescaled series, and integral kernel representations, linearity, positivity, monotonicity, the Cauchy--Schwarz inequality, the classical Post--Widder ($\beta = 0$) integral representation, kernel representations via the modified Bessel function $I_{n-1}$ and the regularized hypergeometric function ${}_0\tilde{F}_1(; n; \cdot)$, the first-order differential equations for $W_\beta$ and $P_n^\beta$, and the monomial moment recurrence.
2. **Exact moments and central moments** (`Moments.lean`): the generalized binomial reflection-convolution identity, signed and unsigned Stirling and $2$-associated Stirling identities, closed-form polynomial expressions in $1/n$ for all raw moments $(P_n^\beta e_r)(x)$ and all central moments $(P_n^\beta \psi_x^s)(x)$, the central-moment asymptotic decay $(P_n^\beta \psi_x^s)(x) = O(n^{-\lfloor (s+1)/2 \rfloor})$, and explicit expanded formulas for $s = 0, 1, 2, 3, 4$ and $c_k^\beta(f, x)$ ($k = 1, 2, 3, 4$).
3. **Complete asymptotic expansion** (`AsymptoticExpansion.lean`): the exact value and limit $(P_n^\beta \exp_A)(x) \to e^{A x}$, the $O(n^{-m})$ localization theorem on $E_A[0, \infty)$, the complete pointwise asymptotic expansion of order $q \ge 1$ for $f \in E[0, \infty)$ admitting $f^{(2q)}(x)$ (via Sikkema's general asymptotic theorem on positive linear operators and Peano Taylor remainders), the companion order-$0$ continuity limit, the Voronovskaja-type limit formula, and the $\beta = 0$ specialization recovering the classical Post--Widder asymptotic expansion.

## Module & Declaration Map

| File | Key Declarations | Mathematical Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2509_12270/Defs.lean` | `expGrowthSubmodule`, `expGrowthSpace`, `monom`, `psi`, `expFn`, `semiExpKernel`, `semiExpPW`, `coeffA`, `coeffC`, `coeffC_one`..`coeffC_four`, `coeffA_zero_right` | Spaces $E_A[0, \infty)$ and $E[0, \infty)$, kernel $W_\beta$, operators $P_n^\beta$, coefficients $a(k, s, j)$ and $c_k^\beta(f, x)$ |
| `Papers/arxiv_2509_12270/AnalyticProps.lean` | `semiExpPW_eq_usual`, `semiExpPW_eq_integral_kernel`, `semiExpPW_zero_beta`, `semiExpKernel_eq_besselI`, `semiExpPW_eq_postWidder_hypergeom`, `semiExpKernel_hasDerivAt`, `semiExpPW_hasDerivAt`, `semiExpPW_monom_recurrence` | Convergence, linearity, positivity, classical $\beta = 0$ integral, Bessel/${}_0F_1$ identities, kernel and operator ODEs, moment recurrence |
| `Papers/arxiv_2509_12270/Moments.lean` | `binomial_reflection_convolution`, `stirlingFirst_sub_eq_sum_assoc2`, `semiExpPW_monom`, `semiExpPW_psi_pow`, `semiExpPW_psi_pow_isBigO`, `semiExpPW_psi_pow_one`..`semiExpPW_psi_pow_four` | Combinatorial identities, exact raw moments $P_n^\beta e_r$, exact central moments $P_n^\beta \psi_x^s$, and $O(n^{-\lfloor (s+1)/2 \rfloor})$ bounds |
| `Papers/arxiv_2509_12270/AsymptoticExpansion.lean` | `semiExpPW_expFn`, `tendsto_semiExpPW_expFn`, `semiExpPW_localization`, `semiExpPW_asymptotic_expansion`, `semiExpPW_asymptotic_expansion_zero`, `semiExpPW_voronovskaja`, `postWidder_asymptotic_expansion`, `exists_semiExpPW_expansion_witness` | Exponential limit, $O(n^{-m})$ localization, main asymptotic expansion, Voronovskaja limit, classical Post--Widder corollary, and non-vacuity witness |
| `Papers/arxiv_2509_12270.lean` | Root import module | Exports the complete formalization under `namespace Papers.arxiv_2509_12270` |
