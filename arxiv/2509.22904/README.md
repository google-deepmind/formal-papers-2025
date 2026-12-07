# General Integral-Identities Involving Legendre Polynomials and Their Derivatives

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, derivations, and closed-form integral
identities of Yannick Wunderlich, Kyungseon Joo, and Victor I. Mokeev, *"General
integral-identities involving Legendre polynomials and their derivatives"* (`arXiv:2509.22904v1`).

## Source & Attribution

- **Title**: *General integral-identities involving Legendre polynomials and their derivatives*
- **Author(s)**: Yannick Wunderlich, Kyungseon Joo, Victor I. Mokeev
- **Copyright**: Copyright © 2025 Yannick Wunderlich, Kyungseon Joo, Victor I. Mokeev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.22904 (`arXiv:2509.22904v1`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical statements and proofs in Sections 2–6 and Appendices A–B of `arXiv:2509.22904v1`
are formalized inside `namespace Papers.arxiv_2509_22904` on top of
`Polynomial.legendre : ℕ → ℝ[X]`, `Polynomial.derivative`, `intervalIntegral`, `Complex.Gamma`, and
`Nat.doubleFactorial`.

## Module Overview

- **[`Papers/arxiv_2509_22904.lean`](Papers/arxiv_2509_22904/)**: Root module re-exporting all
  formalized declarations.
- **[`Basic.lean`](Papers/arxiv_2509_22904/Basic.lean)** (Sections 2–4, 6, Appendix A preliminaries):
  - Right-continuous Heaviside step function `heaviside` ($\theta(x) = 1$ for $x > 0$ and $0$ for
    $x \le 0$) and parity-filter simplifications (`1 - (-1)^m`).
  - Derivative recurrence $P_{n+1}'(X) = (n + 1) P_n(X) + X P_n'(X)$ and Bonnet's three-term
    recurrence $(n + 2) P_{n+2}(X) = (2n + 3) X P_{n+1}(X) - (n + 1) P_n(X)$.
  - Reflection parity $P_n^{(k)}(-x) = (-1)^{n + k} P_n^{(k)}(x)$, low-order boundary evaluations
    at $x = \pm 1$, parity vanishing on $[-1, 1]$ when $n + m + q + k$ is odd, Legendre
    re-expansion vanishing when $m - (k - 1) \le n$, and single-step and $q$-fold integration by
    parts on $[-1, 1]$.
- **[`BoundaryValues.lean`](Papers/arxiv_2509_22904/BoundaryValues.lean)** (Appendices A and B):
  - **Appendix A**: Iterated derivative recurrence
    $P_n^{(k)}(X) = (n + k - 1) P_{n-1}^{(k-1)}(X) + X P_{n-1}^{(k)}(X)$, right-endpoint recurrence
    $P_n^{(k)}(1) = P_{n-1}^{(k)}(1) + (n + k - 1) P_{n-1}^{(k-1)}(1)$, triangular uniqueness, and
    the closed-form evaluation $P_n^{(k)}(1) = \frac{(n + k)!}{2^k k! (n - k)!}$ ($0 \le k \le n$),
    together with its unconditional binomial form for all $n, k \in \mathbb{N}$.
  - **Appendix B**: Identification $C_n^{1/2} = P_n$, the Legendre generating function
    $\sum_{n=0}^\infty P_n(x) t^n = (1 - 2xt + t^2)^{-1/2}$ for $x \in [-1, 1]$ and $|t| < 1$,
    $k$-fold $x$-differentiation of the generating kernel, Taylor expansion of $(1 - t)^{-(2k+1)}$,
    the double-factorial identity $(2k)! = 2^k k! (2k - 1)!!$, and an independent generating-function
    proof of $P_n^{(k)}(1)$.
- **[`LowOrderOverlaps.lean`](Papers/arxiv_2509_22904/LowOrderOverlaps.lean)** (Sections 2, 3, and 5):
  - **Section 2**: Piecewise and Heaviside closed forms for $\int_{-1}^1 P_n(x) P_m'(x)\,dx$.
  - **Section 3**: Piecewise and Heaviside closed forms for $\int_{-1}^1 P_n(x) P_m''(x)\,dx$.
  - **Section 5**: Closed-form Heaviside and piecewise evaluations of
    $\int_{-1}^1 P_n'(x) P_m'(x)\,dx$.
- **[`GeneralOverlaps.lean`](Papers/arxiv_2509_22904/GeneralOverlaps.lean)** (Sections 4 and 6):
  - **Section 4**: General closed-form evaluation of $\int_{-1}^1 P_n(x) P_m^{(k)}(x)\,dx$ for
    $k \ge 1$, specializations to $k = 1$ and $k = 2$, and the complex $\Gamma$-function
    representation.
  - **Section 6**: General closed-form evaluation of $\int_{-1}^1 P_n^{(q)}(x) P_m^{(k)}(x)\,dx$
    for $q + k \ge 1$, reductions to $q = 0$, $(q, k) = (1, 1)$, and $(q, k) = (10, 3)$, and the
    exact evaluations at $(n, m) = (10, 3)$ ($19\,641\,872\,250$), $(10, 5)$ ($137\,493\,105\,750$),
    and $(11, 4)$ ($962\,451\,740\,250$).
