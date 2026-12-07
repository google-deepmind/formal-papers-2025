# Formalization of *The sequence of partial sums of a unimodular power series is not ultraflat* (`arXiv:2504.19336v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The sequence of partial sums of a unimodular power series is not ultraflat*
- **Author(s)**: Tamás Erdélyi
- **Copyright**: Copyright © 2025 Tamás Erdélyi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.19336 (`arXiv:2504.19336v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Lean Code License**: Apache License 2.0 (`Apache-2.0`).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a complete formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Tamás Erdélyi's paper *"The sequence of partial sums of a unimodular power series is not ultraflat"* (`arXiv:2504.19336v1`).

Specifically, if $(a_j)_{j=0}^\infty$ is any sequence of complex numbers with $|a_j| = 1$ for every $j \ge 0$ and
$$P_n(z) = \sum_{j=0}^n a_j z^j, \qquad n = 0, 1, 2, \ldots,$$
then the sequence $(P_n)_{n=0}^\infty$ of Kahane unimodular polynomials is **not** ultraflat on the unit circle (answering a question raised by Zachary Chase).

Every mathematical step in the paper—including both equalities of **Lemma 2.2 (The Bernstein Factors)** for ultraflat sequences of Kahane polynomials—is proved from first principles under standard Lean axioms:

- **Kahane and Littlewood polynomial classes ($\mathcal{K}_n$, $\mathcal{L}_n$), Parseval's identity, and $\varepsilon$-/ultraflatness**: unit-circle extrema attainment on $[0, 2\pi]$, Parseval's identity $\int_0^{2\pi} |P_n(e^{it})|^2\,\mathrm{d}t = 2\pi(n + 1)$, the extremal sandwich $\min_{t \in [0, 2\pi]} |P_n(e^{it})| \le \sqrt{n + 1} \le \max_{t \in [0, 2\pi]} |P_n(e^{it})|$, impossibility of constant modulus $\sqrt{n + 1}$ for $n \ge 1$ (contrasted with $n = 0$), $\varepsilon$-flatness (Definition 1.2), $(\varepsilon_n)$-ultraflatness (Definition 1.3), and the conditional consequence for $\mathcal{L}_n$ under the Erdős–Newman ultraflatness conjecture.
- **Bernstein factors for ultraflat Kahane sequences (Lemma 2.2)**: proved in `PaperLib.Analysis.Polynomial.BernsteinFactors.{EntireLimit,EulerAsymptotics,Asymptotics}` via microscopic angular rescaling $g_k(\zeta) = P_{n_k}(e^{i(t_k + \zeta/n_k)}) / (u_k \|P_{n_k}\|_2)$, Bernstein–Walsh radial growth, Montel's normal-family selection theorem, the complex-analytic classification of unimodular entire functions of exponential type, iterated Euler-operator $\ell^2$ asymptotics, and Weierstrass polynomial approximation on $[0, 2]$, and exposed in `[0, 2\pi]` and little-$o$ forms in `Papers.arxiv_2504_19336.bernstein_factors_l2_rpow` and `Papers.arxiv_2504_19336.bernstein_factors_sup`.
- **Reciprocal polynomial sequence, Cesàro upper bound, and Theorem 2.1**: construction of $Q_0(z) = 1$ and $Q_{n+1}(z) = 1 + z^{n+1} P_n(1/z)$, proof that $(Q_n)$ inherits ultraflatness from $(P_n)$, the derivative identity $\sum_{k=0}^n P_k(z) = \sum_{k=0}^n (n + 1 - k) a_k z^k = z^n Q_{n+1}'(1/z)$ (equation (2.1)), the Cesàro upper bound $\bigl|\sum_{k=0}^n P_k(e^{it})\bigr| \le \frac{2}{3}(1 + \varepsilon_n^{**})(n + 2)^{3/2}$ with $\varepsilon_n^{**} \to 0$ (equation (2.2)), the lower bound $\bigl|\sum_{k=0}^n P_k(e^{it_n})\bigr| = |Q_{n+1}'(e^{-it_n})| \ge \frac{3}{4}(n + 2)^{3/2}$ for sufficiently large $n$ (equation (2.3)), and the resulting contradiction establishing **Theorem 2.1** (`Papers.arxiv_2504_19336.not_isUltraflatKahaneSeq_unimodularPartialSum` and `Papers.arxiv_2504_19336.not_isUltraflat_unimodularPartialSum`).

## Module Map

| Source Section / Item (`arXiv:2504.19336v1`) | Lean Module | Key Declarations in `Papers.arxiv_2504_19336` |
|:--- |:--- |:--- |
| Section 1: Parseval formula, $[0, 2\pi]$ extrema, Problem 1.1 & eq. (1.1) | `Papers/arxiv-2504.19336/Flatness.lean` | `integral_norm_eval_exp_sq_of_mem_kahanePolynomials`, `sInf_le_sqrt_and_sqrt_le_sSup_of_mem_kahanePolynomials`, `not_forall_norm_eval_exp_eq_sqrt_of_mem_kahanePolynomials`, `forall_norm_eval_exp_eq_sqrt_zero_of_mem_kahanePolynomials` |
| Section 1: Definitions 1.2–1.3 ($\varepsilon$-flat & ultraflat Kahane sequences) | `Papers/arxiv-2504.19336/Flatness.lean` | `IsEpsFlatKahane`, `IsEpsUltraflatKahaneSeq`, `IsUltraflatKahaneSeq`, `isUltraflatKahaneSeq_iff_isUltraflat`, `not_isUltraflatKahaneSeq_of_erdosNewmanUltraflatConjecture` |
| Section 2: Partial sums $P_n$, reciprocal $Q_n$, eq. (2.1) & Cesàro bound (2.2) | `Papers/arxiv-2504.19336/Flatness.lean` | `unimodularPartialSum`, `associatedReciprocalSeq`, `IsUltraflatKahaneSeq.associatedReciprocalSeq`, `sum_eval_unimodularPartialSum_eq_mul_derivative_associatedReciprocalSeq`, `cesaroFlatError`, `tendsto_cesaroFlatError_zero`, `norm_sum_eval_unimodularPartialSum_exp_le` |
| Section 2: Lemma 2.2 (The Bernstein Factors) | `Papers/arxiv-2504.19336/UltraflatPartialSums.lean` | `bernstein_factors_l2_rpow_tendsto`, `bernstein_factors_l2_rpow`, `bernstein_factors_sup_tendsto`, `bernstein_factors_sup` |
| Section 2: Lower bound (2.3) & Theorem 2.1 | `Papers/arxiv-2504.19336/UltraflatPartialSums.lean` | `exists_mem_Ico_three_quarters_le_norm_sum_eval_unimodularPartialSum`, `not_isUltraflatKahaneSeq_unimodularPartialSum`, `not_isUltraflat_unimodularPartialSum` |
| Top-level export | `Papers/arxiv-2504.19336.lean` | Re-exports `Flatness` and `UltraflatPartialSums` |

## Formalization Notes

There are no substantive mathematical divergences from `arXiv:2504.19336v1`. All definitions, intermediate estimates, Lemma 2.2 (Bernstein factors), and Theorem 2.1 are formalized directly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). In `IsEpsFlatKahane`, the parameter $\varepsilon$ is permitted to be $\ge 0$ (slightly generalizing $\varepsilon > 0$, with `IsEpsFlatKahane.nonneg` proving $0 \le \varepsilon$ automatically), while `IsEpsUltraflatKahaneSeq` and `IsUltraflatKahaneSeq` require strictly positive $\varepsilon_n \to 0$ matching Definition 1.3.
