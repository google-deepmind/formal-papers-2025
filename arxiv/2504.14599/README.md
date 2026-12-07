# Interpolated Multiple $t$-Values of General Level with Fixed Weight, Depth and Height

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Zhonghua Li and Zhenlu Wang, *Interpolated multiple $t$-values of general level with fixed weight, depth and height* (`arXiv:2504.14599`).

## Source & Attribution

- **Title**: *Interpolated multiple $t$-values of general level with fixed weight, depth and height*
- **Author(s)**: Zhonghua Li, Zhenlu Wang
- **Copyright**: Copyright © 2025 Zhonghua Li, Zhenlu Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.14599 (`arXiv:2504.14599v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Analytic convergence vs. formal power series**: Where the paper writes formal power series in variables $u, v, w$ (Theorems 2.1 and 2.3, Proposition 2.2, Corollaries 3.1–3.3, the fixed-first-entry ${}_{m+1}F_m(1)$ identity, and the all-twos generating function), the formalization establishes the identities as unconditionally convergent complex analytic series on explicit open polydisks (`‖u‖, ‖v‖, ‖w‖ < genRadius r`, `‖z‖ ≤ 1` in Theorem 2.3, `‖v‖ < genRadius r` in the fixed-first-entry identity, `‖w‖ < genRadius r ^ 2` in the all-twos generating function, and `‖u‖ < min (genRadius r / (2 * (1 + ‖1 - 2 * r‖))) (a / 2)` in Corollary 3.3). The coefficient-level algebraic identities (Corollary 3.4 and Example 3.5) hold for all parameter values in their full stated domains (`a ≥ 1`, `k ≥ 2`, `r : ℂ`).
- **Namespace**: All declarations live strictly inside `namespace Papers.arxiv_2504_14599` and build on canonical `Mathlib` and `PaperLib` carriers (`MultipleZeta.multipleZeta`, `MultipleZeta.multipleZetaStar`, `MultipleZeta.iteratedIntegral`, `Hypergeometric.generalized`, `Complex.Gamma`, `riemannZeta`).
- **Formalization notes**: One minor typographical slip in an intermediate display inside the proof of Corollary 3.3 (`main.tex`, line 372) is documented with a verified counterexample and sharp repair in [Formalization Notes](#formalization-notes). All numbered results (Theorem 2.1, Proposition 2.2, Theorem 2.3, Corollaries 3.1–3.4, and Example 3.5) hold verbatim.

## Module Map

| Module | Contents | Source (`main.tex`) |
| --- | --- | --- |
| `Papers/arxiv_2504_14599/Indices.lean` | Weight, depth, height, `IsIndex`, `IsAdmissible`, $I(k,n,s)$, $I_0(k,n,s)$, $I_0(k,n)$, Yamamoto merges, congruence order bijections | Sections 1–3 (lines 133–139, 191, 243, 360) |
| `Papers/arxiv_2504_14599/Defs.lean` | $t_{N,a}$, $t_{N,a}^\star$, $t_{N,a}^r$, $t$, $t^\star$, $\mathcal{L}_{N,a}$, $\mathcal{L}_{N,a}^r$, $X_0^r$, $X^r$, $\Phi^r$, $\Phi_0^r$, MZV/$\zeta$ bridges | Sections 1–2 (lines 154–264) |
| `Papers/arxiv_2504_14599/Convergence.lean` | Absolute convergence, $r = 1$ star specialization, power series on `‖z‖ ≤ 1`, analyticity, term-by-term derivatives, Vieta root bounds | Sections 1–2 |
| `Papers/arxiv_2504_14599/HypergeometricIdentities.lean` | PBM 7.4.4.28, Dixon ${}_3F_2(1)$ at $(1, 1/2, C)$, shifted Gamma log-$t$-value expansion, Legendre duplication | Section 3 (lines 335–395) |
| `Papers/arxiv_2504_14599/PolylogDeriv.lean` | Iterated integral representation of $\mathcal{L}_{N,a}^r(\mathbf{k}; z)$, derivative identities Eqs. (2.1)–(2.3) | Section 2 (lines 223–260) |
| `Papers/arxiv_2504_14599/DifferentialEquation.lean` | Coupled first-order ODEs for $\Phi^r$ and $\Phi_0^r$, Proposition 2.2 (Eq. (2.4)) | Section 2 (lines 265–277) |
| `Papers/arxiv_2504_14599/MainTheorems.lean` | Power-series recurrence, Theorem 2.3, Theorem 2.1, Thomae's ${}_3F_2(1)$ transformation, Remarks (i)–(iii) | Section 2 (lines 197–210, 280–312) |
| `Papers/arxiv_2504_14599/HeightApplications.lean` | Corollary 3.1, fixed-first-entry ${}_{m+1}F_m(1)$ identity, four-Gamma display, Corollary 3.2 (Eq. (3.2)), all-twos generating function | Sections 3.1–3.2 (lines 317–356) |
| `Papers/arxiv_2504_14599/WeightedSum.lean` | $I_0(k,n)$, repaired general-$N$ $uv = w^2$ identity, line-372 counterexample, Corollary 3.3 (Eq. (3.3)), Corollary 3.4, Example 3.5 ($k = 3, 4$) | Section 3.3 (lines 359–415) |
| `Papers/arxiv_2504_14599.lean` | Umbrella re-export module | All sections |

## Theorem Map

| Paper result | Lean declaration (`Papers.arxiv_2504_14599.*`) |
| --- | --- |
| Theorem 2.1 (`main.tex:197–203`) | `theorem_2_1` |
| Remark (i), $r = 0$ (`main.tex:207`) | `theorem_2_1_r_zero` |
| Remark (ii), $r = 1$ (`main.tex:208`) | `theorem_2_1_r_one` |
| Remark (iii), $N = a = 1$ (`main.tex:209`) | `theorem_2_1_level_one` |
| Eq. (2.1) (`main.tex:235–241`) | `hasDerivAt_interpolatedMultipleTLog_head_gt_one`, `hasDerivAt_interpolatedMultipleTLog_head_one_cons`, `hasDerivAt_interpolatedMultipleTLog_singleton_one` |
| Eq. (2.2) (`main.tex:252–255`) | `hasDerivAt_sumInterpolatedTLog₀` |
| Eq. (2.3) (`main.tex:257–259`) | `hasDerivAt_sumInterpolatedTLog_sub_sumInterpolatedTLog₀` |
| Proposition 2.2 / Eq. (2.4) (`main.tex:271–277`) | `proposition_2_2` |
| Theorem 2.3 (`main.tex:280–286`) | `theorem_2_3` |
| Corollary 3.1 (`main.tex:320–325`) | `corollary_3_1` |
| Fixed first-entry ${}_{m+1}F_m$ (`main.tex:328–330`) | `sum_fixed_first_entry_eq_hypergeometric` |
| Eq. (3.1) / PBM 7.4.4.28 (`main.tex:335–337`) | `hypergeometric_3F2_one_pbm_7_4_4_28` |
| Intermediate four-Gamma display (`main.tex:340–341`) | `maximal_height_hypergeometric_eq_gamma_ratio` |
| Corollary 3.2 / Eq. (3.2) (`main.tex:345–351`) | `corollary_3_2` |
| All-twos generating function (`main.tex:355`) | `all_twos_generating_function` |
| Repaired $uv = w^2$ display (`main.tex:372`) | `weighted_sum_uv_eq_w_sq` (counterexample to literal typo: `counterexample_main_tex_372`) |
| Corollary 3.3 / Eq. (3.3) (`main.tex:362–368`) | `corollary_3_3` |
| Corollary 3.4 (`main.tex:399–405`) | `corollary_3_4` |
| Example 3.5, $k = 3, 4$ (`main.tex:407–415`) | `example_3_5_k3`, `example_3_5_k4` |

## Formalization Notes

Source: Zhonghua Li, Zhenlu Wang, *Interpolated multiple $t$-values of general level with fixed weight, depth and height* (`arXiv:2504.14599`, `main.tex`).

### 1. Typographical Level Mismatch in the Intermediate $uv = w^2$ Display (Proof of Corollary 3.3)

- **Location**: `main.tex`, line 372 (proof of Corollary 3.3, Section 3.3).
- **Published statement**: Setting $uv = w^2$ in Theorem 2.1, the paper displays
  $$\sum_{k > n \ge 1} \left(\sum_{\mathbf{k} \in I_0(k, n)} t_{2a, a}^r(\mathbf{k})\right) u^{k - n - 1} v^{n - 1}
    = \frac{1}{a(a - u - vr)} {}_3F_2\left(\begin{matrix} \frac{a - u + v(1 - r)}{N}, \frac{a}{N}, 1 \\ \frac{a - u - vr}{N} + 1, \frac{a}{N} + 1 \end{matrix}; 1\right),$$
  before the next sentence states "We discuss the special case of $N = 2a$."
- **Mathematical issue**: As literally printed, the left-hand side already fixes the level to $2a$ ($t_{2a, a}^r(\mathbf{k})$) while the right-hand side still depends on the general level $N \ge a$. When $N \ne 2a$, the two sides are unequal.
- **Verified counterexample**: Take $N = 1$, $a = 1$, $r = 0$, $u = 0$, $v = 0$ (which satisfies all standing assumptions $1 \le a \le N$). Only $(k, n) = (2, 1)$ contributes on the left-hand side, giving $t_{2, 1}(2) = \pi^2 / 8$, whereas the right-hand side evaluates to ${}_3F_2(1, 1, 1; 2, 2; 1) = \sum_{q=0}^\infty \frac{1}{(q + 1)^2} = \zeta(2) = \pi^2 / 6 \ne \pi^2 / 8$. Formalized as `Papers.arxiv_2504_14599.counterexample_main_tex_372` in `Papers/arxiv_2504_14599/WeightedSum.lean`.
- **Sharp repair**: Replace $t_{2a, a}^r(\mathbf{k})$ by $t_{N, a}^r(\mathbf{k})$ on the left-hand side for general $1 \le a \le N$. Formalized as `Papers.arxiv_2504_14599.weighted_sum_uv_eq_w_sq` in `Papers/arxiv_2504_14599/WeightedSum.lean`. Specializing $N = 2a$ then yields the next display (line 376) and Corollary 3.3 verbatim, so no numbered theorem, proposition, corollary, or example is affected.
