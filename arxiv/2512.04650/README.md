# Weierstrass Functions and a Generalization of the Additive-Multiplicative Weierstrass Inequality

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Halina Wiśniewska, *Weierstrass functions and a generalization of the
additive-multiplicative Weierstrass inequality* (`arXiv:2512.04650v1`).

## Source & Attribution

- **Title**: Weierstrass functions and a generalization of the additive-multiplicative Weierstrass inequality
- **Author**: Halina Wiśniewska (Institute of Mathematics, Kazimierz Wielki University, Bydgoszcz, Poland)
- **Copyright**: Copyright © 2025 Halina Wiśniewska (retained under the Creative Commons license below)
- **Source**: [arXiv:2512.04650](https://arxiv.org/abs/2512.04650) (`arXiv:2512.04650v1`, math.CA, 2025-12-04; staged at `WeierstrassaInequality.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this formalization are provided as-is without warranties of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2512_04650.lean`, `Papers/arxiv_2512_04650/*.lean`, and `README.md`) is an AI-generated adaptation translating and verifying the definitions, theorems, examples, and proofs of the preprint in Lean 4, including repaired hypotheses and formal counterexamples noted under `## Formalization Notes`. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

- Verified in Lean 4 (`v4.36.0`) using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero megatheorem or custom axioms.
- Every cited external analytical prerequisite from Finol–Wójtowicz (2000) and Pierpont (1914) is proved directly from `Mathlib`, `TauCeti`, and `PaperLib` (including submultiplicativity of $(4/\pi)\arctan x$, $\sin(ax)/\sin a$, $\cos x / \cos 1$, $\log_2(1 + x)$, and $\Gamma(ax)/\Gamma(a)$ for $a \in (0, \xi]$, existence and uniqueness of the Gamma minimizer $x_{\min}$ (`PaperLib.Analysis.SpecialFunctions.GammaQuadrant.DigammaQuadrant`) and the Finol–Wójtowicz threshold $\xi$, and $C^2$ log-convexity via `PaperLib.Analysis.Convex.LogConcave`).
- Three mathematical statement discrepancies in `arXiv:2512.04650v1` (strictness endpoints at $1$ in Theorem 2 and Theorem 3(i); unguarded positivity and monotonicity hypotheses in Corollary 2 and Remark 2; and unnormalized $\sin(\pi x / 4)$ in Example 2) are formally refuted on genuine real carriers and proved in sharp repaired form; see `## Formalization Notes` below.
- Routine formalization notes: Corollary 1's factored second-derivative expression $G_f(x) = f'(x)(1/x + f''(x)/f'(x))$ is formalized both in division-free form ($f'(x)/x + f''(x)$) and in exact factored form without nonvanishing assumptions (`Papers.arxiv_2512_04650.isLeftWeierstrass_of_weierstrassSecondOp_nonneg`, `Papers.arxiv_2512_04650.isRightWeierstrass_of_weierstrassSecondOp_nonpos`); Corollary 6's left-hand argument printed as `xy/a` (with unbound `x, y`) is formalized with the intended substitution `uv/a` matching $u = ax, v = ay$.

## Formalization Notes

1. **Strictness conditions at $x = 1$ or $y = 1$ (Theorem 2, `WeierstrassaInequality.tex:161`, and Theorem 3(i), `WeierstrassaInequality.tex:308`, `arXiv:2512.04650v1`)**:
   - Because every Weierstrass function satisfies $f(1) = 1$, whenever $x = 1$ or $y = 1$ we have $f(xy) = f(x) + f(y) - 1$ with equality, regardless of whether $H_f$ is strictly increasing and regardless of whether $x \neq y$. Conversely, when $H_f$ is strictly increasing (or strictly decreasing in the $r$-Weierstrass case), strict inequality holds whenever $x \neq 1$ and $y \neq 1$, including on the diagonal $x = y \neq 1$.
   - Counterexamples (`Errata.lean` / `LogFunction.lean`):
     - `Papers.arxiv_2512_04650.not_strict_isLeftWeierstrass_id_of_strictMonoOn`: for $f(x) = x$ on $(0, 1]$, $H_f(x) = x$ is strictly increasing on $(0, 1]$, yet equality holds at $x = 1, y = 1/2$.
     - `Papers.arxiv_2512_04650.not_strict_isRightWeierstrass_two_sub_inv_of_strictAntiOn`: for $f(x) = 2 - x^{-1}$ on $[1, \infty)$, $H_f(x) = x^{-1}$ is strictly decreasing on $[1, \infty)$, yet equality holds at $x = 1, y = 2$.
     - `Papers.arxiv_2512_04650.not_strict_isLeftWeierstrass_logTwoAddOne_at_one` and `Papers.arxiv_2512_04650.not_strict_isLeftWeierstrass_logTwoAddOne_of_ne`: on $(0, 1]$ at $x = 1, y = 1/2$ (and on $[1, \infty)$ at $x = 1, y = 2$), $x \neq y$ holds yet $L(xy) = L(x) + L(y) - 1$.
     - `Papers.arxiv_2512_04650.strict_isLeftWeierstrass_logTwoAddOne_at_half`: at $x = y = 1/2$, strict inequality holds even though $x = y$.
   - Repaired statements (`Criteria.lean` / `LogFunction.lean`): `Papers.arxiv_2512_04650.strict_isLeftWeierstrass_of_strictMonoOn_weierstrassDerivOp`, `Papers.arxiv_2512_04650.strict_isRightWeierstrass_of_strictAntiOn_weierstrassDerivOp`, and `Papers.arxiv_2512_04650.strict_isLeftWeierstrass_logTwoAddOne`, each assuming $x \neq 1$ and $y \neq 1$.

2. **Product and power closure hypotheses (Corollary 2, `WeierstrassaInequality.tex:216-227`, and Remark 2, `WeierstrassaInequality.tex:230-232`, `arXiv:2512.04650v1`)**:
   - The stated hypotheses of Corollary 2 and Remark 2 do not include strict positivity of $f_1, \dots, f_k$ (and $f$) on $J$ (required by Definition 1) or a shared monotonicity direction: for $f_1(x) = f_2(x) = 2x - 1$ on $J = (0, 1]$, each factor is $C^1$, normalized at $1$, submultiplicative on $(0, 1]$, and has increasing $H_{f_j}(x) = 2x$, yet $(f_1 f_2)(1/2) = 0$ and $f_1 f_2$ fails submultiplicativity at $x = 1/2, y = 1/4$.
   - Even when every factor $f_j$ is strictly positive on $J$, $H_{f_1 f_2} = H_{f_1} f_2 + f_1 H_{f_2}$ (`WeierstrassaInequality.tex:225`) need not be non-decreasing—nor need $f_1 f_2$ be left-Weierstrass—when one factor is increasing and the other is decreasing.
   - Counterexamples (`Errata.lean`): `Papers.arxiv_2512_04650.not_isWeierstrassFun_mul_without_pos`, `Papers.arxiv_2512_04650.not_product_closure_without_pos`, `Papers.arxiv_2512_04650.not_isLeftWeierstrass_mul_positive_Ioc` ($f_1(x) = 2x/(x+1)$ and $f_2(x) = x^{-1}$ on $(0, 1]$), `Papers.arxiv_2512_04650.not_isLeftWeierstrass_mul_positive_Ici` ($g_1(x) = 1 + \ln x$ and $g_2(x) = x^{-1}$ on $[1, \infty)$), and `Papers.arxiv_2512_04650.not_product_closure_of_positive_weierstrassFun`.
   - Repaired statements (`ClosureCriteria.lean`): `Papers.arxiv_2512_04650.isWeierstrassFun_finset_prod_of_monotoneOn`, `Papers.arxiv_2512_04650.isWeierstrassFun_finset_prod_of_antitoneOn`, `Papers.arxiv_2512_04650.isWeierstrassFun_mul_of_monotoneOn`, `Papers.arxiv_2512_04650.isWeierstrassFun_mul_of_antitoneOn` (assuming positivity on $J$ and a common monotonicity direction), and `Papers.arxiv_2512_04650.isWeierstrassFun_pow` (assuming positivity on $J$).

3. **Normalization of the sine example (Example 2, `WeierstrassaInequality.tex:275-280`, `arXiv:2512.04650v1`)**:
   - Example 2 takes $f(x) = \sin(\pi x / 4)$ on $J = (0, 1]$ and writes $f(1) = 1$, submultiplicativity, $\Psi(x) = (4/\pi)\arcsin x$, and $x + y - 1 \le \sin(\frac{4}{\pi}\arcsin x \cdot \arcsin y) \le xy$. However, $\sin(\pi/4) = \sqrt{2}/2 \neq 1$, $\sin(\pi x / 4)$ is not submultiplicative on $(0, 1]$ (at $x = y = 1$, $\sqrt{2}/2 > 1/2$), the lower bound fails at $x = y = 1$ ($1 > \sin\pi = 0$), and the upper bound fails at $x = 1/2, y = 1$ ($\sin(\pi/3) = \sqrt{3}/2 > 1/2$). Replacing $\pi/4$ by $\pi/2$ satisfies $f(1) = 1$ and submultiplicativity on $(0, 1]$, yet $H_f$ is not increasing and $\sin(\pi x / 2)$ fails the left-Weierstrass inequality at $x = 1/2, y = 2/3$.
   - Counterexamples (`Errata.lean` / `Examples.lean`): `Papers.arxiv_2512_04650.sin_pi_div_four_ne_one`, `Papers.arxiv_2512_04650.not_prz2_displayed_lhs_at_one_one`, `Papers.arxiv_2512_04650.not_prz2_displayed_rhs_at_half_one`, `Papers.arxiv_2512_04650.not_isLeftWeierstrass_sin_pi_div_two`, `Papers.arxiv_2512_04650.not_isSubmultiplicativeOn_sin_pi_div_four_mul`, `Papers.arxiv_2512_04650.not_isWeierstrassFun_sin_pi_div_four_mul`, and `Papers.arxiv_2512_04650.not_sin_arcsin_mul_arcsin_unnormalized_ineq`.
   - Repaired statements (`Examples.lean`): `Papers.arxiv_2512_04650.isWeierstrassFun_sqrtTwoMulSinPiDivFour` (generalized by `Papers.arxiv_2512_04650.isWeierstrassFun_sinMulDivSin` for $f_a(x) = \sin(ax)/\sin a$, $a \in (0, \pi/4]$), `Papers.arxiv_2512_04650.sin_arcsin_mul_arcsin_repaired_ineq`, and `Papers.arxiv_2512_04650.sqrtTwoMulSinPiDivFourEquiv` for $g(x) = \sqrt{2}\sin(\pi x / 4)$ and $\Psi(x) = (4/\pi)\arcsin(x/\sqrt{2})$.

4. **Typographical variable substitution in Corollary 6 (`WeierstrassaInequality.tex:443`, `arXiv:2512.04650v1`)**:
   - Following $u = ax, v = ay$ (`WeierstrassaInequality.tex:437`), Corollary 6 prints $\Gamma(\frac{xy}{a}) \ge \Gamma(u) + \Gamma(v) - \Gamma(a)$ with unbound $x, y$; `Papers.arxiv_2512_04650.gamma_mul_div_ge` (`GammaFunction.lean`) uses the intended argument `u * v / a` for $a \in (0, x_1]$ and $u, v \in (0, a]$.

## Module Structure

- [`Papers/arxiv_2512_04650.lean`](Papers/arxiv_2512_04650/): Umbrella module re-exporting all paper modules.
- [`Defs.lean`](Papers/arxiv_2512_04650/Defs.lean): Section 1 — admissible intervals $J \in \{(0, 1], [1, \infty)\}$, classical Weierstrass product inequalities (2)–(5), `IsSubmultiplicativeOn`, `IsLeftWeierstrass`, `IsRightWeierstrass`, `IsWeierstrassFun`, $n$-ary equivalences, Remark 1, and Theorem 1.
- [`Criteria.lean`](Papers/arxiv_2512_04650/Criteria.lean): Section 2 (first- and second-order criteria) — differential operators `weierstrassDerivOp` ($H_f$), `weierstrassSecondOp` ($G_f$), and `submultLogOp` ($K_f$), Theorem 2, logarithmic-derivative submultiplicativity criterion, and Corollary 1.
- [`ClosureCriteria.lean`](Papers/arxiv_2512_04650/ClosureCriteria.lean): Section 2 (closure properties) — repaired Corollary 2, repaired Remark 2, Corollary 3, Corollary 4, and unconditional non-degenerate witnesses.
- [`Examples.lean`](Papers/arxiv_2512_04650/Examples.lean): Section 3 — Example 1 ($(4/\pi)\arctan x$), repaired Example 2 ($\sqrt{2}\sin(\pi x / 4)$ and $\sin(ax)/\sin a$), and Example 3 ($\cos x / \cos 1$ answering `(Q3)` negatively).
- [`LogFunction.lean`](Papers/arxiv_2512_04650/LogFunction.lean): Section 4 — equation (18) (submultiplicativity of $\log_2(1 + x)$ on $(0, 1]$ and $[1, \infty)$ separately, failing on $(0, \infty)$), Theorem 3 (including inequality (19)), and Remark 3.
- [`GammaFunction.lean`](Papers/arxiv_2512_04650/GammaFunction.lean): Section 5 — rescaled Gamma $\Gamma_{\{a\}}(x) = \Gamma(ax)/\Gamma(a)$, unique minimizer $x_{\min}$ of $\Gamma$ on $(0, \infty)$ and $x_1 = x_{\min} - 1$, Finol–Wójtowicz threshold $\xi < x_1$, Lemma 1, equation (21) (`Convex.LogConvexOn`), Lemma 2, Theorem 4, and Corollaries 5–6 (including inequality (25)).
- [`Errata.lean`](Papers/arxiv_2512_04650/Errata.lean): Compiling counterexamples on $(0, 1]$ and $[1, \infty)$ for the items documented in `## Formalization Notes`.
