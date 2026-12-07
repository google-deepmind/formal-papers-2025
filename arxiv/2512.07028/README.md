# Some inequalities for Gurland's ratio of the gamma functions (`arXiv:2512.07028`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Halina Wiśniewska's paper *"Some inequalities for Gurland's ratio of the gamma functions"* (`arXiv:2512.07028`, submitted 2025-12-07). All definitions, main theorems, corollaries, intermediate identities, and proofs from Sections 1–3 are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with two diagonal ($x = y > 0$) strictness/open-interval boundary statements (Section 1 at `Inequalities_for_Gurlands_ratio.tex:58` and Corollary 3 `\ref{wn3}` at `Inequalities_for_Gurlands_ratio.tex:131`) refuted at $x = y = 1$ in `Errata.lean` and formalized in their sharp non-strict/closed-interval ($x, y > 0$) and strict/open-interval ($x \neq y$) forms (see `## Formalization Notes`).

## Source & Attribution

- **Title**: *Some inequalities for Gurland's ratio of the gamma functions*
- **Author(s)**: Halina Wiśniewska
- **Copyright**: Copyright © 2025 Halina Wiśniewska (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.07028 (`arXiv:2512.07028v1`, submitted 2025-12-07); arXiv math.CA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The paper studies Gurland's classical ratio of Euler gamma functions
$$\mathcal{G}(x, y) = \frac{\Gamma(x)\Gamma(y)}{\Gamma^2\left(\frac{x+y}{2}\right)}, \qquad x, y > 0,$$
and its shifted modification
$$\mathcal{G}_\star(x, y) = \frac{\Gamma(1+x)\Gamma(1+y)}{\Gamma^2\left(1 + \frac{x+y}{2}\right)} = \frac{4xy}{(x+y)^2}\mathcal{G}(x, y).$$
Starting from the real Weierstrass infinite product for $\Gamma(1 + x)$ and $\Gamma(x)$, the formalization establishes:

1. **Infinite product and logarithmic series** (`Product.lean`):
   $$\mathcal{G}_\star(x, y) = \prod_{n=1}^\infty G_n(x, y), \qquad \ln \mathcal{G}_\star(x, y) = \sum_{n=1}^\infty \ln G_n(x, y), \qquad G_n(x, y) = \frac{\left(1 + \frac{x+y}{2n}\right)^2}{\left(1 + \frac{x}{n}\right)\left(1 + \frac{y}{n}\right)},$$
   together with $\mathcal{G}_\star(x, y) \ge 1$ and $\mathcal{G}(x, y) \ge 1$ for all $x, y > 0$ (and strict inequalities $> 1$ whenever $x \neq y$).
2. **Finite Hurwitz-zeta expansion (Theorem 1, `\ref{tw-zmi}`)** (`Expansion.lean`):
   for all $x, y > 0$ and integers $m \ge 2$,
   $$\ln \mathcal{G}_\star(x, y) = \sum_{k=1}^{m-1} \frac{1}{k}\left(\frac{x-y}{2}\right)^{2k} \zeta\left(2k, 1 + \frac{x+y}{2}\right) + R_m(x, y)$$
   with $0 \le R_m(x, y) \le \varepsilon_m(x, y) = \frac{1}{m}\left(\frac{x-y}{2}\right)^{2m} \sum_{n=1}^\infty \frac{1}{(n+x)^m(n+y)^m}$, as well as the resulting exponential representation for $\mathcal{G}(x, y)$.
3. **Uniform remainder bound and convergence (Corollary 1, `\ref{wn1}`)** (`Expansion.lean`):
   for all $x, y > 0$ and $m \ge 2$,
   $$0 \le \ln \mathcal{G}_\star(x, y) - S_m(x, y) \le V_m(x, y) = \frac{1}{m}\left(\frac{|x-y|}{2(1+\sqrt{xy})}\right)^{2m}\left(1 + \frac{1+\sqrt{xy}}{2m-1}\right),$$
   and whenever $Q(x, y) = \frac{|x-y|}{2(1+\sqrt{xy})} < 1$, both $\lim_{m \to \infty} S_m(x, y) = \ln \mathcal{G}_\star(x, y)$ and the infinite series identity $\sum_{k=1}^\infty \frac{1}{k}\left(\frac{x-y}{2}\right)^{2k}\zeta\left(2k, 1 + \frac{x+y}{2}\right) = \ln \mathcal{G}_\star(x, y)$ hold.
4. **Bilateral bounds (Corollary 2, `\ref{wn2}`)** (`Expansion.lean`):
   for all $x, y > 0$,
   $$\left(\frac{x-y}{2}\right)^2 \zeta\left(2, 1 + \frac{x+y}{2}\right) \le \ln \mathcal{G}_\star(x, y) \le \left(\frac{x-y}{2}\right)^2 \zeta\left(2, 1 + \sqrt{xy}\right),$$
   with strict inequalities whenever $x \neq y$.
5. **Mean-value parameter localization (Corollary 3, `\ref{wn3}`)** (`Expansion.lean`):
   for all $x, y > 0$, there exists $t(x, y) \in \left[\sqrt{xy}, \frac{x+y}{2}\right]$ such that
   $$\ln \mathcal{G}_\star(x, y) = \left(\frac{x-y}{2}\right)^2 \zeta(2, 1 + t(x, y)),$$
   and whenever $x \neq y$, this parameter $t(x, y)$ is unique in the open interval $\left(\sqrt{xy}, \frac{x+y}{2}\right)$.

The three open questions listed at the end of Section 2 (ll. 140–146, concerning convergence for general $x, y > 0$ and sharper localization of $t(x, y)$) are open problems posed for future investigation rather than theorems of the paper.

## Formalization Notes

Two compiled statements in `Inequalities_for_Gurlands_ratio.tex` (`arXiv:2512.07028`) omit the off-diagonal condition $x \neq y$ on the diagonal $x = y > 0$; both are refuted on the positive orthant at $x = y = 1$ under standard Lean axioms in `Papers/arxiv_2512_07028/Errata.lean` (with standing-hypothesis non-vacuity witnesses `Papers.arxiv_2512_07028.exists_pos_pos_ne` and `Papers.arxiv_2512_07028.exists_pos_pos_eq`) and formalized in their sharp repaired forms with all downstream results proved:

1. **Diagonal case $x = y > 0$ in Gurland's strict inequality (Section 1, `Inequalities_for_Gurlands_ratio.tex:58`, `arXiv:2512.07028`)**:
   - **Source statement**: $\frac{\Gamma(x)\cdot \Gamma(y)}{\Gamma^2\left(\frac{x+y}{2}\right)} > 1$ for $x, y > 0$.
   - **Mathematical note**: When $x = y > 0$, the numerator and denominator coincide, so $\mathcal{G}(x, x) = 1 \not> 1$.
   - **Disproofs (`Papers/arxiv_2512_07028/Errata.lean`)**: `Papers.arxiv_2512_07028.gurlandRatio_one_one` ($\mathcal{G}(1, 1) = 1$) and `Papers.arxiv_2512_07028.not_forall_gurlandRatio_gt_one` ($\neg \forall x\, y > 0,\, 1 < \mathcal{G}(x, y)$).
   - **Sharp repaired statements (`Papers/arxiv_2512_07028/Product.lean`)**: `Papers.arxiv_2512_07028.gurlandRatio_ge_one` ($\mathcal{G}(x, y) \ge 1$ for all $x, y > 0$) and `Papers.arxiv_2512_07028.gurlandRatio_gt_one_of_ne` ($\mathcal{G}(x, y) > 1$ for all $x, y > 0$ with $x \neq y$).
2. **Diagonal case $x = y > 0$ in open-interval parameter localization (Corollary 3, `\ref{wn3}`, `Inequalities_for_Gurlands_ratio.tex:131`, `arXiv:2512.07028`)**:
   - **Source statement**: For every $x, y > 0$ there exists $t := t(x, y) \in \left(\sqrt{xy}, \frac{x+y}{2}\right)$ such that $\ln \mathcal{G}_\star(x, y) = \left(\frac{x-y}{2}\right)^2 \cdot \zeta(2, 1 + t)$.
   - **Mathematical note**: When $x = y > 0$, $\sqrt{xy} = x = \frac{x+y}{2}$, so the open interval $\left(\sqrt{xy}, \frac{x+y}{2}\right) = (x, x) = \emptyset$ is empty; in the proof of Corollary 3 (`Inequalities_for_Gurlands_ratio.tex:392`), the Intermediate Value Theorem is applied on the closed interval $\left[\sqrt{xy}, \frac{x+y}{2}\right]$.
   - **Disproof (`Papers/arxiv_2512_07028/Errata.lean`)**: `Papers.arxiv_2512_07028.not_forall_exists_mem_Ioo_gurlandStarRatio` (counterexample at $x = 1, y = 1$).
   - **Sharp repaired statements (`Papers/arxiv_2512_07028/Expansion.lean`)**: `Papers.arxiv_2512_07028.exists_mem_Icc_log_gurlandStarRatio_eq` (closed-interval existence on $\left[\sqrt{xy}, \frac{x+y}{2}\right]$ for all $x, y > 0$) and `Papers.arxiv_2512_07028.existsUnique_mem_Ioo_log_gurlandStarRatio_eq` (open-interval existence and uniqueness on $\left(\sqrt{xy}, \frac{x+y}{2}\right)$ for $x, y > 0$ with $x \neq y$).

## Module Structure

All declarations live in `namespace Papers.arxiv_2512_07028` and are re-exported by `Papers/arxiv_2512_07028.lean`:

| Module | Paper Reference | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2512_07028/Defs.lean` | Section 1 (`\ref{iloraz-Gurlanda}`, `\ref{iloraz-Gurlanda-1}`, `\ref{def-zeta}`), Section 2 (`\ref{dwie-gw}`, `\ref{wn1}`), Section 3 (`\ref{p1}`, `\ref{p2}`, `\ref{k3}`, `\ref{k4}`, `\ref{p4}`, `\ref{p6}`, `\ref{pp1}`) | `gurlandRatio`, `gurlandStarRatio`, `hurwitzZetaReal`, `gurlandFactor`, `gurlandRatioCoeff`, `gurlandExcessTerm`, `gurlandLogPartialSum`, `gurlandLogRemainder`, `gurlandErrorBound`, `gurlandRatioQ`, `gurlandUnifBound`, `tsum_pnat_inv_add_pow_le` |
| `Papers/arxiv_2512_07028/Product.lean` | Section 1 (ll. 58–60), Section 3 (`\ref{gw1}`, `\ref{t2}`, `\ref{k2}`–`\ref{p3}`, `\ref{p5}`) | `gammaWeierstrassFactor`, `hasProd_gamma_add_one`, `tprod_gamma_eq`, `hasProd_gurlandFactor`, `hasSum_log_gurlandFactor`, `gurlandStarRatio_ge_one`, `gurlandStarRatio_gt_one_of_ne`, `gurlandRatio_ge_one`, `gurlandRatio_gt_one_of_ne` |
| `Papers/arxiv_2512_07028/Expansion.lean` | Section 2 (Theorem 1 `\ref{tw-zmi}`, Corollaries 1–3 `\ref{wn1}`–`\ref{wn3}`), Section 3 (`\ref{t5}`, `\ref{p5}`, `\ref{j-1}`–`\ref{pp2}`, ll. 276–280, l. 392) | `neg_log_one_sub_lagrange_remainder`, `exists_lagrange_seq_gurlandLogRemainder`, `gurlandStarRatio_log_expansion`, `gurlandRatio_eq_mul_exp_expansion`, `gurlandLogRemainder_le_unifBound`, `gurlandRatioQ_one_two_lt_one`, `tendsto_gurlandLogPartialSum`, `hasSum_gurlandLogSeries`, `gurlandStarRatio_log_bilateral_bounds`, `exists_mem_Icc_log_gurlandStarRatio_eq`, `existsUnique_mem_Ioo_log_gurlandStarRatio_eq`, `gurlandMeanParam` |
| `Papers/arxiv_2512_07028/Errata.lean` | Section 1 (ll. 58–60), Section 2 (Corollary 3 `\ref{wn3}`, l. 131) | `gurlandRatio_one_one`, `not_forall_gurlandRatio_gt_one`, `not_forall_exists_mem_Ioo_gurlandStarRatio`, `exists_pos_pos_ne`, `exists_pos_pos_eq` |
