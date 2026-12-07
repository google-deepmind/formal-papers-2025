# Convex Holder bound and its applications (`arXiv:2511.21765v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hariprasad M, *Convex Holder bound and its applications* (`arXiv:2511.21765v1`), proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This file documents minor typographical and hypothesis discrepancies identified in the compiled LaTeX source of Hariprasad M, *Convex Holder bound and its applications* (`arXiv:2511.21765v1`, `dinus_inequality_1_.tex`, lines 1–281 up to `\end{document}`), together with the corresponding Lean 4 theorems and counterexamples.

### 1. Missing Factor $\frac{1}{2}$ in Intermediate Symmetric Bound (Section 2, Line 80)

- **Source text (`dinus_inequality_1_.tex`, lines 79–81)**:
  Line 79 writes $(a + b + c)^2 = a^2 + b^2 + c^2 + 2(ab + bc + ca)$, and line 80 writes
  $$ab + bc + ca \le 1 - \min \{a^2 + b^2 + c^2\},$$
  omitting the factor $\frac{1}{2}$. Line 81 immediately restores the factor $\frac{1}{2}$ and states the intended bound $ab + bc + ca \le \frac{1}{2}(1 - \frac{1}{3}) = \frac{1}{3}$.
- **Formalization**:
  `Papers.arxiv_2511_21765.pairwise_prod_sum_le_third` proves $ab + bc + ca \le \frac{1}{3}$ for all $a, b, c \in \mathbb{R}$ satisfying $a + b + c = 1$.

### 2. Implicit Hypotheses $n \ge 3$ and $m > 0$ in the $n$-Variable Inequality (Section 2.1, Lines 132–136)

- **Source text (`dinus_inequality_1_.tex`, lines 132–136)**:
  For $\sum_{k=1}^n a_k = 1$ with $a_k > 0$, the preprint states
  $$\prod_{i=1}^n a_i^{1 + \frac{1}{m}} \sum_{k=1}^n \frac{1}{a_k}^{1 + \frac{1}{m}} \le \frac{n - 1}{2n}\left(\frac{1}{4}^{\frac{1}{m}}\right)$$
  without explicitly recording the standing dimensional hypothesis $n \ge 3$ (inherited from the three-variable setting of Dinu's inequality) or $m > 0$ (required for the interpolation exponent $1 + \frac{1}{m} > 1$).
- **Counterexamples for $n = 1$, $n = 2$, and $m < 0$**:
  At $n = 1$, $m = 1$, and $a = (1)$, the left-hand side equals $1$ whereas the right-hand side equals $0$ (`Papers.arxiv_2511_21765.general_dinu_inequality_counterexample_one`).
  At $n = 2$, $m = 1$, and $a = (1/2, 1/2)$, the left-hand side equals $(1/4)^2 \cdot (2^2 + 2^2) = \frac{1}{2}$, whereas the right-hand side equals $\frac{2 - 1}{4} \cdot \frac{1}{4} = \frac{1}{16}$ (`Papers.arxiv_2511_21765.general_dinu_inequality_counterexample_two`).
  At $n = 3$, $m = -1$, and $a = (1/3, 1/3, 1/3)$, the left-hand side equals $3$ whereas the right-hand side equals $\frac{4}{3}$ (`Papers.arxiv_2511_21765.general_dinu_inequality_counterexample_neg_m`).
- **Formalization**:
  `Papers.arxiv_2511_21765.general_dinu_inequality` proves the inequality for all $n \ge 3$, $m > 0$, and positive reals $a_1, \dots, a_n > 0$ with $\sum_{k=1}^n a_k = 1$.

### 3. Table 1 Header and Closed-Form Denominator for $\zeta(11)$ (Section 3.1, Table 1, Lines 205 & 210)

- **Source text (`dinus_inequality_1_.tex`, Table 1, lines 205 & 210)**:
  1. Line 205 labels the upper-bound column for odd $k \in \{3, 5, 7, 9, 11\}$ as $\sqrt{\zeta(\frac{k-1}{2})\zeta(\frac{k+1}{2})}$ instead of $\sqrt{\zeta(k-1)\zeta(k+1)}$ (whereas line 198 correctly states $\zeta(2m + 1) \le \sqrt{\zeta(2m)\zeta(2m + 2)}$).
  2. In row $k = 11$ (line 210), substituting $\zeta(10) = \frac{\pi^{10}}{93555}$ and $\zeta(12) = \frac{691\pi^{12}}{638512875}$ gives
     $$\sqrt{\zeta(10)\zeta(12)} = \frac{\pi^{11}\sqrt{691}}{467775\sqrt{273}} \approx 1.00062026085458,$$
     since $93555 \times 638512875 = 467775^2 \times 273$. Line 210 omits the factor $93555$ in the denominator and prints $\frac{\pi^{11}\sqrt{691}}{5\sqrt{273}}$ alongside the accurate numerical value $1.00062026085458$.
- **Formalization**:
  `Papers.arxiv_2511_21765.zeta_eleven_bound` proves $(\zeta(11)).\mathrm{re} \le \frac{\pi^{11}\sqrt{691}}{467775\sqrt{273}}$, and `Papers.arxiv_2511_21765.table1_zeta_eleven_closed_form_discrepancy` formally separates the exact closed form from $\frac{\pi^{11}\sqrt{691}}{5\sqrt{273}}$.

### 4. Closed-Form Value of the Fractional Sine Integral Bound (Section 3.3, Line 228)

- **Source text (`dinus_inequality_1_.tex`, lines 226–228)**:
  Line 227 writes
  $$\int_0^{\pi/2} \sin(x)^{\frac{3}{2}}\,dx \le \left(\int_0^{\pi/2} \sin(x)\,dx\right)^{\frac{1}{2}} \left(\int_0^{\pi/2} \sin(x)^2\,dx\right)^{\frac{1}{2}},$$
  and line 228 evaluates this product as `= \sqrt{\frac{\pi}{2}} = 0.88622692545276`. Since $\int_0^{\pi/2} \sin x\,dx = 1$ and $\int_0^{\pi/2} \sin^2 x\,dx = \frac{\pi}{4}$, the exact value is $\frac{\sqrt{\pi}}{2} \approx 0.88622692545276$, whereas $\sqrt{\frac{\pi}{2}} \approx 1.253314$.
- **Formalization**:
  `Papers.arxiv_2511_21765.integral_sin_rpow_three_halves_bound` proves the bound with exact right-hand side $\frac{\sqrt{\pi}}{2}$, and `Papers.arxiv_2511_21765.sin_integral_closed_form_discrepancy` proves $\frac{\sqrt{\pi}}{2} \ne \sqrt{\frac{\pi}{2}}$.

### 5. Missing Factor $\frac{1}{2}$ in Beta Value of the Fractional Sine Integral and $L^y$-Norm Power Notation (Section 3.3, Lines 225 & 234)

- **Source text (`dinus_inequality_1_.tex`, lines 225 & 234)**:
  1. Line 225 states that $\int_0^{\pi/2} \sin(x)^{\frac{3}{2}}\,dx$ has numerical value $\beta(\frac{1}{2}, \frac{5}{4}) = 0.87401918476404$. Substituting $t = \sin^2 x$ gives $\int_0^{\pi/2} (\sin x)^{3/2}\,dx = \frac{1}{2}\beta(\frac{1}{2}, \frac{5}{4}) \approx 0.87401918476404$, whereas $\beta(\frac{1}{2}, \frac{5}{4}) \approx 1.74803837$.
  2. Line 234 writes $\|x\|_y = \Gamma(y+1)$ for the measure $e^{-x}\,dx$ on $(0, \infty)$; the $y$-th power of the $L^y$ norm satisfies $\|x\|_y^y = \int_0^\infty x^y e^{-x}\,dx = \Gamma(y+1)$, matching the subsequent inequality $\Gamma(y+1) \le \Gamma(l+1)^{l+1-y}\Gamma(l+2)^{y-l}$.
- **Formalization**:
  `Papers.arxiv_2511_21765.integral_sin_rpow_three_halves_eq_half_beta` proves $\int_0^{\pi/2} (\sin x)^{3/2}\,dx = \frac{1}{2} B(\frac{1}{2}, \frac{5}{4})$ using Mathlib's canonical `ProbabilityTheory.beta`, `Papers.arxiv_2511_21765.sin_integral_beta_discrepancy` proves $\int_0^{\pi/2} (\sin x)^{3/2}\,dx \ne B(\frac{1}{2}, \frac{5}{4})$, and `Papers.arxiv_2511_21765.gamma_add_one_bound_of_mem_Icc` formalizes the Gamma interpolation bound via the exact weighted measure $(0, \infty)$ with density $e^{-x}$.

## Source & Attribution

- **Title**: *Convex Holder bound and its applications*
- **Author(s)**: Hariprasad M
- **Copyright**: Copyright © 2025 Hariprasad M (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.21765 (`arXiv:2511.21765v1`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all compiled mathematical sections, theorems, identities, inequalities, and applications in `dinus_inequality_1_.tex` (up to `\end{document}`; uncompiled trailing draft lines after `\end{document}` are excluded):

1. **Convex Hölder Interpolation Bound (`ConvexHolderBound.lean`, backed by `PaperLib/Analysis/MeasureTheory/ConvexHolder.lean`)**:
   - The log-convexity $L^p$ interpolation inequality (Theorem 2.1, restated in the displayed inequality of its proof in Section 2.2): for any measure space $(X, \mu)$, normed group $E$, `AEStronglyMeasurable` function $f : X \to E$, and exponents $0 < l < s < m$,
     $$(\|f\|_s)^s \le (\|f\|_l)^{l\frac{m-s}{m-l}} (\|f\|_m)^{m\frac{s-l}{m-l}},$$
     together with the $m = \infty$ endpoint $(\|f\|_s)^s \le (\|f\|_l)^l (\|f\|_\infty)^{s-l}$, the exponent splitting linear system, and discrete weighted finite-sum and infinite-series specializations.
2. **Dinu's Inequality and $n$-Variable Generalization (`DinuInequality.lean`)**:
   - Elementary simplex identities and bounds $(a + b + c)^2 = a^2 + b^2 + c^2 + 2(ab + bc + ca)$, $a^2 + b^2 + c^2 \ge \frac{1}{3}$, $ab + bc + ca \le \frac{1}{3}$, and $\max(ab, bc, ca) \le \frac{1}{4}$ for $a, b, c \ge 0$ with $a + b + c = 1$.
   - The four-step recursive discrete Hölder splitting and back-substitution proof yielding $(ab)^{5/4} + (bc)^{5/4} + (ca)^{5/4} \le \frac{1}{3}(1/4)^{1/4} < \frac{1}{4}$, as well as the direct deduction from Theorem 2.1 at $(l, s, m) = (1, 5/4, \infty)$.
   - The $n$-variable generalization for $n \ge 3$, $m > 0$, and $a_1, \dots, a_n > 0$ with $\sum_{k=1}^n a_k = 1$:
     $$\Biggl(\prod_{i=1}^n a_i^{1 + 1/m}\Biggr)\sum_{k=1}^n \Bigl(\frac{1}{a_k}\Bigr)^{1 + 1/m} \le \frac{n - 1}{2n}\Bigl(\frac{1}{4}\Bigr)^{1/m},$$
     paired with counterexamples at $n = 1$, $n = 2$, and $m < 0$.
3. **Odd Riemann Zeta Bounds (`ZetaBounds.lean`)**:
   - The general upper bound $\zeta(2k + 1) \le \sqrt{\zeta(2k)\zeta(2k + 2)}$ for every integer $k \ge 1$.
   - Explicit closed-form upper bounds for $\zeta(3), \zeta(5), \zeta(7), \zeta(9)$, and $\zeta(11)$ from Table 1 (with the corrected denominator $467775\sqrt{273}$ for $\zeta(11)$).
4. **Binomial Sums, Fractional Sine Integral, and Gamma/Beta Bounds (`BinomialAndSpecialFunctions.lean`)**:
   - Exact binomial identities $\sum_{k=0}^N \binom{N}{k} k = N \cdot 2^{N-1}$ ($N \ge 1$) and $\sum_{k=0}^N \binom{N}{k} k^2 = 2^{N-2}(N + N^2)$ ($N \ge 2$), and the fractional power upper bound $\sum_{k=0}^N \binom{N}{k} k^s \le N^{2-s}(N + N^2)^{s-1} 2^{N-s}$ for $1 \le s \le 2$.
   - The fractional sine integral identity $\int_0^{\pi/2} (\sin x)^{3/2}\,dx = \frac{1}{2} B(\frac{1}{2}, \frac{5}{4})$ and upper bound $\int_0^{\pi/2} (\sin x)^{3/2}\,dx \le \bigl(\int_0^{\pi/2} \sin x\,dx\bigr)^{1/2}\bigl(\int_0^{\pi/2} (\sin x)^2\,dx\bigr)^{1/2} = \frac{\sqrt{\pi}}{2}$.
   - The Gamma interpolation bound $\Gamma(y + 1) \le \Gamma(l + 1)^{l+1-y}\Gamma(l + 2)^{y-l} = (l!)(l + 1)^{y-l}$ for $y > 1$ with $l = \lfloor y \rfloor$, and the Beta function upper bound $B(x + 1, y + 1) \le \frac{(l!\,m!)(l + 1)^{x - l}(m + 1)^{y - m}}{(l + m)!}$ for $l = \lfloor x \rfloor \ge 1$ and $m = \lfloor y \rfloor \ge 1$ (using Mathlib's canonical `ProbabilityTheory.beta`).

## Module Index

| Module | Source Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2511_21765.ConvexHolderBound` | Section 2.2 (Theorem 2.1) | `convex_holder_exponent_equations`, `convex_holder_bound`, `convex_holder_bound_real`, `convex_holder_bound_top`, `convex_holder_bound_finset`, `convex_holder_bound_finset_top`, `convex_holder_bound_tsum` |
| `Papers.arxiv_2511_21765.DinuInequality` | Section 2 & Subsection 2.1 | `sum_sq_sub_eq_two_mul_pairwise`, `one_third_le_sum_sq`, `pairwise_prod_sum_le_third`, `pairwise_prod_le_quarter`, `dinu_holder_step1`–`dinu_holder_step4`, `dinu_back_sub`, `dinu_inequality`, `dinu_inequality_lt`, `dinu_inequality_witness`, `dinu_back_sub_via_convex_holder`, `dinu_inequality_via_convex_holder`, `general_dinu_inequality`, `general_dinu_inequality_nonvacuous`, `general_dinu_inequality_counterexample_one`, `general_dinu_inequality_counterexample_two`, `general_dinu_inequality_counterexample_neg_m` |
| `Papers.arxiv_2511_21765.ZetaBounds` | Section 3.1 & Table 1 | `odd_zeta_bound`, `zeta_three_bound`, `zeta_five_bound`, `zeta_seven_bound`, `zeta_nine_bound`, `zeta_eleven_bound`, `table1_zeta_eleven_closed_form_discrepancy` |
| `Papers.arxiv_2511_21765.BinomialAndSpecialFunctions` | Sections 3.2 & 3.3 | `sum_choose_mul_nat`, `sum_choose_mul_sq_nat`, `binomial_rpow_sum_bound`, `integral_sin_rpow_three_halves_eq_half_beta`, `sin_integral_beta_discrepancy`, `integral_sin_rpow_three_halves_bound`, `sin_integral_closed_form_discrepancy`, `gamma_add_one_bound_of_mem_Icc`, `gamma_add_one_floor_bound`, `beta_add_one_floor_bound`, `binomial_rpow_sum_bound_witness`, `gamma_add_one_floor_bound_witness`, `beta_add_one_floor_bound_witness` |

See `## Formalization Notes` for minor typographical discrepancies in the preprint recorded and resolved during formalization.
