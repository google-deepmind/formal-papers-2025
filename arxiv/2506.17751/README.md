# On differentiation with respect to filters (`arXiv:2506.17751v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source version: `arXiv:2506.17751v1` (single submitted version dated `2025-06-21`,
`Diff_Filter.tex`).

1. **Punctured neighborhood base center (Section 3, lines 165–174)**
   - **Note**: The text defines $B_\delta = (x_0 - \delta, x_0 + \delta) \setminus \{x_0\}$, sets $\mathfrak{F}_{x_0} = \mathfrak{F}(\mathfrak{B}_{x_0})$, and writes $\frac{df}{dx}(x_0) = \lim_{\mathfrak{F}_{x_0}} D_{x_0}(f, h)$, where $D_{x_0}(f, h) = \frac{1}{h}(f(x_0 + h) - f(x_0))$. Because $D_{x_0}(f, h)$ takes the increment $h$ rather than the shifted point $x = x_0 + h$, the limit along $\mathfrak{F}_{x_0}$ evaluates the slope around $h \to x_0$ (equivalently around $x_0 + h \to 2 x_0$) rather than around $h \to 0$.
   - **Counterexample (`Papers.arxiv_2506_17751.erratum_puncturedFilter_shift_counterexample` in `Papers/arxiv_2506_17751/Errata.lean`)**: Take $f(x) = x^2$ and $x_0 = 1$. Then $\frac{df}{dx}(1) = 2$, whereas for $h \neq 0$, $D_1(f, h) = \frac{(1 + h)^2 - 1}{h} = h + 2$, which converges along $\mathfrak{F}_1$ ($\mathcal{N}_{\neq}(1)$) to $3 \neq 2$.
   - **Amended formalization**: `hasDerivAt_iff_hasFilterDerivAt_puncturedFilter_zero` and `deriv_eq_filterDeriv_puncturedFilter_zero` in `Papers/arxiv_2506_17751/Basic.lean` take the increment filter $\mathfrak{F}_0$ (`puncturedFilter 0 = 𝓝[≠] 0`), and `hasDerivAt_iff_tendsto_slope_puncturedFilter` takes the unshifted slope $x \mapsto \frac{f(x) - f(x_0)}{x - x_0}$ along $\mathfrak{F}_{x_0}$.

2. **Missing differentiability hypotheses in linearity theorem (Section 4, Theorem 4.1, lines 180–186)**
   - **Note**: Theorem 4.1 omits the assumption that the $\mathfrak{F}$-derivatives of $f$ and $g$ at $x_0$ exist.
   - **Counterexample (`Papers.arxiv_2506_17751.erratum_linearity_missing_diff_counterexample` in `Papers/arxiv_2506_17751/Errata.lean`)**: Let $x_0 = 0$, $\mathfrak{F} = \mathfrak{F}_0$ (`puncturedFilter 0`), $\alpha = \beta = 1$, $f(x) = x + |x|$, and $g(x) = -|x|$. Then $(\alpha f + \beta g)(x) = x$ is $\mathfrak{F}$-differentiable at $0$ with derivative $1$, whereas neither $f$ nor $g$ is $\mathfrak{F}$-differentiable at $0$ (so even under totalized `filterDeriv`, $1 \neq 1 \cdot 0 + 1 \cdot 0$).
   - **Amended formalization**: `HasFilterDerivAt.linear_comb` and `filterDeriv_linear_comb` in `Papers/arxiv_2506_17751/CalculusRules.lean` explicitly assume $\mathfrak{F}$-differentiability of both $f$ and $g$ at $x_0$.

3. **Quotient-rule numerator typo (Section 4, Theorem 4.3, lines 227–232 and line 251)**
   - **Note**: In both the theorem display (equation (4)) and the final line of its proof, the second term in the numerator is written $\frac{dg}{d\mathfrak{F}}(x_0) \cdot g(x_0)$ instead of $\frac{dg}{d\mathfrak{F}}(x_0) \cdot f(x_0)$. (Note that the penultimate line of the proof has the correct factor $f(x_0)$, and $g(x_0 + h) \neq 0$ holds $\mathfrak{F}$-eventually whenever $g(x_0) \neq 0$ and $g$ is $\mathfrak{F}$-continuous at $x_0$.)
   - **Counterexample (`Papers.arxiv_2506_17751.erratum_quotient_numerator_counterexample` in `Papers/arxiv_2506_17751/Errata.lean`)**: Let $x_0 = 0$, $\mathfrak{F} = \mathfrak{F}_0$ (`puncturedFilter 0`), $f(x) = 1$, and $g(x) = x + 2$. All hypotheses of Theorem 4.3 hold: $f'(0) = 0$, $g'(0) = 1$, $g$ is $\mathfrak{F}$-continuous at $0$, and $g(0) = 2 \neq 0$. The actual filter derivative of $f/g$ at $0$ is $-\frac{1}{4}$, whereas the printed formula gives $\frac{0 \cdot 2 - 1 \cdot 2}{2^2} = -\frac{1}{2} \neq -\frac{1}{4}$.
   - **Amended formalization**: `HasFilterDerivAt.div` and `filterDeriv_div` in `Papers/arxiv_2506_17751/CalculusRules.lean` state and prove the standard numerator $f'(x_0) g(x_0) - g'(x_0) f(x_0)$.

## Source & Attribution

- **Title**: *On differentiation with respect to filters*
- **Author(s)**: Dmytro Seliutin
- **Copyright**: Copyright © 2025 Dmytro Seliutin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.17751 (`arXiv:2506.17751v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This Lean 4 formalization covers all definitions, theorems, remarks, and examples in Dmytro Seliutin's preprint *"On differentiation with respect to filters"* (`arXiv:2506.17751v1`, dated `2025-06-21`, `Diff_Filter.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Three statement discrepancies in the source preprint (in the punctured-filter base center of Section 3, the missing differentiability hypotheses of Theorem 4.1, and the quotient-rule numerator of Theorem 4.3) are documented with compiling counterexamples and amended statements in `## Formalization Notes` and `Papers/arxiv_2506_17751/Errata.lean`.

## Module Overview

| Section / Topic | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sections 2–3 & Def. 2 (filter derivatives, punctured bases, classical bridge) | `Papers.arxiv_2506_17751.Basic` | `filterDiffQuot`, `HasFilterDerivAt`, `FilterDifferentiableAt`, `filterDeriv`, `FilterContinuousAt`, `puncturedBall`, `isBasis_puncturedBall`, `puncturedFilter`, `puncturedFilter_eq_nhdsNE`, `hasDerivAt_iff_hasFilterDerivAt_puncturedFilter_zero`, `deriv_eq_filterDeriv_puncturedFilter_zero`, `hasDerivAt_iff_tendsto_slope_puncturedFilter` |
| Section 4 (linearity, product, and quotient rules) | `Papers.arxiv_2506_17751.CalculusRules` | `hasFilterDerivAt_const`, `HasFilterDerivAt.linear_comb`, `filterDeriv_linear_comb`, `HasFilterDerivAt.mul`, `HasFilterDerivAt.mul_of_filterContinuousAt_left`, `FilterDifferentiableAt.mul`, `filterDeriv_mul`, `HasFilterDerivAt.div`, `filterDeriv_div` |
| Section 4 closing example (`B_{0+}`, `B_{0-}`, and `|x|` at `0`) | `Papers.arxiv_2506_17751.Examples` | `isBasis_Ioo_zero_right`, `rightZeroFilter`, `rightZeroFilter_eq_nhdsGT`, `isBasis_Ioo_zero_left`, `leftZeroFilter`, `leftZeroFilter_eq_nhdsLT`, `hasFilterDerivAt_abs_zero_right`, `filterDeriv_abs_zero_right`, `hasFilterDerivAt_abs_zero_left`, `filterDeriv_abs_zero_left`, `not_filterDifferentiableAt_abs_zero_punctured` |
| Compiled-source discrepancy witnesses | `Papers.arxiv_2506_17751.Errata` | `erratum_puncturedFilter_shift_counterexample`, `erratum_linearity_missing_diff_counterexample`, `erratum_quotient_numerator_counterexample` |
