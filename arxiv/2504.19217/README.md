# Refined Qualitative Properties of Euclidean Heat Content (`arXiv:2504.19217v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 (`v4.36.0`) formalization of Yi C. Huang's preprint *Refined Qualitative Properties of Euclidean Heat Content* (`arXiv:2504.19217v1`, staged 2025-04-27 source), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s, built on `Mathlib` and `TauCeti.Analysis.PDE.HeatKernel`.

## Formalization Notes

All citations below refer to Yi C. Huang, *Refined Qualitative Properties of Euclidean Heat Content*, `arXiv:2504.19217v1` (staged 2025-04-27 source `Hua-RefinedHeatContent.ltx`).

### 1. Coefficient in Eq. `(e:main1)` and Propagated Bounds `(e:main2)`–`(e:main2small)` for $m \ge 2$

- **Source location**: `Hua-RefinedHeatContent.ltx`, lines 401–408 (unnumbered display on line 403 and equation `(e:main1)` on line 407), and the downstream consequences `(e:main2)` (line 430), `(e:main3)` (line 434), `(e:main3small)` (line 439), and `(e:main2small)` (line 443), in `arXiv:2504.19217v1`.
- **Note**:
  1. Equation `(e:key)` (line 385),
     $$\partial_t p_t(x,y) \le -\frac{2m-1}{4}\,\frac{p_t(x,y)}{t},$$
     relies on $|x - y| \le \mathrm{diam}(\Omega)$ and therefore holds for $(x, y) \in \Omega \times \Omega$ when $t \ge \mathrm{diam}(\Omega)^2$. By contrast, `(e:convexkey)` (line 373),
     $$\frac{d^2}{dt^2} H_\Omega(2t) = 4\int_{\mathbb{R}^m} \bigl(\Delta(e^{t\Delta}\chi_\Omega)(x)\bigr)^2\,dx,$$
     integrates over all $x \in \mathbb{R}^m$. For $x \notin \Omega$ one can have $|x - y|^2 > 2mt$, where $\partial_t p_t(x,y) > 0$, and even on points where $\Delta(e^{t\Delta}\chi_\Omega)(x) \le -\frac{2m-1}{4t}(e^{t\Delta}\chi_\Omega)(x)$ holds, squaring and integrating over $\Omega$ only bounds $\int_\Omega (e^{t\Delta}\chi_\Omega)^2\,dx \le \int_{\mathbb{R}^m} (e^{t\Delta}\chi_\Omega)^2\,dx = H_\Omega(2t)$ rather than $H_\Omega(2t)$ itself.
  2. Differentiating $H_\Omega(t) = \int_\Omega \int_\Omega p_t(x,y)\,dy\,dx$ twice in $t$ gives
     $$\frac{d^2}{dt^2} H_\Omega(t) = \frac{1}{t^2} \int_\Omega \int_\Omega Q_m\!\left(\frac{|x - y|^2}{t}\right) p_t(x,y)\,dy\,dx, \qquad Q_m(u) = \frac{u^2}{16} - \frac{m+2}{4}\,u + \frac{m(m+2)}{4}.$$
     For $t \ge 2\,\mathrm{diam}(\Omega)^2$, every pair $(x,y) \in \Omega \times \Omega$ satisfies $0 \le u = |x-y|^2/t \le 1/2$, on which $Q_m(u) \le Q_m(0) = \frac{m(m+2)}{4}$. For every dimension $m \ge 2$,
     $$\left(\frac{2m-1}{2}\right)^2 - \frac{m(m+2)}{4} = \frac{3m^2 - 6m + 1}{4} \ge \frac{1}{4} > 0,$$
     so `(e:main1)` (and its $2t$ form on line 403) reverses direction for **every** nonempty open bounded set $\Omega \subset \mathbb{R}^m$ and **every** $t \ge 2\,\mathrm{diam}(\Omega)^2$.
  3. In dimension $m = 1$, $Q_1(u) \ge Q_1(1/2) = \frac{25}{64} > \frac{1}{4} = \bigl(\frac{2\cdot 1 - 1}{2}\bigr)^2$ on $[0, 1/2]$, so `(e:main1)`, `(e:main2)`, `(e:main3)`, `(e:main3small)`, and `(e:main2small)` all hold verbatim for $m = 1$.
  4. For $m \ge 3$, $(2m-1)^2 e^{-1/8} > m(m+2)$ (already since $e^{-1/8} \ge 7/8$), so `(e:main2)` and `(e:main3)` also fail for **every** nonempty open bounded $\Omega \subset \mathbb{R}^m$ at every $t \ge 2\,\mathrm{diam}(\Omega)^2$, and `(e:main2small)` and `(e:main3small)` fail at the boundary time $t = 2\,\mathrm{diam}(\Omega)^2$ (and by continuity on a left neighborhood thereof). In dimension $m = 2$, where $9/4 \cdot e^{-1/8} \approx 1.9856 < 2 = Q_2(0)$, `(e:main2)`, `(e:main3)`, `(e:main2small)`, and `(e:main3small)` still fail on disconnected or elongated open bounded sets whose mass has substantial cross-distance near $\mathrm{diam}(\Omega)$, such as the union of two open balls of radius $1/20$ centered at $0$ and $e_0 = (1, 0)$ in $\mathbb{R}^2$.
- **Lean counterexamples (`Papers/arxiv_2504_19217/Counterexamples.lean` and `Estimates.lean`)**:
  - Universal $m \ge 2$ disproofs of `(e:main1)` and its $2t$ form: `Papers.arxiv_2504_19217.iteratedDeriv_two_heatContent_lt_paperMain1` and `Papers.arxiv_2504_19217.iteratedDeriv_two_mul_heatContent_lt_paperMain1`, plus concrete unit-ball witnesses `Papers.arxiv_2504_19217.not_paperMain1_ball_fin_two` and `Papers.arxiv_2504_19217.paper_main1_counterexample_finrank_two` on `Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1` at $t = 8 = 2\,\mathrm{diam}(\Omega)^2$.
  - Universal $m \ge 3$ disproofs of `(e:main2)` and `(e:main3)`: `Papers.arxiv_2504_19217.iteratedDeriv_two_heatContent_lt_paperMain2` and `Papers.arxiv_2504_19217.paperMain3_rhs_lt_deriv_heatContent`, plus concrete unit-ball witnesses in $\mathbb{R}^3$ at $t = 8$: `Papers.arxiv_2504_19217.ball_fin_three_not_paperMain1`, `Papers.arxiv_2504_19217.ball_fin_three_not_paperMain2`, `Papers.arxiv_2504_19217.ball_fin_three_not_paperMain3`, `Papers.arxiv_2504_19217.ball_fin_three_not_paperMain2small`, and `Papers.arxiv_2504_19217.ball_fin_three_not_paperMain3small`.
  - Concrete $m = 2$ disproofs of `(e:main2)`, `(e:main3)`, `(e:main2small)`, and `(e:main3small)` on `twoBallOmega = Metric.ball 0 (1/20) ∪ Metric.ball (EuclideanSpace.single 0 1) (1/20) ⊂ EuclideanSpace ℝ (Fin 2)` at $t = 2\,\mathrm{diam}(\Omega)^2$: `Papers.arxiv_2504_19217.twoBallOmega_not_paperMain2`, `Papers.arxiv_2504_19217.twoBallOmega_not_paperMain3`, `Papers.arxiv_2504_19217.twoBallOmega_not_paperMain2small`, and `Papers.arxiv_2504_19217.twoBallOmega_not_paperMain3small`.
- **Formalized valid specializations and sharp general-$m$ repairs (`Papers/arxiv_2504_19217/Estimates.lean`)**:
  - **Dimension $m = 1$ (verbatim statements)**: `Papers.arxiv_2504_19217.iteratedDeriv_two_heatContent_ge_of_finrank_one`, `Papers.arxiv_2504_19217.iteratedDeriv_two_heatContent_ge_volume_of_finrank_one`, `Papers.arxiv_2504_19217.deriv_heatContent_le_volume_of_finrank_one`, `Papers.arxiv_2504_19217.deriv_heatContent_le_small_of_finrank_one`, and `Papers.arxiv_2504_19217.iteratedDeriv_two_heatContent_ge_small_of_finrank_one`.
  - **Semigroup Cauchy–Schwarz repair for all $m \ge 1$ and $t \ge \mathrm{diam}(\Omega)^2$**: combining $(H_\Omega'(t))^2 \le H_\Omega''(t) H_\Omega(t)$ (`Papers.arxiv_2504_19217.semigroup_logConvex_heatContent`) with `(e:firstorderineq)` gives
    $$\frac{d^2}{dt^2} H_\Omega(t) \ge \left(\frac{2m-1}{4}\right)^2 \frac{H_\Omega(t)}{t^2}, \qquad t \ge \mathrm{diam}(\Omega)^2$$
    (`Papers.arxiv_2504_19217.iteratedDeriv_two_heatContent_ge_semigroup`), missing a factor of $1/4$ relative to `(e:main1)`.
  - **Sharp second-order kernel repair for all $m \ge 1$ and $t \ge 2\,\mathrm{diam}(\Omega)^2$**: bounding $Q_m(u) \ge Q_m(1/2) = \frac{16m^2 + 24m - 15}{64}$ on $u \in [0, 1/2]$ yields
    $$\frac{d^2}{dt^2} H_\Omega(t) \ge \frac{16m^2 + 24m - 15}{64}\,\frac{H_\Omega(t)}{t^2}, \qquad t \ge 2\,\mathrm{diam}(\Omega)^2$$
    (`Papers.arxiv_2504_19217.iteratedDeriv_two_heatContent_ge_sharp`), which strictly improves the van den Berg–Gittins `[BG24]` constant $\frac{4m^2 + 4m - 7}{16}$ (`Papers.arxiv_2504_19217.bg24SecondCoeff_lt_sharp`, `Papers.arxiv_2504_19217.iteratedDeriv_two_heatContent_ge_bg24`), propagates to sharp all-$m$ repairs of `(e:main2)`, `(e:main3)`, `(e:main3small)`, and `(e:main2small)` (`Papers.arxiv_2504_19217.iteratedDeriv_two_heatContent_ge_sharp_volume`, `Papers.arxiv_2504_19217.deriv_heatContent_le_sharp_volume`, `Papers.arxiv_2504_19217.deriv_heatContent_le_sharp_small`, `Papers.arxiv_2504_19217.iteratedDeriv_two_heatContent_ge_sharp_small`), and satisfies $\frac{16m^2 + 24m - 15}{64(m/2 + 1)} > \frac{2m - 1}{4}$ for **all** $m \ge 1$ including $m = 1$ (`Papers.arxiv_2504_19217.sharpMain3Coeff_gt_firstOrder`), preserving strict convexity on $[0, \infty)$ (`Papers.arxiv_2504_19217.strictConvexOn_heatContent_of_isOpen`).

### 2. Differentiation Domain $(0, \infty)$ for Small-Time Bounds `(e:main3small)`–`(e:main2small)`

- **Source location**: `Hua-RefinedHeatContent.ltx`, line 349 ($H_\Omega(t)$ defined for $t \ge 0$) and lines 438–444 (`(0.10)` / `(e:main3small)` and `(0.11)` / `(e:main2small)` stated for $t \le 2\,\mathrm{diam}(\Omega)^2$).
- **Note**: While `Hua-RefinedHeatContent.ltx` defines $H_\Omega(t)$ for $t \ge 0$ and omits the lower endpoint in $t \le 2\,\mathrm{diam}(\Omega)^2$, the derivatives $H_\Omega'(t)$ and $H_\Omega''(t)$ are taken on $(0, \infty)$ (at $t = 0$ the heat content is not two-sided differentiable, and in Lean `heatContent Ω` is totalized to $|\Omega|$ for $t \le 0$). Accordingly, the formalized small-time bounds in `Papers/arxiv_2504_19217/Estimates.lean` (`deriv_heatContent_le_sharp_small`, `deriv_heatContent_le_small_of_finrank_one`, `iteratedDeriv_two_heatContent_ge_sharp_small`, and `iteratedDeriv_two_heatContent_ge_small_of_finrank_one`) make `0 < t` explicit alongside `t ≤ 2 * Metric.diam Ω ^ 2`.

## Source & Attribution

- **Title**: *Refined Qualitative Properties of Euclidean Heat Content*
- **Author**: Yi C. Huang (School of Mathematical Sciences, Nanjing Normal University)
- **Copyright**: Copyright © 2025 Yi C. Huang (retained under CC BY 4.0; LaTeX template header `Copyright by Yi HUANG`)
- **Source**: [https://arxiv.org/abs/2504.19217v1](https://arxiv.org/abs/2504.19217v1) (`arXiv:2504.19217v1`, staged 2025-04-27 source `Hua-RefinedHeatContent.ltx`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical summary [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), full legal code [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided "as-is" and without warranties of any kind, as set forth in Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2504_19217/` and the accompanying documentation (`README.md`) are an AI-generated formalization adapted from the source preprint `arXiv:2504.19217v1`, translating its definitions, theorems, proofs, and repaired statements into Lean 4. No endorsement by, or affiliation with, the original author or copyright holder is implied.

## Mathematical Scope & Summary of Results

All declarations live in `namespace Papers.arxiv_2504_19217` over a finite-dimensional real inner product space `E` with Borel measure `volume` (instantiated to `EuclideanSpace ℝ (Fin m)` for $\mathbb{R}^m$). Every theorem in this directory is proved under standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), with no imported megatheorems or open-conjecture hypotheses:

1. **Heat content and $L^2$ semigroup representation (`Basic.lean`)**:
   - Defines Euclidean heat content `heatContent Ω t` as $\int_\Omega \int_\Omega K_t(x - y)\,dy\,dx$ for $t > 0$ and $|\Omega|$ for $t \le 0$, proves $L^2$-symmetry of `TauCeti.heatSemigroup`, and establishes `(e:form)`:
     $$H_\Omega(2t) = \langle e^{2t\Delta}\chi_\Omega, \chi_\Omega \rangle_{L^2} = \langle e^{t\Delta}\chi_\Omega, e^{t\Delta}\chi_\Omega \rangle_{L^2},$$
     together with nonnegativity, the volume bound $H_\Omega(t) \le |\Omega|$, and continuity on $[0, \infty)$.
2. **Time derivatives, `(e:convexkey)`, monotonicity, convexity, and log-convexity (`Derivatives.lean`)**:
   - Establishes `(e:kernel)` for $\partial_t K_t$, the exact second-derivative polynomial `heatKernelSecondPoly`, differentiation under the integral sign for $H_\Omega'$ and $H_\Omega''$ on $(0, \infty)$, $\Delta(e^{t\Delta}\chi_\Omega)(x) = \int_\Omega \partial_t p_t(x,y)\,dy$, and `(e:convexkey)`:
     $$\frac{d^2}{dt^2} H_\Omega(2t) = 4 \int_E \bigl(\Delta(e^{t\Delta}\chi_\Omega)(z)\bigr)^2\,dz.$$
   - Proves $H_\Omega'(t) \le 0$, $H_\Omega''(t) \ge 0$, $H_\Omega'''(t) \le 0$, monotonicity and convexity of $H_\Omega$ on $[0, \infty)$, monotonicity of $H_\Omega'$ and $H_\Omega''$ on $(0, \infty)$, and semigroup Cauchy–Schwarz log-convexity $(H_\Omega'(t))^2 \le H_\Omega''(t) H_\Omega(t)$.
3. **First-order refinement, heat-content lower bound, $m = 1$ verbatim bounds, and sharp general-$m$ repairs (`Estimates.lean`)**:
   - Proves `(e:key)`, the first-order decay inequality `(e:firstorderineq)` ($H_\Omega'(t) \le -\frac{2m-1}{4}\frac{H_\Omega(t)}{t}$ for $t \ge \mathrm{diam}(\Omega)^2$), its quantitative improvement over van den Berg–Gittins `[BG24]`, and the Gaussian lower bound `(e:lowerHeatContent)` ($H_\Omega(t) \ge e^{-1/8}|\Omega|^2/(4\pi t)^{m/2}$ for $t \ge 2\,\mathrm{diam}(\Omega)^2$).
   - Proves `(e:main1)`, `(e:main2)`, `(e:main3)`, `(e:main3small)`, and `(e:main2small)` **verbatim** in dimension $m = 1$ (making `0 < t` explicit on the small-time derivative bounds).
   - Because the preprint's coefficient $((2m-1)/2)^2$ in `(e:main1)` exceeds the large-time asymptote $m(m+2)/4$ when $m \ge 2$ (see `## Formalization Notes`), `Estimates.lean` establishes for **all** $m \ge 1$:
     - the semigroup log-convexity bound $H_\Omega''(t) \ge \bigl(\frac{2m-1}{4}\bigr)^2 \frac{H_\Omega(t)}{t^2}$ for $t \ge \mathrm{diam}(\Omega)^2$;
     - the `[BG24]` second-order bound $H_\Omega''(t) \ge \frac{4m^2+4m-7}{16}\frac{H_\Omega(t)}{t^2}$ for $t \ge \mathrm{diam}(\Omega)^2$;
     - the sharp second-order kernel bound $H_\Omega''(t) \ge \frac{16m^2+24m-15}{64}\frac{H_\Omega(t)}{t^2}$ for $t \ge 2\,\mathrm{diam}(\Omega)^2$, its downstream analogues of `(e:main2)`, `(e:main3)`, `(e:main3small)`, and `(e:main2small)`, and strict convexity of $H_\Omega$ on $[0, \infty)$ for every nonempty open bounded $\Omega$ when $m \ge 1$.
4. **Dimension $m \ge 2$ and $m \ge 3$ counterexamples (`Counterexamples.lean`)**:
   - Proves that `(e:main1)` (and its $2t$ form) fails for every nonempty open bounded $\Omega \subset \mathbb{R}^m$ with $m \ge 2$ at every $t \ge 2\,\mathrm{diam}(\Omega)^2$, that `(e:main2)` and `(e:main3)` fail for every nonempty open bounded $\Omega \subset \mathbb{R}^m$ with $m \ge 3$ at every $t \ge 2\,\mathrm{diam}(\Omega)^2$ (with unit-ball witnesses at $t = 8$ also refuting `(e:main2small)` and `(e:main3small)`), and that in dimension $m = 2$, `(e:main2)`, `(e:main3)`, `(e:main2small)`, and `(e:main3small)` fail on `twoBallOmega = B(0, 1/20) ∪ B(e_0, 1/20)` at $t = 2\,\mathrm{diam}(\Omega)^2$.

## Module Mapping

| Source Material (`Hua-RefinedHeatContent.ltx`) | Lean Module | Key Declarations (`Papers.arxiv_2504_19217`) |
|:--- |:--- |:--- |
| Definitions of $H_\Omega(t)$, $p_t(x,y)$, $e^{t\Delta}f$, $(f,g)$, `(e:form)`, continuity on $[0, \infty)$ (lines 347–367) | `Papers/arxiv_2504_19217/Basic.lean` | `heatContent`, `indicatorLp`, `inner_heatSemigroup_realOperator_eq`, `heatContent_eq_inner_heatSemigroup`, `heatContent_two_mul_eq_inner_heatSemigroup_sq`, `continuousOn_heatContent` |
| `(e:convexkey)`, $\Delta(e^{t\Delta}\chi_\Omega)$, `(e:kernel)`, $H_\Omega' \le 0$, $H_\Omega'' \ge 0$, $H_\Omega''' \le 0$, monotonicity, convexity, log-convexity (lines 367–382, 437, 441) | `Papers/arxiv_2504_19217/Derivatives.lean` | `hasDerivAt_heatKernel_eq`, `heatKernelSecondPoly`, `hasDerivAt_heatContent`, `laplacian_heatKernel_convolution_indicator_eq`, `iteratedDeriv_two_mul_heatContent_two_mul_eq`, `iteratedDeriv_three_heatContent_nonpos`, `antitoneOn_heatContent`, `convexOn_heatContent`, `semigroup_logConvex_heatContent` |
| `(e:key)`, `(e:firstorderineq)`, `[BG24]` comparisons, `(e:lowerHeatContent)`, $m = 1$ verbatim `(e:main1)`–`(e:main2small)`, sharp general-$m$ repairs, strict convexity (lines 383–448) | `Papers/arxiv_2504_19217/Estimates.lean` | `deriv_heatKernel_le_of_diam_sq_le`, `deriv_heatContent_le_firstOrder`, `bg24FirstOrderCoeff_lt`, `heatContent_ge_lower`, `iteratedDeriv_two_heatContent_ge_semigroup`, `iteratedDeriv_two_heatContent_ge_bg24`, `iteratedDeriv_two_heatContent_ge_sharp`, `iteratedDeriv_two_heatContent_ge_sharp_volume`, `deriv_heatContent_le_sharp_volume`, `deriv_heatContent_le_sharp_small`, `iteratedDeriv_two_heatContent_ge_sharp_small`, `strictConvexOn_heatContent_of_isOpen`, `iteratedDeriv_two_heatContent_ge_of_finrank_one` |
| Counterexamples to `(e:main1)` ($m \ge 2$) and `(e:main2)`–`(e:main2small)` ($m = 2$ and $m \ge 3$) (lines 401–408, 429–444) | `Papers/arxiv_2504_19217/Counterexamples.lean` | `iteratedDeriv_two_heatContent_lt_paperMain1`, `iteratedDeriv_two_heatContent_lt_paperMain2`, `paperMain3_rhs_lt_deriv_heatContent`, `not_paperMain1_ball_fin_two`, `ball_fin_three_not_paperMain2`, `twoBallOmega`, `twoBallOmega_not_paperMain2`, `twoBallOmega_not_paperMain3`, `twoBallOmega_not_paperMain2small`, `twoBallOmega_not_paperMain3small` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --root Papers
```
