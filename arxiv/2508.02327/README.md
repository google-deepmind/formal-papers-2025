# Some Inequalities for the Beta Function and Its Ratios (`arXiv:2508.02327v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jean-Marcel T. Dje, Eyram A. K. Schwinger, and Benoit F. Sehba,
*Some inequalities for the beta function and its ratios* (`arXiv:2508.02327v3`,
`1_Revision_2_bis_final.tex`).

## Formalization Notes

This note records five statement discrepancies identified while formalizing Jean-Marcel T. Dje,
Eyram A. K. Schwinger, and Benoit F. Sehba, *Some inequalities for the beta function and its
ratios* (`arXiv:2508.02327v3`, `1_Revision_2_bis_final.tex`), together
with formal counterexamples and amended statements.

### 1. Endpoint Integrability Conditions in the Generating Lemma (Lemma 2.1)

- **Source location**: `1_Revision_2_bis_final.tex`, Lemma 2.1 (equation (10), lines 302–306).
- **Note**: The lemma assumes only that `k` is a positive integer, `h, l ∈ ℝ`, and `x, y > 0`, asserting
  $$\int_0^1 t^{x + k - l - 1}(1 - t)^{y - h}\,dt + (x + k - l)\int_0^1 t^{x + k - l - 1}(1 - t)^{y - h}\ln t\,dt = (y - h)\int_0^1 t^{x + k - l}(1 - t)^{y - h - 1}\ln t\,dt.$$
  Without endpoint convergence conditions, the improper integrals on `[0, 1]` can diverge at `t = 0` (when `x + k - l ≤ 0`) or at `t = 1` (when `y - h ≤ -1`).
- **Counterexamples**:
  - `Papers.arxiv_2508_02327.generating_lemma_lhs_not_integrable` (`Papers/arxiv_2508_02327/ErrataCounterexamples.lean`): at `(k, h, l, x, y) = (1, 0, 2, 1, 1)`, all stated hypotheses `0 < k`, `0 < x`, `0 < y` (as well as `-1 < y - h`) hold, but the first integral has integrand `t⁻¹ (1 - t)` and is not interval-integrable on `[0, 1]`.
  - `Papers.arxiv_2508_02327.generating_lemma_rhs_not_integrable` (`Papers/arxiv_2508_02327/ErrataCounterexamples.lean`): at `(k, h, l, x, y) = (1, 2, 1, 1, 1)`, `0 < k`, `0 < x`, `0 < y`, and `0 < x + k - l` all hold, but the right-hand integral has integrand `t (1 - t)⁻² log t` and is not interval-integrable on `[0, 1]`.
- **Formalization repair**: `Papers.arxiv_2508_02327.generating_lemma` (`Papers/arxiv_2508_02327/RatioBounds.lean`) includes the sharp convergence hypotheses `0 < x + (k : ℝ) - l` and `-1 < y - h`, which hold in every specialization used in the paper (`l ∈ {0, k}`, `h ∈ {0, 1}`, and `y > 0` or `y > 1`).

### 2. Upper-Bound Comparison Threshold for `y ≥ 2` (Lemma 2.3(c))

- **Source location**: `1_Revision_2_bis_final.tex`, Lemma 2.3 item (c) (equation (20), lines 376–377, and proof line 406).
- **Note**: Item (c) asserts that for `0 < a < b < y / (y - 2)` and `y ≥ 2`,
  $$\left(\frac{b + y}{a + y}\right)^{1 - y}\left(\frac{a}{b}\right) < \frac{b^b(a + y)^{a + y}}{a^a(b + y)^{b + y}}.$$
  At `y = 2`, the upper threshold `y / (y - 2)` divides by zero (while the inequality actually holds for all `0 < a < b` when `0 < y ≤ 2`). For `y > 2`, `x₀ = y / (y - 2)` is the root of `f''(x) = 0` for `f(x) = (x + 1) ln(x / (x + y))`, not a root of `f'`; in fact,
  $$f'\!\left(\frac{y}{y - 2}\right) = 2 - \frac{4}{y} - \ln(y - 1) < 0 \quad \text{for all } y > 2,$$
  so `f'` changes sign strictly inside `(0, y / (y - 2))` and the inequality reverses for `b` sufficiently close to `y / (y - 2)`.
- **Counterexamples**:
  - `Papers.arxiv_2508_02327.compare1c_counterexample` (`Papers/arxiv_2508_02327/ErrataCounterexamples.lean`): at `(a, b, y) = (1, 3 / 2, 5)`, we have `2 < y` and `0 < 1 < 3 / 2 < 5 / 3 = y / (y - 2)`, yet the inequality reverses strictly.
  - `Papers.arxiv_2508_02327.compare1c_deriv_neg_at_threshold` (`Papers/arxiv_2508_02327/ErrataCounterexamples.lean`): proves `f'(y / (y - 2)) < 0` for every `2 < y`.
- **Formalization repair**: `Papers.arxiv_2508_02327.compare1_main1_upper_lt_from_of_le_two` (`Papers/arxiv_2508_02327/BoundComparisons.lean`) proves the strict inequality for all `0 < a < b` whenever `0 < y ≤ 2`, and `Papers.arxiv_2508_02327.compare1_main1_upper_lt_from_of_two_lt` proves it for `2 < y` and `0 < a < b` under the sharp condition `0 ≤ Real.log (b / (b + y)) + 1 / b + (y - 1) / (b + y)` (`0 ≤ f'(b)`), which is witnessed to be non-vacuous for every `2 < y` by `Papers.arxiv_2508_02327.compare1_two_lt_deriv_pos` and `Papers.arxiv_2508_02327.compare1_two_lt_nonempty`.

### 3. Exponent of `(b + y) / (a + y)` in the Concave-Tangent Upper Bound (Theorem 2.12)

- **Source location**: `1_Revision_2_bis_final.tex`, Theorem 2.12 (equation (41), lines 594–601, and proof lines 614–618).
- **Note**: In the proof of Theorem 2.12, rewriting
  $$B(x, y + 1) + x\,\partial_x B(x, y + 1) = \frac{y}{x + y}\,B(x, y)\!\left(\frac{y}{x + y} + x(\Psi(x) - \Psi(x + y))\right)$$
  and dividing by `x * (y / (x + y)) * B(x, y)` yields the partial-fraction term `y / (x (x + y)) = 1 / x - 1 / (x + y)`. Moving this term to the right-hand side gives `+ 1 / (x + y)` in equation (43) (matching equation (48) on line 671) rather than `+ y / (x + y)` on line 617. Integrating from `a` to `b` therefore produces the factor `(b + y) / (a + y)` with exponent `1` rather than `((b + y) / (a + y)) ^ y`. When `0 < y < 1`, `((b + y) / (a + y)) ^ y < (b + y) / (a + y)`, making the unedited bound strictly smaller than `B(b, y) / B(a, y)`.
- **Counterexamples**:
  - `Papers.arxiv_2508_02327.main6_counterexample` (`Papers/arxiv_2508_02327/ErrataCounterexamples.lean`) and `Papers.arxiv_2508_02327.ratio_upper_exp_published_counterexample` (`Papers/arxiv_2508_02327/ExponentialBounds.lean`): at `(a, b, y) = (1, 2, 1 / 2)`, all hypotheses `0 < a < b` and `0 < y` hold, while the unedited upper bound is strictly less than `B(2, 1 / 2) / B(1, 1 / 2) = 2 / 3`.
- **Formalization repair**: `Papers.arxiv_2508_02327.ratio_upper_exp_opt` and `Papers.arxiv_2508_02327.ratio_upper_exp_param` (`Papers/arxiv_2508_02327/ExponentialBounds.lean`) state and prove the bound with the corrected factor `(b + y) / (a + y)` (and `Papers.arxiv_2508_02327.ratio_upper_exp_published_of_one_le` records that the unedited factor `((b + y) / (a + y)) ^ y` still yields a valid, weaker upper bound whenever `1 ≤ y`). With this repair, the bound strictly improves From–Ratnasingam's exponential upper bound for every `0 < a < b` and `0 < y` (`Papers.arxiv_2508_02327.ratio_upper_exp_opt_lt_from317`).

### 4. Upper-Bound Comparison Prose in Remark 2.16 (after Theorem 2.15)

- **Source location**: `1_Revision_2_bis_final.tex`, Remark 2.16 following Theorem 2.15 (lines 727–733, prose sentence on line 732).
- **Note**: Line 731 correctly displays
  $$\left(\frac{2b + 1}{2a + 1}\right)^{1/2}\left(\frac{a}{b}\right) < \left(\frac{a}{b}\right)^{1/2}$$
  for `1 < a < b`, but the concluding sentence on line 732 states that "the upper bound in (22) is better than the one in (50)". Because multiplying line 731 by `e^{a - b} > 0` shows that the upper bound of equation (50) is strictly smaller than that of equation (22), equation (50) actually provides the tighter upper bound as well as the tighter lower bound for `1 < a < b`.
- **Formal witness**: `Papers.arxiv_2508_02327.diag_upper_improved_lt` and `Papers.arxiv_2508_02327.diag_upper_bound_improved_lt` (`Papers/arxiv_2508_02327/BoundComparisons.lean`), valid for all `0 < a < b`.

### 5. Comparison of Guo–Qi and Alzer Digamma Upper Bounds (Section 4)

- **Source location**: `1_Revision_2_bis_final.tex`, Section 4 ("Further remarks"), line 881, comparing equation (62) (line 879) and equation (61) (line 877).
- **Note**: Line 881 asserts that the right-hand side of equation (62), `ln(x + e^{-γ}) - 1 / x`, is less than the right-hand side of equation (61), `ln x - 1 / (2x)`, for `x > 0`. While this holds for small `x > 0`, it reverses for large `x` because `e^{-γ} > 1 / 2` implies `ln(1 + e^{-γ} / x) > 1 / (2x)` for all sufficiently large `x`.
- **Counterexample**: `Papers.arxiv_2508_02327.guo_upper_gt_alzer_upper_counterexample` (`Papers/arxiv_2508_02327/ErrataCounterexamples.lean`) proves `Real.log x - 1 / (2 * x) < Real.log (x + Real.exp (-Real.eulerMascheroniConstant)) - 1 / x` at `x = 100`.

## Source & Attribution

- **Title**: *Some inequalities for the beta function and its ratios*
- **Author(s)**: Jean-Marcel T. Dje, Eyram A. K. Schwinger, Benoit F. Sehba
- **Copyright**: Copyright © 2026 Jean-Marcel T. Dje, Eyram A. K. Schwinger, Benoit F. Sehba (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.02327v3 (`arXiv:2508.02327v3`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized results**: All analytical definitions, integration-by-parts identities, pointwise logarithmic-derivative estimates, beta-ratio inequalities, diagonal beta-ratio inequalities, exponential-tangent bounds, analytical bound comparisons, beta-difference inequalities, and digamma-increment bounds in Sections 2 and 4 of `1_Revision_2_bis_final.tex`, together with concrete counterexamples and amended formulations for five statement discrepancies documented in [Formalization Notes](#formalization-notes). Sections 1 and 4 recall background bounds from prior literature (Theorems 1.1–1.9 and equations (4), (5), (61), (62), and (63)); their analytical comparison inequalities against the paper's bounds are proved in `BoundComparisons.lean` and `ExponentialBounds.lean`, while the background literature theorems themselves are external citations rather than proved in the paper.
- **Non-theorem illustrations**: The numerical evaluation tables in Section 3 (Tables 1–2) and the Python sign-plot script in Section 7 (Figure 1) are numerical and graphical illustrations rather than mathematical theorems and are not formalized.

## Module Map

- `Papers/arxiv_2508_02327.lean`: Root module re-exporting all paper modules.
- `Papers/arxiv_2508_02327/RatioBounds.lean`: Generating integration-by-parts identity (`generating_lemma`), pointwise logarithmic-derivative inequalities, two-sided beta-ratio bounds (`ratio_bounds_of_le_one`, `ratio_bounds_of_one_lt`, `ratio_bounds_one_le`, `ratio_upper_jensen_of_le_one`, `ratio_lower_jensen_of_one_lt`), and diagonal beta-ratio bounds (`diagonal_ratio_bounds`, `diagonal_ratio_bounds_improved`).
- `Papers/arxiv_2508_02327/BoundComparisons.lean`: Analytical comparisons between the paper's beta-ratio bounds and earlier bounds of From–Ratnasingam and Asare-Tuah et al. (`compare1_*`, `compare2_*`, `compare3_*`, `main1_upper_le_twoside1_upper`, `sub_one_div_lt_div`, `diag_upper_improved_lt`, `diag_upper_bound_improved_lt`).
- `Papers/arxiv_2508_02327/ExponentialBounds.lean`: Parametric and optimized exponential-tangent upper and lower bounds for beta ratios (`ratio_upper_exp_param`, `ratio_upper_exp_opt`, `ratio_upper_exp_published_of_one_le`, `ratio_lower_exp_param`, `ratio_lower_exp_opt`) and analytical comparisons with From–Ratnasingam's exponential upper bound (`ratio_upper_exp_opt_lt_from317`, `ratio_upper_exp_published_lt_from317_of_le_one`).
- `Papers/arxiv_2508_02327/DifferenceBounds.lean`: Convexity and concavity regimes of the beta integrand on `(0, 1)`, probability-density moments for `(-4 t log t) dt`, beta-difference bounds (`beta_diff_lower`, `beta_diff_upper`), and the deduced beta lower bound (`beta_lower_of_two_le`).
- `Papers/arxiv_2508_02327/DigammaBounds.lean`: Two-sided digamma-increment bounds for `Real.digamma (x + y) - Real.digamma x` and `Real.digamma (x + 1 / 2) - Real.digamma x` (`digamma_sub_bounds_of_le_one`, `digamma_sub_bounds_of_one_lt`, `digamma_add_half_sub_bounds`, `digamma_add_half_sub_bounds_refined`).
- `Papers/arxiv_2508_02327/ErrataCounterexamples.lean`: Concrete counterexamples on real-analytic and `ProbabilityTheory.beta` objects witnessing the statement discrepancies in [Formalization Notes](#formalization-notes) (`generating_lemma_lhs_not_integrable`, `generating_lemma_rhs_not_integrable`, `compare1c_counterexample`, `compare1c_deriv_neg_at_threshold`, `main6_counterexample`, `guo_upper_gt_alzer_upper_counterexample`).
- `PaperLib/Analysis/SpecialFunctions/BetaDeriv.lean`: Supporting real-variable derivatives of `ProbabilityTheory.beta` and `Real.digamma`, trigamma lower bound, logarithmic beta integrals on `[0, 1]`, and integration by parts (`MeasureTheory.integral_beta_log_ibp`).
