# On the Stability Barrier of Hermite Type Discretizations of Advection Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xianyi Zeng, *"On the Stability Barrier of Hermite Type Discretizations of
Advection Equations"* (`arXiv:2505.05792`, `arXiv:2505.05792v1`, 2025-05-09), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following discrepancies in compiled statements or intermediate proof expressions of Xianyi Zeng,
*"On the Stability Barrier of Hermite Type Discretizations of Advection Equations"*
(`arXiv:2505.05792`, `arXiv:2505.05792v1`, 2025-05-09) were identified during formalization, verified
with Lean counterexamples on the paper's carriers, and paired with repaired proofs.

1. **`section_prelim.tex`, lines 151 and 155 (Eq. (2.12)) — Nodal weight `\beta_{-3}` in the eighth-order `(7, 0)` benchmark**
   - **Compiled source (`arXiv:2505.05792v1`)**: For `(l, r, l', r') = (4, 0, 3, 0)`, Eq. (2.12)
     (line 151) prints the nodal derivative sum as
     `\frac{8u_{j-3} + 108u_{j-2} + 144u_{j-1} + 47u_j}{6h}` (`\beta_{-3} = 8 / 6 = 4 / 3`), and
     line 155 prints the corresponding real part of the Fourier symbol as
     `\mathrm{Re}\,H(\theta) = \frac{16}{3}\cos^3\theta + 36\cos^2\theta + 20\cos\theta - \frac{61}{6}`.
   - **Note**: By Lemma 2.3 (Eq. (2.9d)), at `(l, r, l', r') = (4, 0, 3, 0)`
     and `\nu = -3`,
     $$\beta_{-3} = \frac{2}{3}\binom{4}{1}\binom{0}{0}\binom{3}{0}\binom{0}{0} = \frac{8}{3} = \frac{16}{6}.$$
     Using `\beta_{-3} = 8 / 6 = 4 / 3` violates consistency `G(0) + H(0) = 0`, whereas the true
     weight `\beta_{-3} = 16 / 6 = 8 / 3` restores `G(0) + H(0) = 0` and gives
     `\mathrm{Re}\,H(\theta) = \frac{32}{3}\cos^3\theta + 36\cos^2\theta + 16\cos\theta - \frac{61}{6}`
     (keeping `\mathrm{Re}\,H(\pi / 2) = -61 / 6 < 0`, so `(7, 0)` remains unstable).
   - **Lean counterexample**: `Papers.arxiv_2505_05792.hv70_printed_weight_inconsistent` in
     [Preliminaries.lean](Papers/arxiv_2505_05792/Preliminaries.lean).
   - **Formalized statement**: `Papers.arxiv_2505_05792.hvSymbolH_70_re` and
     `Papers.arxiv_2505_05792.hvUnstable_70` in [Preliminaries.lean](Papers/arxiv_2505_05792/Preliminaries.lean).

2. **`section_bar.tex`, lines 111–114 (Section 3.1) and `app_sqrt.tex`, lines 16–19, 42–45, and 68–71 (Appendix B) — Direction of the trapezoidal bound on `j ↦ ln(1 + k / (t + j))`**
   - **Compiled source (`arXiv:2505.05792v1`)**: In the proof of Theorem 3.1,
     `section_bar.tex` line 113 asserts
     $$2\left[\ln\left(1+\frac{k}{t+1}\right)+\cdots+\ln\left(1+\frac{k}{t+k}\right)\right] \ge k\ln\left(1+\frac{k}{t+1}\right)+k\ln\left(1+\frac{k}{t+k}\right)$$
     (and analogously in `app_sqrt.tex` lines 18, 44, and 70 for Cases 2–4), citing concavity of
     `\ln(1 + x)`.
   - **Note**: For `k > 0`, the function `x ↦ \ln(1 + k / x)` on `(0, \infty)` has second
     derivative `1 / x^2 - 1 / (x + k)^2 > 0` and is therefore strictly convex, so the trapezoidal
     average exceeds the sum and the displayed inequality reverses for `k ≥ 3`.
   - **Lean counterexample**: `Papers.arxiv_2505_05792.thm_bar_sqrt_jensen_counterexample` in
     [GeneralBarrier.lean](Papers/arxiv_2505_05792/GeneralBarrier.lean) verifies the reversal at `t = 2, k = 3`
     (`m = 6 ≤ 2 t + 3`).
   - **Amended proof**: Theorem 3.1 holds unchanged (`Papers.arxiv_2505_05792.hv_general_stability_barrier`
     and `hv_stability_barrier_case1`–`hv_stability_barrier_case4` in
     [GeneralBarrier.lean](Papers/arxiv_2505_05792/GeneralBarrier.lean)) by applying the elementary bound `2^x ≤ 1 + x` for
     `x ∈ [0, 1]` directly to each summand `\ln(1 + k / (t + j))`.

3. **`section_bar.tex`, lines 270, 322, 465, 486 (Sections 3.2–3.3, Table 3.1) — Continuous stencil parameterization for even `L` and odd `R`**
   - **Compiled source (`arXiv:2505.05792v1`)**: Line 270 pairs `(L, R) = (2t + 2m + 2, 2t)` with
     `(l, r, l', r') = (t + m + 2, t + 1, t + m, t)`, and Table 3.1 (line 322)
     together with Items 7–8 (lines 465, 486) use `(t + 4, t + 1, t + 2, t)` and
     `(t + 5, t + 1, t + 3, t)` for `L - R ∈ {5, 7}`.
   - **Note**: Those quadruples have `l - l' = 2`, whereas Section 2.1 defines continuous
     stencils by `l' ≤ l ≤ l' + 1` and `r' ≤ r ≤ r' + 1` (`L = l + l'`, `R = r + r'`). For even `L`
     and odd `R`, `(L, R) = (2t + 2m + 2, 2t + 1)` corresponds to the unique continuous stencil
     `(l, r, l', r') = (t + m + 1, t + 1, t + m + 1, t)` (with `L - R = 2m + 1`).
   - **Lean counterexamples**: `Papers.arxiv_2505_05792.not_isContinuousStencil_paper_5` and
     `Papers.arxiv_2505_05792.not_isContinuousStencil_paper_7` in
     [SmallBiasBarrier.lean](Papers/arxiv_2505_05792/SmallBiasBarrier.lean).
   - **Amended statements**: Both the printed quadruple `(t + m + 2, t + 1, t + m, t)`
     (`re_hvSymbolH_paper_tilde`, `re_hvSymbolH_pi_5_tilde`, `re_hvSymbolH_pi_7_tilde`) and the
     continuous quadruple `(t + m + 1, t + 1, t + m + 1, t)` (`re_hvSymbolH_even_odd`,
     `re_hvSymbolH_pi_5_even_odd`, `re_hvSymbolH_pi_7_even_odd`, `thm_bar_pi`,
     `thm_bar_pi_continuous`) are proved in [CombinatorialReH.lean](Papers/arxiv_2505_05792/CombinatorialReH.lean) and
     [SmallBiasBarrier.lean](Papers/arxiv_2505_05792/SmallBiasBarrier.lean).

4. **`section_bar.tex`, lines 411, 415, 459, 480 (Section 3.3) — Rational coefficient expressions in Items 4, 6, and 7 of the proof of Theorem 3.2**
   - **Compiled source (`arXiv:2505.05792v1`)**:
     - Item 4 (lines 411, 415) prints `\check{q}_{t,3;1} = \frac{6(2t+5)(3t^2+15t+17)}{(t+1)(t+2)^2(t+3)^2(t+4)}`
       and `\binom{2t+7}{t+3}^2 \mathrm{Re}\,H(\pi) = -\frac{2(2t+5)(3t^2+27t+58)}{(t+1)(t+2)(t+3)(t+4)}\binom{2t+7}{t+3}`.
     - Items 6 and 7 (lines 459, 480) print `(2t + 5)^2` in the numerators of `\mathrm{Re}\,H(\pi)`.
   - **Note**: Expanding `\check{Q}_{t,3}(x)` and evaluating the fourth- and sixth-order
     binomial cosine derivatives at `\theta = \pi` gives
     `\check{q}_{t,3;1} = \frac{2(2t+5)(10t^2+50t+57)}{(t+1)(t+2)^2(t+3)^2(t+4)} > 0` and
     `\mathrm{Re}\,H(\pi) = -\frac{4(t+5)(2t+5)(2t+7)}{(t+1)(t+2)(t+3)(t+4)}\binom{2t+7}{t+3}^{-1} < 0`
     in Item 4, and `(t + 5)(2t + 5)` in place of `(2t + 5)^2` in Items 6 and 7. All three
     `\mathrm{Re}\,H(\pi)` expressions remain strictly negative for every `t ≥ 0`, so Theorem 3.2
     holds unchanged.
   - **Lean counterexamples**: `checkEvenPoly_three_coeff_two_printed_ne`,
     `re_hvSymbolH_pi_6_odd_printed_ne`, `re_hvSymbolH_pi_7_odd_printed_ne`, and
     `re_hvSymbolH_pi_5_tilde_printed_ne` in [SmallBiasBarrier.lean](Papers/arxiv_2505_05792/SmallBiasBarrier.lean).
   - **Amended statements**: `checkEvenPoly_three_coeff_two`, `re_hvSymbolH_pi_6_odd`,
     `re_hvSymbolH_pi_7_odd`, `re_hvSymbolH_pi_5_tilde`, and `thm_bar_pi` in
     [SmallBiasBarrier.lean](Papers/arxiv_2505_05792/SmallBiasBarrier.lean).

5. **`section_hermite.tex`, lines 116, 122, 168–169, 178 (Section 4) — Normalization exponent and factor in the conservative HWENO trace calculation**
   - **Compiled source (`arXiv:2505.05792v1`)**: Line 122 writes
     $$c_k = \frac{\binom{l+r}{l+k}^2}{\sum_{\nu=-l}^r \binom{l+r}{l+\nu}\binom{l+r}{r-\nu}} = \binom{2l+2r}{l+r}^{-2}\binom{l+r}{l+k}^2,$$
     carrying `\binom{4t+6}{2t+3}^{-2}` into lines 168–169, 178, and 187–188, and printing factor `4`
     in line 169 (`2^{4n+2}` in line 178); line 116 also prints `(w_{j+k} - w_j)` and `a_k b_0` for
     `(u_{j+k} - u_j)` and `c_k b_0` (whereas lines 133–134 use the intended `u` and `c_k b_0`).
   - **Note**: By Chu–Vandermonde, `\sum_{\nu=-l}^r \binom{l+r}{l+\nu}\binom{l+r}{r-\nu} = \binom{2l+2r}{l+r}`
     to the first power, so `c_k = \binom{2l+2r}{l+r}^{-1}\binom{l+r}{l+k}^2`; with exponent `-2`,
     `\sum_{k=-l}^r c_k = \binom{2l+2r}{l+r}^{-1} \ne 1` whenever `l + r ≥ 1`. Furthermore, pairing
     `H_{t+3+k}` and `H_{t-k}` in `\mathrm{Re}\sum c_k \zeta_k e^{ik\pi}` gives factor `2` rather
     than `4` in line 169 (`2^{4n+1} = 2^{4t+5}` in line 178, and `2^{4t+6}` after multiplying by the
     outer factor `2` in `2\sum c_k \zeta_k e^{ik\pi}`). Since `\binom{4t+6}{2t+3} > 0`, strict
     negativity `\mathrm{Re}\,\tilde{H}(\pi) < 0` in Theorem 4.1
     is unaffected.
   - **Lean counterexample**: `Papers.arxiv_2505_05792.hwenoWeight_printed_exponent_ne_one` in
     [HermiteWeno.lean](Papers/arxiv_2505_05792/HermiteWeno.lean).
   - **Amended statements**: `sum_hwenoWeight_eq_one` and
     `sum_alternating_hwenoWeight_mul_harmonic_upwind` in
     [HermiteWenoWeights.lean](Papers/arxiv_2505_05792/HermiteWenoWeights.lean), and `hweno_semi_v_eq`,
     `hwenoTraceSymbol_upwind_pi_re`, and `thm_hermite_weno_instab` in
     [HermiteWeno.lean](Papers/arxiv_2505_05792/HermiteWeno.lean).

6. **`app_rev.tex`, line 120 (Eq. (A.7)) — Sign of the linear `S(z)` term in the hybrid-variable error expansion**
   - **Compiled source (`arXiv:2505.05792v1`)**: Substituting `e^{-i\theta} = 1 + z` (`z \to 0`) and
     `S(z) = (1 + z)^r \ln(1 + z)` into `i\theta = \frac{F(\theta)}{i\theta} + H(\theta) + O(\theta^{p+1})`
     prints
     $$[S(z)]^2 = S(z)\sum_{k=-l'}^{r'} \beta_k (1 + z)^{r - k} + \sum_{k=-l}^r \Delta\alpha_k (1 + z)^{2r - k} + O(z^{p + 2}).$$
   - **Note**: Under `e^{-i\theta} = 1 + z` (`z \to 0`), `i\theta = -\ln(1 + z)`, so
     `(1 + z)^r (i\theta) = -S(z)`. Multiplying `i\theta = \frac{F(\theta)}{i\theta} + H(\theta) + O(\theta^{p+1})`
     by `i\theta (1 + z)^{2r}` gives `[S(z)]^2` on the left-hand side and
     `-S(z)\sum_{k=-l'}^{r'} \beta_k (1 + z)^{r - k} + \sum_{k=-l}^r \Delta\alpha_k (1 + z)^{2r - k} + O(z^{p + 2})`
     on the right-hand side (with a minus sign on the linear `S(z)` term).
   - **Lean counterexample**: `Papers.arxiv_2505_05792.hv_error_algebraic_relation_sign_counterexample`
     in [AppendixReview.lean](Papers/arxiv_2505_05792/AppendixReview.lean) on the third-order continuous stencil
     `(l, r, l', r') = (2, 0, 1, 0)`.
   - **Formalized statement**: `Papers.arxiv_2505_05792.hv_error_algebraic_relation` in
     [AppendixReview.lean](Papers/arxiv_2505_05792/AppendixReview.lean).

7. **`section_bar.tex`, lines 37–52 (Lemma 3.4) — Nontriviality hypothesis and upper index bound in the trigonometric polynomial coefficient bound**
   - **Compiled source (`arXiv:2505.05792v1`)**: Lemma 3.4 states that if
     `C(\theta) = \sum_{k=0}^n c_k \cos(k\theta)` is non-negative for `0 \le \theta \le \pi`, then
     `|c_k| < 2c_0` for all `1 \le k \le m`.
   - **Note**: The upper index `m` in `1 \le k \le m` is a typographical error for the polynomial
     degree `n` (`1 \le k \le n`). Furthermore, the strict inequality `|c_k| < 2c_0` requires `C` not
     to be identically zero (equivalently `0 < c_0`, since for `C \equiv 0` one has `|c_k| = 0 = 2c_0`).
     This nontriviality assumption holds in the proof's intended application to `\mathrm{Re}\,H(\theta)`
     (since `0 < \beta_0` for upwind stencils).
   - **Formalized statements**: `Papers.arxiv_2505_05792.trigPoly_abs_coeff_lt_two_mul_const`
     (assuming `0 < c 0`), `Papers.arxiv_2505_05792.trigPoly_abs_coeff_lt_two_mul_const_of_ne_zero`
     (assuming `∃ θ₀ ∈ [0, π], Real.cosPolyEval n c θ₀ ≠ 0`), and
     `Papers.arxiv_2505_05792.reHSymbolCoeff_abs_lt_two_mul_const`, all for `1 ≤ k ≤ n` in
     [GeneralBarrier.lean](Papers/arxiv_2505_05792/GeneralBarrier.lean).

## Source & Attribution

- **Title**: *On the Stability Barrier of Hermite Type Discretizations of Advection Equations*
- **Author(s)**: Xianyi Zeng
- **Copyright**: Copyright © 2025 Xianyi Zeng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.05792 (`arXiv:2505.05792`, `arXiv:2505.05792v1`, 2025-05-09); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Formalizes all mathematical sections of `arXiv:2505.05792v1` — Section 2 (`section_prelim.tex`), Section 3 (`section_bar.tex`, §§3.1–3.4), Section 4 (`section_hermite.tex`), and Appendices A–D (`app_rev.tex`, `app_sqrt.tex`, `app_comb.tex`, `app_harm.tex`; Section 5 `section_concl.tex` consists of concluding remarks without additional definitions or theorems). The open stability barrier conjecture (Conjecture 2.4) is formalized as a `Prop` predicate (`Papers.arxiv_2505_05792.HvStabilityBarrierConjecture`). Minor source typographical and intermediate proof discrepancies repaired during formalization are documented with Lean counterexamples in `## Formalization Notes`.

## Module Overview

### Paper Modules (`Papers/arxiv-2505.05792/`)

| Source section | Lean module | Main declarations |
|:--- |:--- |:--- |
| §2.1–§2.3 Preliminaries, optimal-order HV DDO, benchmarks & conjecture | [Preliminaries.lean](Papers/arxiv_2505_05792/Preliminaries.lean) | `IsContinuousStencil`, `stencilFromPair`, `stencilFromPair_unique`, `hvFourierMatrix`, `isHvStable_iff_frank`, `hvSymbolH_zero_pos_iff_upwind`, `hvDDO_optimal_order`, `hvDDO_weights_unique`, `hvStable_43`, `hvUnstable_52`, `hvUnstable_70`, `hvStable_30`, `HvStabilityBarrierConjecture` |
| §3.1 & Appendix B General square-root stability barrier | [GeneralBarrier.lean](Papers/arxiv_2505_05792/GeneralBarrier.lean) | `trigPoly_abs_coeff_lt_two_mul_const`, `reHSymbolCoeff`, `hvSymbolH_re_eq_cosPolyEval`, `hv_stability_barrier_case1`–`hv_stability_barrier_case4`, `hv_general_stability_barrier`, `hv_general_stability_barrier_pair`, `not_isHvStable_of_barrier_violated` |
| §3.2, §3.4 & Appendix C Binomial trigonometric sums & $Z_{p,q}$ | [BinomialCosineSums.lean](Papers/arxiv_2505_05792/BinomialCosineSums.lean) | `intChoose`, `binomialCosSum`, `binomialSinSum`, `symmBinomialCosSum`, `orderedTupleSqDiffSum`, `orderedTupleSqDiffSum_succ`, `tendsto_orderedTupleSqDiffSum_div_pow` |
| §3.2 & Appendix C Combinatorial representations of $\mathrm{Re}\,H(\theta)$ | [CombinatorialReH.lean](Papers/arxiv_2505_05792/CombinatorialReH.lean) | `symmBinomialCosSum_alt`, `symmBinomialCosSum_secondDeriv`, `re_hvSymbolH_even_even`, `re_hvSymbolH_odd_odd`, `re_hvSymbolH_odd_even`, `re_hvSymbolH_paper_tilde`, `re_hvSymbolH_even_odd`, `re_hvSymbolH_m_one_nonneg` |
| §3.3 Small-bias stability barrier ($4 \le L - R \le 7$) | [SmallBiasBarrier.lean](Papers/arxiv_2505_05792/SmallBiasBarrier.lean) | `re_hvSymbolH_pi_4_even`, `re_hvSymbolH_pi_6_even`, `re_hvSymbolH_pi_4_odd`, `re_hvSymbolH_pi_6_odd`, `re_hvSymbolH_pi_5_odd`, `re_hvSymbolH_pi_7_odd`, `re_hvSymbolH_pi_5_tilde`, `re_hvSymbolH_pi_7_tilde`, `re_hvSymbolH_pi_5_even_odd`, `re_hvSymbolH_pi_7_even_odd`, `thm_bar_pi`, `thm_bar_pi_continuous` |
| §3.4 Asymptotic stability barrier ($t \to \infty$) | [AsymptoticBarrier.lean](Papers/arxiv_2505_05792/AsymptoticBarrier.lean) | `tendsto_mul_coeff_symmEvenPoly`, `tendsto_orderedTupleSqDiffSum_nat`, `tendsto_mul_choose_re_hvSymbolH_pi`, `thm_bar_asymp_pos`, `thm_bar_asymp_neg`, `thm_bar_asymp`, `thm_bar_asymp_exists` |
| §4 Conservative HWENO baseline weights & trace symbol | [HermiteWenoWeights.lean](Papers/arxiv_2505_05792/HermiteWenoWeights.lean) | `hwenoWeight`, `sum_hwenoWeight_eq_one`, `sum_hwenoWeight_mul_stencilHarmonicDiff_eq_zero`, `hwenoTraceSymbol`, `hwenoTraceSymbol_eq`, `hvSymbolH_upwind_pi_re`, `hwenoTraceSymbol_re_pi_neg` |
| §4 & Appendix D Conservative HWENO reconstruction & Theorem 4.1 | [HermiteWeno.lean](Papers/arxiv_2505_05792/HermiteWeno.lean) | `balancedHermiteFirst`, `balancedHermiteSecond`, `hvCellDiffWeight_eq_secondDeriv_balanced`, `hvNodeWeight_eq_secondDeriv_balanced`, `hwenoReconstructPoly`, `hwenoReconstructPoly_cell_avg`, `hwenoReconstructPoly_deriv_avg`, `hweno_semi_u_eq`, `hweno_semi_v_eq`, `hwenoPeriodicBlochMode`, `hermite_harmonic_identity`, `sigma_creative_telescoping_recurrence`, `thm_hermite_weno_instab` |
| Appendix A Order stars & integral-form error functions | [AppendixReview.lean](Papers/arxiv_2505_05792/AppendixReview.lean) | `fdmSymbol`, `fdmOrderStar`, `fdmOrderStar_disjoint_imagAxis_of_stable`, `hvRiemannSurface`, `hvOrderStar`, `mem_hvRiemannSurface_unique_iff`, `iteratedDeriv_one_add_pow_mul_log`, `hv_error_algebraic_relation` |

### Reusable `PaperLib` Prerequisites

- `PaperLib.Analysis.Fourier.CosinePolynomial`: Fourier cosine polynomial coefficient integral formulas and the Gluchoff–Hartmann strict inequality $|c_k| < 2 c_0$ for positive cosine polynomials.
- `PaperLib.Combinatorics.Enumerative.AlternatingHarmonic`: alternating squared-binomial harmonic identity $\sum_{k=0}^{2n+1} (-1)^k H_k \binom{2n+1}{k}^2 = (-1)^{n+1} 2^{4n} (n!)^2 / (2n+1)!$.
- `PaperLib.NumericalAnalysis.FiniteDifference.HermiteInterpolation`: unbalanced two-set univariate Hermite interpolation, bridge to `Polynomial.hermiteInterpolant`, and closed-form origin second derivatives on integer stencils.
- `PaperLib.NumericalAnalysis.FiniteDifference.HybridVariable`: optimal-order hybrid-variable difference operators, polynomial exactness, Taylor truncation error bounds, Fourier symbols, and Frank's complex quadratic Hurwitz criterion.
