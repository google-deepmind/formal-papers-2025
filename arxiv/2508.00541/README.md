# Formalization of *A Distributionally Robust Optimization Approach to Quick Response Models under Demand Uncertainty* (`arXiv:2508.00541v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of the mathematical theory in `main.tex` (`arXiv:2508.00541v2`, updated 2026-02-11). Every lemma, proposition, and theorem in Sections 2–4 and Appendix A (1 Lemma, 6 Propositions, and 3 Theorems) is formally proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

## Formalization Notes

All notes below refer to `main.tex` (`arXiv:2508.00541v2`, dated `2026-02-11`), by Panayotis P. Papavassilopoulos, Grani A. Hanasusanto, and Yijie Wang.

---

### 1. Policy Domain `[yl, yu]` vs. `[d_yl, d_yu]` in Mean–MAD Reductions (Proposition 3.1 and Proposition 4.1)

- **Location**: `main.tex:517-525` (Eq. (4)), `main.tex:546-569` (Proposition 3.1, Eq. (7)), `main.tex:1147-1177` (proof), `main.tex:741-753` (Proposition 4.1).
- **Note**: The general DRO problem in Eq. (4) specifies the outer decision box as `x, q ∈ [yl, yu]`, and Proposition 4.1 retains `x, q ∈ [yl, yu]` in its LP display. However, the proofs of Proposition 3.1 (`main.tex:1148-1152`) and Proposition 4.1 (`main.tex:1377-1380`) assume `d_yl ≤ q ≤ x ≤ d_yu` (where `d_y = (1 - p) * y`) so that `Π(x, q, yl)` reduces to the first affine piece, `Π(x, q, yu)` reduces to the third affine piece, and `max (x - (1 + τ) d_yl) (-τ x) = x - (1 + τ) d_yl` and `max (x - (1 + τ) d_yu) (-τ x) = -τ x`.
  - When `yl = 0`, clamping any feasible `(x, q)` onto `[0, d_yu]` weakly increases profit pointwise on `[0, yu]`, so optimizing over `intervalPolicySet 0 yu` and over `meanMADCandidateSet p 0 μ yu` yields the same supremum (`sSup_worstCaseProfit_intervalPolicySet_zero_eq_meanMAD`).
  - When `0 < yl`, `d_yl = (1 - p) * yl < yl`, so candidate policies involving `d_yl` (or `d_yu < yl`) can lie strictly outside `[yl, yu]` and the optimal values on `intervalPolicySet yl yu` versus `demandPolicySet p yl yu` (or `meanMADCandidateSet p yl μ yu`) generally differ.
- **Counterexamples**:
  - `Papers.arxiv_2508_00541.meanMAD_intervalPolicySet_counterexample` (`MeanMAD.lean`): with `yl = 1`, `μ = 2`, `yu = 3`, `σ = 1`, `p = 4 / 5`, `c_m = 1 / 20`, `c = 1 / 20`, `δ = 1 / 20`, all standing assumptions hold, `meanMADCandidateSet p yl μ yu` is disjoint from `intervalPolicySet yl yu`, and the worst-case profit supremum on `intervalPolicySet yl yu` is `11 / 50` whereas the six-point candidate supremum is `13 / 50`.
  - `Papers.arxiv_2508_00541.meanMAD_wtc_intervalPolicySet_counterexample` (`WTCRatio.lean`): with the same parameters and WTC threshold `τ = 10`, every policy in `intervalPolicySet yl yu` is WTC-feasible for both problems, yet the exact DRO supremum is `11 / 50` whereas the LP supremum in Proposition 4.1 is `49 / 50`.
- **Formalization**: `exists_isGreatest_meanMAD_demandPolicySet`, `sSup_worstCaseProfit_demandPolicySet_eq_meanMAD`, and `meanMAD_wtc_dro_equiv_lp` formalize the exact equivalences on `demandPolicySet p yl yu`, supplemented by `sSup_worstCaseProfit_intervalPolicySet_zero_eq_meanMAD` for `yl = 0`.

---

### 2. Case 1(a)–(b) Threshold in Theorem 3.1

- **Location**: `main.tex:582-587` (Theorem 3.1, Cases 1(a)–(b)) and `main.tex:1204-1211` (proof).
- **Note**: In Regime 1 (`w_yu * δ ≥ (w_yl + w_μ) * c`), the text states the threshold between `(d_yu, d_yu)` and `(d_μ, d_μ)` as `c_m + c ≤ w_yl * p`. Algebraic evaluation using the mean-MAD balance identity `w_yl * (d_μ - d_yl) = w_yu * (d_yu - d_μ)` gives
  `E_{P*}[Π(d_yu, d_yu, Y)] - E_{P*}[Π(d_μ, d_μ, Y)] = (w_yu * p - (c_m + c)) * (d_yu - d_μ)`,
  so `(d_yu, d_yu)` dominates `(d_μ, d_μ)` when `c_m + c ≤ w_yu * p`, not `w_yl * p` (the two agree when `μ = (yl + yu) / 2`, where `w_yl = w_yu`, but differ for skewed supports).
- **Counterexample**: `Papers.arxiv_2508_00541.meanMAD_closed_form_case1_printed_counterexample` (`MeanMAD.lean`): for `yl = 0`, `μ = 1`, `yu = 4`, `σ = 1` (weights `w_yl = 1 / 2`, `w_μ = 1 / 3`, `w_yu = 1 / 6`), `p = 3 / 5`, `c_m = 3 / 20`, `c = 1 / 20`, `δ = 1 / 4`, both `(w_yl + w_μ) * c ≤ w_yu * δ` and the printed condition `c_m + c ≤ w_yl * p` hold, yet `(d_yu, d_yu)` yields worst-case profit `-2 / 25` while `(d_μ, d_μ)` yields `1 / 25`.
- **Formalization**: `meanMADClosedFormPolicy` uses the exact threshold `w_yu * p` in Regime 1 (`meanMADClosedFormPolicy_case1a`, `meanMADClosedFormPolicy_case1b`), proved globally optimal in `isGreatest_meanMADClosedFormPolicy`.

---

### 3. Dual Multiplier Attainment at Zero Wasserstein Radius (Theorem 3.2 and Proposition 4.2)

- **Location**: `main.tex:638-663` (Theorem 3.2, Eq. (9)) and `main.tex:758-788` (Proposition 4.2).
- **Note**: Theorem 3.2 and Proposition 4.2 assert equivalence between the DRO problem and a `max` second-order cone program without specifying `ε > 0`. While strong duality in optimal values (`sSup`) holds for every `ε ≥ 0` (`wasserstein_dro_sSup_eq_socp`), when `ε = 0` the dual quadratic multiplier `λ` may fail to attain its supremum at any finite `λ ≥ 0` when the worst-case profit on the empirical support is smaller than at nearby demand points.
- **Counterexample**: `Papers.arxiv_2508_00541.wasserstein_socp_zero_radius_no_attainment_counterexample` (`Wasserstein.lean`): at `N = 1`, `yl = 1`, `yu = 3`, `yHat = ![2]`, `p = 3 / 5`, `c_m = c = δ = 1 / 10`, `ε = 0`, the DRO problem attains `7 / 25` at `(1, 1)` and `sSup valsSOCP = 7 / 25`, yet every SOCP-feasible tuple `(λ, γ, θ, η, φ, ψ)` has strictly smaller objective `wassersteinSOCPObj 0 λ γ < worstCaseProfit` and no `IsGreatest` maximum exists in the SOCP.
- **Formalization**: `wasserstein_dro_sSup_eq_socp` establishes optimal-value (`sSup`) equality for all `0 ≤ ε`, and `wasserstein_dro_equiv_socp` and `wasserstein_wtc_dro_equiv_socp` establish full `IsGreatest` attainment equivalence for `0 < ε`.

---

### 4. Small-Deviation Empirical $W_2$ Concentration Exponent and Support Hypothesis (Lemma 3.1 and Proposition 3.2)

- **Location**: `main.tex:668-682` (Lemma 3.1, Eq. (10), citing Theorem 18 in Kuhn et al., 2019) and `main.tex:686-691` (Proposition 3.2).
- **Note**:
  1. For `N ≥ log (c₁ / η) / c₂`, Eq. (10) prints the small-deviation threshold `(log (c₁ / η) / (c₂ * N)) ^ (1 / 2)` (corresponding to an `exp (-c₂ * N * ε ^ 2)` tail rate). In dimension `d = 1` with Wasserstein exponent `p = 2 > d / 2`, Theorem 2 of Fournier and Guillin (2015) and Theorem 18 of Kuhn et al. (2019) (Case `p > max{d / 2, 1}`) give a small-deviation tail bound of order `c₁ * exp (-c₂ * N * ε ^ (2 * p)) = c₁ * exp (-c₂ * N * ε ^ 4)`, whose inversion yields exponent `1 / 4` (`(log (c₁ / η) / (c₂ * N)) ^ (1 / 4)`). The `N ^ (-1 / 2)` scaling fails already on symmetric Bernoulli demand because order-`N ^ (-1 / 2)` atom mass fluctuations shift the `L^2`-Wasserstein distance by `Θ(N ^ (-1 / 4))`.
  2. Proposition 3.2 implicitly relies on `P` being supported on `[yl, yu]` (`P (Set.Icc yl yu)ᶜ = 0`) so that $W_2(P, \hat{P}_N) \le \varepsilon$ implies $P \in \mathcal{P}_\varepsilon$ in Eq. (8), together with `ε > 0` for SOCP dual attainment (satisfied whenever `c₁ > 1`).
- **Counterexample**: `Papers.arxiv_2508_00541.not_printedWassersteinRadiusThreshold_halfDiracZeroOne` (`OutOfSample.lean`, built on `MeasureTheory.not_wassersteinEDist_two_empirical_sqrtN_rate`): on the symmetric two-point probability measure `P = MeasureTheory.halfDiracZeroOne` supported on `[0, 1]` (satisfying `∫ exp (|y| ^ 3) dP ≤ exp 1`), no constants `c₁, c₂ > 0` achieve probability at least `1 - η` under `printedWassersteinRadiusThreshold c₁ c₂ 3 N η` across all `N ≥ 1`, `η ∈ (0, 1]`, and `ε > threshold`.
- **Formalization**: `wassersteinRadiusThreshold` uses exponent `1 / 4` in the small-deviation regime; `wassersteinBall2_concentration` and `wasserstein_out_of_sample_guarantee` (and their bounded-support variants `wassersteinBall2_concentration_of_bounded` and `wasserstein_out_of_sample_guarantee_of_bounded`) formalize the `1 - η` finite-sample guarantees assuming `P (Set.Icc yl yu)ᶜ = 0`.

---

### 5. `Uniform[0, 1]` Expected Profit Domain Condition and Sign Transcription (Proposition 7.1)

- **Location**: `main.tex:1427-1433` (Proposition 7.1) and `main.tex:1480-1508` (proof).
- **Note**:
  1. The statement omits the policy-support restriction `p_f < 1` and `0 ≤ q ≤ x ≤ 1 - p_f`. When `x > 1 - p_f`, the breakpoint `x / (1 - p_f)` exceeds the upper endpoint `1` of `Uniform[0, 1]`, so the piecewise integral decomposition in `main.tex:1480-1487` no longer applies.
  2. Line `main.tex:1497` correctly derives `t_2 = (x - q) * (-x - q + 2 - 2 * p_f) / (2 * (1 - p_f))`, whereas lines `main.tex:1431` and `1507` transcribe `-q` as `+q`, printing `(x - q) * (2 - 2 * p_f + q - x) / (2 * (1 - p_f))`.
- **Counterexamples**:
  - `Papers.arxiv_2508_00541.expectedProfit_uniformMeasure_zero_one_counterexample` (`Model.lean`): at `p_f = 1 / 2`, `c_m = c = δ = 1 / 10`, `x = 1`, `q = 0` (`x > 1 - p_f`), true uniform expected profit is `-1 / 40` while the closed-form formula gives `-1 / 10`.
  - `Papers.arxiv_2508_00541.expectedProfit_uniformMeasure_zero_one_literal_sign_counterexample` (`Model.lean`): at `p_f = 1 / 2`, `c_m = c = δ = 1 / 10`, `x = 1 / 2`, `q = 1 / 4` (`0 < q < x ≤ 1 - p_f`), true uniform expected profit is `3 / 80` while the literal `+q` formula gives `1 / 80`.
- **Formalization**: `uniformUnitProfitClosedForm` uses the exact numerator `2 - 2 * p_f - q - x`, proved in `expectedProfit_uniformMeasure_zero_one` and `expectedProfit_cond_volume_Icc_zero_one` under `p_f < 1` and `0 ≤ q ≤ x ≤ 1 - p_f`.

---

### 6. Profit Integrand Notation in Eq. (4) and Eq. (11)

- **Location**: `main.tex` Eq. (1), Eq. (4), and Eq. (11).
- **Note**: In Eq. (4) and Eq. (11), the integrand is written notationally as $\Pi(x, q, d_Y)$, whereas Eq. (1) defines $\Pi(x, q, y)$ in terms of market size $y$ via $d_y = (1 - p) y$ (and subsequent statements and proofs evaluate $\Pi(x, q, \mu)$, $\Pi(x, q, Y)$, and $\Pi(x, q, z)$ at market size). Accordingly, `expectedProfit` in `Defs.lean` integrates `profitFun p c_m c δ x q y` with respect to the market-size distribution $Q$.

## Source & Attribution

- **Title**: *A Distributionally Robust Optimization Approach to Quick Response Models under Demand Uncertainty*
- **Author(s)**: Panayotis P. Papavassilopoulos, Grani A. Hanasusanto, Yijie Wang
- **Copyright**: Copyright © 2026 Panayotis P. Papavassilopoulos, Grani A. Hanasusanto, Yijie Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.00541 (`arXiv:2508.00541v2`); arXiv math.OC (2026, updated 2026-02-11)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: All 10 mathematical results in Sections 2–4 and Appendix A are formalized (Sections 5 and Appendix B report numerical experiments with Gurobi on synthetic Uniform/Lognormal/Beta datasets and contain no mathematical theorem statements). In five places where the literal preprint statements require domain, threshold, attainment, sign, or concentration-exponent refinements (`## Formalization Notes`), exact amended statements are proved alongside compiling counterexamples to the literal text on genuine model parameters and distributions.

## File Structure

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv_2508_00541.lean](Papers/arxiv_2508_00541/) | Public umbrella importing all paper modules |
| [Defs.lean](Papers/arxiv_2508_00541/Defs.lean) | Production model, profit branches, DRO objectives, Wasserstein ball, WTC ratio/loss, SOCP carrier bridge & 1D quadratic-interval conic duality |
| [Model.lean](Papers/arxiv_2508_00541/Model.lean) | Piecewise-affine & joint concavity of profit (Proposition 2.1), clamping dominance, `Uniform[0, 1]` closed-form profit (Proposition 7.1) |
| [MeanMAD.lean](Papers/arxiv_2508_00541/MeanMAD.lean) | Ben–Tal–Hochman three-point extremal reduction (Proposition 3.1) and 9-branch closed-form threshold policy (Theorem 3.1) |
| [Wasserstein.lean](Papers/arxiv_2508_00541/Wasserstein.lean) | Type-2 Wasserstein DRO SOCP reformulation (Theorem 3.2), `ε = 0` non-attainment counterexample, positive-radius witness |
| [OutOfSample.lean](Papers/arxiv_2508_00541/OutOfSample.lean) | Two-regime empirical `W_2` concentration threshold (Lemma 3.1, Eq. (10)), `1 / 2`-rate counterexample, out-of-sample performance guarantee (Proposition 3.2) |
| [WTCRatio.lean](Papers/arxiv_2508_00541/WTCRatio.lean) | Fractional WTC surrogate equivalence (Theorem 4.1), mean–MAD LP (Proposition 4.1), Wasserstein SOCP (Proposition 4.2), joint non-vacuity witness |
| [Formalization Notes](#formalization-notes) | Documented statement discrepancies, Lean counterexamples, and proved repairs |

Supporting paper-independent library modules contributed to `PaperLib` (all proved under standard Lean axioms):

- `PaperLib.Optimization.MomentDuality.MeanMadBounds` — Ben–Tal–Hochman mean–MAD extremal bounds on `[a, b]`.
- `PaperLib.Optimization.WassersteinDRO.TransportDuality` — Blanchet–Murthy strong transport duality for `transportAmbiguityBall`.
- `PaperLib.MeasureTheory.OptimalTransport.SignedSquareReduction` — signed-square `W_2`–`W_1` reduction on `ℝ`.
- `PaperLib.MeasureTheory.OptimalTransport.StretchedExponentialEmpirical` — one-dimensional empirical `W_1` concentration under stretched-exponential moments.
- `PaperLib.MeasureTheory.OptimalTransport.QuadraticEmpiricalConcentration` — one-dimensional empirical `W_2` concentration (`α > 2`, small-deviation rate `N^{-1/4}`) and refutation of `N^{-1/2}` on `halfDiracZeroOne`.

## Source Correspondence

| Source Result (`main.tex`) | Primary Lean Declarations (`namespace Papers.arxiv_2508_00541`) | Notes |
|:--- |:--- |:--- |
| Proposition 2.1 | `profitFun_eq_ite`, `profitFun_eq_profitMin3`, `concaveOn_profitMin3_univ`, `concaveOn_profitFun_feasible` | Conditional on `q ≤ x`, `0 ≤ c + δ ≤ p` (`exists_not_profitFun_eq_profitMin3_of_lt`) |
| Proposition 3.1 | `isLeast_expectedProfit_meanMADAmbiguity`, `worstCaseProfit_eq_meanMADObj`, `exists_isGreatest_meanMAD_demandPolicySet`, `sSup_worstCaseProfit_intervalPolicySet_zero_eq_meanMAD` | See `## Formalization Notes` §1 (`[d_yl, d_yu]` vs. `[yl, yu]` when `0 < yl`) |
| Theorem 3.1 | `meanMADClosedFormPolicy`, `meanMADClosedFormPolicy_case1a`–`case3c`, `isGreatest_meanMADClosedFormPolicy`, `isGreatest_meanMADClosedFormPolicy_intervalPolicySet_zero` | See `## Formalization Notes` §2 (`w_yu p` vs. `w_yl p` in Case 1(a)–(b)) |
| Theorem 3.2 | `wasserstein_dro_sSup_eq_socp`, `wasserstein_dro_equiv_socp`, `wasserstein_dro_sSup_eq_socp_demandPolicySet`, `wasserstein_dro_equiv_socp_demandPolicySet` | See `## Formalization Notes` §3 (`ε = 0` `sSup` equality vs. `ε > 0` dual attainment) |
| Lemma 3.1 (Eq. (10)) | `wassersteinRadiusThreshold`, `wassersteinBall2_concentration`, `wassersteinBall2_concentration_of_bounded` | See `## Formalization Notes` §4 (`1 / 4` vs. `1 / 2` small-deviation exponent) |
| Proposition 3.2 | `wassersteinSOCPValue`, `IsWassersteinSOCPOptimal`, `wasserstein_out_of_sample_guarantee`, `wasserstein_out_of_sample_guarantee_of_bounded` | See `## Formalization Notes` §4 (`P [yl, yu]ᶜ = 0`, `1 / 4` threshold) |
| Theorem 4.1 | `wtcRatio_le_iff_integral_wtcLoss_nonpos`, `wtcRatio_forall_le_iff_sSup_wtcLoss_nonpos` | Holds for `0 < yl`, `p < 1`, `0 ≤ τ`, `q ≤ x` |
| Proposition 4.1 | `sSup_wtcLoss_meanMADAmbiguity_eq`, `meanMAD_wtc_constraint_iff`, `meanMAD_wtc_dro_equiv_lp` | See `## Formalization Notes` §1 (`[d_yl, d_yu]` vs. `[yl, yu]`) |
| Proposition 4.2 | `wasserstein_wtc_constraint_iff_socp`, `wasserstein_wtc_dro_equiv_socp` | See `## Formalization Notes` §3 (`ε > 0` for dual attainment) |
| Proposition 7.1 (Appendix A) | `uniformUnitProfitClosedForm`, `expectedProfit_uniformMeasure_zero_one`, `expectedProfit_cond_volume_Icc_zero_one` | See `## Formalization Notes` §5 (`x ≤ 1 - p_f` and `-q` sign) |
