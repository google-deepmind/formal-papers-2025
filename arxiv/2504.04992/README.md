# Error Bound for the Asymptotic Expansion of the Hartman–Watson Integral

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dan Pirjol, *Error bound for the asymptotic expansion of the Hartman-Watson integral* (`arXiv:2504.04992v1`), proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2504_04992`.

## Formalization Notes

The following minor formula discrepancies were identified while formalizing Dan Pirjol, *Error bound for the asymptotic expansion of the Hartman-Watson integral* (`arXiv:2504.04992v1`, `ErrorBound.tex`). For each item, both the corrected theorem and a compiling counterexample to the printed expression are proved under standard Lean axioms inside `namespace Papers.arxiv_2504_04992`.

### 1. Domain of the Third Branch of `g₀(ρ)` (Section 2, Eq. (12))

- **Printed statement**: In the piecewise formula for `g₀(ρ)` (Eq. (12)), the third branch `sin y₁ / √(2 (ρ cos y₁ + 1))` (where `y₁ + ρ sin y₁ = π`) is printed with condition `ρ > 0` instead of `ρ > 1`.
- **Mathematical note**: For `0 < ρ ≤ 1` and `0 < y₁ < π`, `y₁ + ρ sin y₁ ≤ y₁ + sin y₁ < π` (since `sin y₁ < π - y₁` on `(0, π)`), so `y₁ + ρ sin y₁ = π` has no solution in `(0, π)`.
- **Lean formalization**:
  - Corrected definition: `leadingCoeff` in [`SaddlePoints.lean`](Papers/arxiv_2504_04992/SaddlePoints.lean) uses `1 < ρ` for the third branch (`leadingCoeff_of_one_lt`).
  - Compiling counterexample: `not_exists_saddleY1_of_le_one` in [`RhoOneLargeTau.lean`](Papers/arxiv_2504_04992/RhoOneLargeTau.lean) proves `¬ ∃ y ∈ Set.Ioo 0 Real.pi, y + ρ * Real.sin y = Real.pi` whenever `0 < ρ` and `ρ ≤ 1`.

### 2. Omitted Real Linear Term in the Small-`τ` Expansion of `g(τ)` at `ρ = 1` (Section 3.1, Eq. (27))

- **Printed statement**: In Eq. (27), the expansion of `g(τ)` at `ρ = 1` is written as
  `g(τ) = √(3/2) / √(-τ) + 4/5 + (1/35) √(3/2) √(-τ) + O(τ^{3/2})`.
- **Mathematical note**: Substituting `w = -i √(24 τ)` into `g(ξ(τ), 1) = (6 / w) Ψ(w)` produces a non-zero real linear term `(6 / w) Ψ₃ w³ = 6 * (-1 / 23625) * (-24 τ) = (16 / 2625) τ`. Because this term is purely real, the imaginary-part expansion in Eq. (28) and the series for `δ(τ, 1)` in Eq. (25) are unaffected.
- **Lean formalization**:
  - Corrected expansion: `hwRationalIntegrand_one_smallTau` in [`RhoOneSmallTau.lean`](Papers/arxiv_2504_04992/RhoOneSmallTau.lean) includes `+(16 / 2625) * τ` with remainder `O(τ^{3/2})`.
  - Compiling counterexample: `not_isBigO_hwRationalIntegrand_one_paper` in [`RhoOneSmallTau.lean`](Papers/arxiv_2504_04992/RhoOneSmallTau.lean) proves that without `+(16 / 2625) * τ`, the `O(τ^{3/2})` remainder bound does not hold.

### 3. Sixth Coefficient in the `ρ = 1` Expansions of `Im g(τ, 1)` and `θ(1/t, t)` (Section 3.1, Eqs. (30) and (31))

- **Printed statement**: The sixth terms of the `ρ = 1` series in Eq. (30) for `Im g(τ, 1)` and Eq. (31) for `θ(1/t, t)` are printed as
  `-96,439,937,879 / (5,734,608,285,656,250,000 √6) τ^{9/2}` and
  `-96,439,937,879 / 582,563,381,400,000,000 t^5`.
- **Mathematical note**: Expanding `Ψ(w) = (S₁(V(w)) B(V(w))) / (6 S₃(V(w)))` to order `w^{10}` yields `Ψ₁₀ = 136,866,795,413 / 179,935,911,960,989,184,000,000,000`, which gives exact coefficients `-136,866,795,413 / (7,532,521,605,984,375,000 √6)` in Eq. (30) for `Im g(τ, 1)` and `-136,866,795,413 / 765,208,544,100,000,000` in Eq. (31) for `θ(1/t, t)`.
- **Lean formalization**:
  - Corrected expansions: `im_hwRationalIntegrand_one_smallTau_six` and `hartmanWatsonTheta_one_smallT_six` in [`RhoOneExpansion.lean`](Papers/arxiv_2504_04992/RhoOneExpansion.lean).
  - Compiling counterexamples: `not_isBigO_im_hwRationalIntegrand_one_six_paper` and `not_isBigO_hartmanWatsonTheta_one_six_paper` in [`RhoOneExpansion.lean`](Papers/arxiv_2504_04992/RhoOneExpansion.lean).

### 4. Remainder Order in Proposition 3 (Section 3.1, Eq. (32))

- **Printed statement**: Proposition 3 (Eq. (32)) states `δ(τ, 1) = -1 + π √(2 / (3 τ)) + O(τ^{-3/2} log(2 τ))` as `τ → ∞`.
- **Mathematical note**: Along `ζ(τ) = log(2 τ) - i π + O(log²(2 τ) / τ)`, the subleading term in `Im g(ζ(τ), 1)` is `(3 π / 2) log²(2 τ) / τ²`, which contributes `(√6 π / 2) log²(2 τ) / τ^{3/2}` to `δ(τ, 1)`. Thus the sharp remainder bound is `O(τ^{-3/2} log²(2 τ))` rather than `O(τ^{-3/2} log(2 τ))`.
- **Lean formalization**:
  - Corrected expansions: `delta_one_largeTau` and `delta_one_largeTau_logSq` in [`RhoOneLargeTau.lean`](Papers/arxiv_2504_04992/RhoOneLargeTau.lean).
  - Compiling counterexample: `not_isBigO_delta_one_sub_log` in [`RhoOneLargeTau.lean`](Papers/arxiv_2504_04992/RhoOneLargeTau.lean).

### 5. Missing `1 / √π` Factor in Remark 1 (Section 3.2, Eq. (37))

- **Printed statement**: Remark 1 (Eq. (37)) defines
  `ϑ_max(t) = (1 / 70) t - √(35 / t) Ei_{-1/2}(35 / t) + Erfc(√(35 / t))`.
- **Mathematical note**: Integrating `(1 / √(π t)) ∫₀^∞ exp(-τ / t) (min(τ / 35, 1) / √τ) dτ` yields `√(35 / (π t)) Ei_{-1/2}(35 / t)` in the middle term. Without the `1 / √π` factor, the printed expression `thetaMaxPaper t` diverges to `-∞` as `t → +∞` and becomes strictly negative for large `t`, rather than approaching `1` from below.
- **Lean formalization**:
  - Corrected definition and bound: `thetaMax` in [`ExpIntegral.lean`](Papers/arxiv_2504_04992/ExpIntegral.lean) and `vartheta_abs_le_thetaMax` in [`ErrorBounds.lean`](Papers/arxiv_2504_04992/ErrorBounds.lean).
  - Compiling counterexamples: `thetaMaxPaper_eq_thetaMax_sub`, `tendsto_thetaMaxPaper_atBot`, and `exists_thetaMaxPaper_neg` in [`ExpIntegral.lean`](Papers/arxiv_2504_04992/ExpIntegral.lean).

## Source & Attribution

- **Title**: *Error bound for the asymptotic expansion of the Hartman-Watson integral*
- **Author(s)**: Dan Pirjol
- **Copyright**: Copyright © 2025 Dan Pirjol (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.04992 (`arXiv:2504.04992v1`); arXiv math.CA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalized Results

All mathematical definitions, contour representations, asymptotic expansions, propositions, and remarks in `arXiv:2504.04992v1` are formalized and proved **under standard Lean axioms**:

- **Section 1 & Section 2 (Saddle-point structure and steepest-descent representation)**:
  - Definitions of the Hartman–Watson integral `hartmanWatsonTheta` (`θ(r, t)`), complex phase `hwPhase` (`h(ξ)`), contour integral `hwContourIntegral` (`I(ρ, t)`), and steepest-descent integrand `hwRationalIntegrand` (`g(ξ, ρ)`).
  - Existence and uniqueness of the saddle points across all three regimes: `saddleX1 ρ` (`0 < ρ < 1`), the fourth-order saddle point `i π` (`ρ = 1`), and `saddleY1 ρ` (`1 < ρ`), together with unified `saddlePoint`, `leadingExponent` (`F(ρ)`), `leadingCoeff` (`g₀(ρ)`), and `leadingAmplitude` (`G(ρ)`).
  - Construction and regularity of the steepest-descent contour `steepestDescentPath` (`ξ(τ)`) and Cauchy contour deformation (`hartmanWatsonTheta_eq_steepestDescent`).
- **Section 3 (Uniform error bounds — Proposition 1 & Remark 1)**:
  - Definitions of the relative approximation error `vartheta` (`ϑ(t, ρ)`) and integrand deviation `delta` (`δ(τ, ρ)`), endpoint limits `δ(τ, ρ) → 0` (`τ → 0⁺`) and `δ(τ, ρ) → -1` (`τ → +∞`) for all `ρ > 0`.
  - **Proposition 1** (`proposition_main`, `vartheta_abs_le_one_div_seventy`): conditional on the paper's numerically observed uniform bound `|δ(τ, ρ)| < τ / 35` for `τ > 0` (which the paper leaves as a numerical observation in Section 3.2 rather than proving analytically for general `ρ`), `|ϑ(t, ρ)| ≤ t / 70` for all `t > 0`.
  - **Remark 1** (`vartheta_abs_le_thetaMax`, `vartheta_abs_lt_one_and_one_div_seventy`): conditional on `|δ(τ, ρ)| ≤ min(τ / 35, 1)` for `τ > 0`, `|ϑ(t, ρ)| ≤ thetaMax t < min(1, t / 70)` for all `t > 0`, with `thetaMax t → 0` (`t → 0⁺`) and `thetaMax t → 1` (`t → +∞`).
- **Section 3.1 (Exact results at `ρ = 1` — Propositions 2 & 3 and six-term expansions)**:
  - **Proposition 2** (`proposition_two_rho_one`, `tendsto_delta_one_zero`, `tendsto_deriv_delta_one_zero`, `tendsto_iteratedDeriv_two_delta_one_zero`) and local convexity/monotonicity (`eventually_deriv_and_secondDeriv_delta_one`): proved unconditionally via real analyticity of `δ(·, 1)` at `τ = 0` (`eventually_analyticAt_delta_one`).
  - Six-term small-`τ` expansion of `Im g(ξ(τ), 1)` (`im_hwRationalIntegrand_one_smallTau_six`) and Watson's lemma six-term small-`t` expansion of `θ(1 / t, t)` (`hartmanWatsonTheta_one_smallT_six`).
  - **Proposition 3** (`delta_one_largeTau`, `delta_one_largeTau_logSq`): large-`τ` asymptotic expansion of `δ(τ, 1)` as `τ → +∞`.
- **Non-formalized numerical plots**: Figures 1–4 in the source preprint are illustrative numerical plots and are not formalized as numerical figures.
- **Source statement discrepancies**: See `## Formalization Notes` for five minor formula discrepancies identified in `arXiv:2504.04992v1`, each accompanied by both the corrected theorem and a compiling Lean counterexample.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2504_04992.lean`](Papers/arxiv_2504_04992/) | Root umbrella module re-exporting all formalization modules |
| [`SaddlePoints.lean`](Papers/arxiv_2504_04992/SaddlePoints.lean) | `hartmanWatsonTheta`, `hwPhase`, `hwContourIntegral`, three-regime saddle points, `F(ρ)`, `g₀(ρ)`, `G(ρ)` |
| [`SteepestDescent.lean`](Papers/arxiv_2504_04992/SteepestDescent.lean) | Steepest-descent path `steepestDescentPath` (`ξ(τ)`) and phase parametrization across `ρ > 0` |
| [`ContourAsymptotics.lean`](Papers/arxiv_2504_04992/ContourAsymptotics.lean) | Small-`τ` and large-`τ` endpoint asymptotics of `g(ξ(τ), ρ)` for all `ρ > 0` |
| [`ContourDeformation.lean`](Papers/arxiv_2504_04992/ContourDeformation.lean) | Integrability and Cauchy contour deformation onto `ξ(τ)` |
| [`ExpIntegral.lean`](Papers/arxiv_2504_04992/ExpIntegral.lean) | Exponential integral `Ei_α(z)`, `thetaMax`, and `thetaMaxPaper` asymptotic divergence |
| [`ErrorBounds.lean`](Papers/arxiv_2504_04992/ErrorBounds.lean) | `vartheta`, `delta`, endpoint limits, Proposition 1, and Remark 1 |
| [`RhoOneLargeTau.lean`](Papers/arxiv_2504_04992/RhoOneLargeTau.lean) | Proposition 3 (`τ → +∞` expansion of `δ(τ, 1)`) and counterexamples |
| [`SmallTauPolys.lean`](Papers/arxiv_2504_04992/SmallTauPolys.lean) | Degree-`10` Horner polynomials and algebraic divisibility identities modulo `u^11` |
| [`SmallTauSeries.lean`](Papers/arxiv_2504_04992/SmallTauSeries.lean) | Analytic uniformization `uMap`, `vMap`, `psiFun`, and exact rational coefficients `psiCoeff 0..10` |
| [`RhoOneSmallTau.lean`](Papers/arxiv_2504_04992/RhoOneSmallTau.lean) | Proposition 2 (`τ → 0⁺` limits of `δ`, `δ'`, `δ''` at `ρ = 1`) and small-`τ` monotonicity/convexity |
| [`RhoOneExpansion.lean`](Papers/arxiv_2504_04992/RhoOneExpansion.lean) | Six-term small-`τ` expansion of `Im g(ξ(τ), 1)` and Watson's lemma expansion of `θ(1/t, t)` |
