# On a New PGDUS Transformed Model Using Inverse Weibull Distribution (`arXiv:2504.12307v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of P Gauthami and V M Chacko, *"On a new PGDUS transformed model using Inverse Weibull distribution"* (`arXiv:2504.12307v1`).

All definitions, mathematical characterizations, distributional identities, statistical properties, ML and MPS parameter estimation theorems, single- and multi-component stress--strength reliability formulas and estimators, and source counterexamples are formalized in `namespace Papers.arxiv_2504_12307` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with sharp repairs and formal counterexamples documented in [Formalization Notes](#formalization-notes). Section 4 (`Tab1`–`Tab4`, commented-out `Fig1`–`Fig4` plot placeholders in `main.tex`, Monte Carlo simulations, and R goodness-of-fit comparisons) and Section 6 (`CONCLUSION`) consist of numerical experiments, empirical datasets, and prose summary rather than mathematical theorem statements.

## Source & Attribution

- **Title**: *On a new PGDUS transformed model using Inverse Weibull distribution*
- **Author(s)**: P Gauthami, V M Chacko
- **Copyright**: Copyright © 2025 P Gauthami, V M Chacko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.12307 (`arXiv:2504.12307v1`); arXiv stat.ME (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Inventory

| Module | Scope |
| :--- | :--- |
| `PaperLib.Probability.Cdf.PowerDus` | General DUS and PGDUS probability distortions `(1.1)`–`(1.4)`, inverse distortions, `pgdusTransform`, density/quantile/survival/hazard transfer |
| `PaperLib.Statistics.Survival.StressStrength` | Single- and multi-component stress--strength reliability functionals, Lehmann power identities, and Cheng--Amin MPS spacing AM--GM & strict concavity |
| `Papers.arxiv_2504_12307.Defs` | Equations `(1.5)`–`(1.6)`, `(2.1)`–`(2.8)`: three-parameter Fréchet, two-parameter IW baseline, `PGDUS-IW(λ, θ, γ)` measure/CDF/PDF/survival/hazard, and order statistics |
| `Papers.arxiv_2504_12307.QuantileMoments` | Order-statistic density, closed-form quantile function, probability integral transform, raw moments (`s < λ`), and source counterexamples |
| `Papers.arxiv_2504_12307.GeneratingFunctions` | MGF divergence (`s > 0`) & `s ≤ 0` Taylor asymptotics (`N < λ`), CF `L^n`/`C^n` Peano Taylor expansion, CGF asymptotics, and counterexamples |
| `Papers.arxiv_2504_12307.InfoMeasures` | Rényi `L^δ` integrability threshold (`1/(λ+1) < δ`), closed-form `renyiDiffEntropy`, `extropy`, finite-sum reductions, and counterexamples |
| `Papers.arxiv_2504_12307.Estimation` | Section 3, Equations `(3.1)`–`(3.5)`: one-sample ML likelihood, closed-form unique global `γ̂^{MLE}`, MPS log-PS strict concavity, unique `γ̂^{MPSE}`, and score derivatives |
| `Papers.arxiv_2504_12307.StressStrength` | Section 5, Equations `(5.1)`–`(5.15)`: single-component `R = P(T₂ < T₁)` and multicomponent `R_{c,k}`, ML & MPS estimation, unique joint maximizers, and non-vacuity witness |
| `Papers.arxiv_2504_12307` | Top-level umbrella re-exporting all paper modules |

## Canonical Carriers & Theorem Mapping

- **PGDUS transformation `(1.1)`–`(1.4)`**: `ProbabilityTheory.pgdusDistortion`, `ProbabilityTheory.pgdusDensity`, `ProbabilityTheory.pgdusTransform`, `ProbabilityTheory.survivalFun_pgdusTransform`, `ProbabilityTheory.hazardRate_pgdusTransform` (`PaperLib/Probability/Cdf/PowerDus.lean`).
- **Fréchet `(1.5)`–`(1.6)` & IW `(2.1)`–`(2.2)`**: `threeParamFrechetCDF`, `threeParamFrechetPDFReal`, `iwCDF`, `iwPDFReal`, `iwMeasure` bridged to `ProbabilityTheory.frechetScaleMeasure` and `ProbabilityTheory.frechetPDFReal` (`Defs.lean`).
- **PGDUS-IW model `(2.3)`–`(2.6)`**: `pgdusIWCDF`, `pgdusIWPDFReal`, `pgdusIWSurvivalPaper`, `pgdusIWHazardReal`, `pgdusIWMeasure` bridged to `pgdusTransform γ (frechetScaleMeasure lam θ)`, `cdf_pgdusIWMeasure_eq_pgdusIWCDF`, `pgdusIWMeasure_eq_withDensity`, `integral_pgdusIWPDFReal`, `survivalFun_pgdusIWMeasure_of_pos`, `hazardRate_pgdusIWMeasure_of_pos` (`Defs.lean`).
- **Quantile, Moments, MGF, CF, CGF, Rényi Entropy, Extropy (Section 2)**:
  - Quantile: `pgdusIWQuantile`, `quantile_pgdusIWMeasure_eq`, `map_pgdusIWCDF_pgdusIWMeasure`, `map_pgdusIWQuantile_uniformMeasure` (`QuantileMoments.lean`).
  - Raw moments: `integrable_rpow_pgdusIWMeasure_iff`, `pgdusIWMomentSeries`, `integral_rpow_pgdusIWMeasure`, `integral_rpow_pgdusIWMeasure_nat` (`QuantileMoments.lean`).
  - MGF, CF, CGF: `not_integrable_exp_mul_pgdusIWMeasure_of_pos`, `integrable_exp_mul_pgdusIWMeasure_of_nonpos`, `pgdusIWMGF_taylor_isLittleO`, `memLp_id_pgdusIWMeasure_of_lt`, `contDiff_charFun_pgdusIWMeasure`, `taylorWithinEval_charFun_pgdusIWMeasure_zero`, `pgdusIWCF_taylor_isLittleO`, `cgf_pgdusIWMeasure_isLittleO_of_one_lt` (`GeneratingFunctions.lean`).
  - Rényi entropy & extropy: `integrable_rpow_pgdusIWPDFReal_iff`, `integral_rpow_pgdusIWPDFReal`, `renyiDiffEntropy_pgdusIWPDFReal`, `renyiDiffEntropy_pgdusIWPDFReal_nat`, `extropy_pgdusIWMeasure_eq`, `extropy_pgdusIWMeasure_nat` (`InfoMeasures.lean`).
- **Order statistics `(2.7)`–`(2.8)`**: `pgdusIWOrderStatMeasure` via `TauCeti.orderStatistic`, `cdf_pgdusIWOrderStatMeasure_eq`, `pgdusIWOrderStatMeasure_eq_withDensity`, `hasDerivAt_cdf_pgdusIWOrderStatMeasure_of_pos` (`Defs.lean`, `QuantileMoments.lean`).
- **One-sample ML & MPS `(3.1)`–`(3.5)`**: `pgdusIWLikelihood_eq`, `pgdusIWLogLikelihood_eq_log_likelihood`, `pgdusIWGamMLE`, `strictConcaveOn_pgdusIWLogLikelihood_gam`, `existsUnique_isMaxOn_pgdusIWLogLikelihood_gam`, `pgdusIWSpacing`, `sum_pgdusIWSpacing_eq_one`, `pgdusIWLogProductOfSpacings_eq_expanded`, `strictConcaveOn_pgdusIWLogProductOfSpacings_gam`, `pgdusIWGamMPSE`, `existsUnique_isMaxOn_pgdusIWLogProductOfSpacings_gam`, `existsUnique_isMaxOn_pgdusIW_one_sample` (`Estimation.lean`).
- **Stress--strength reliability & estimation `(5.1)`–`(5.15)`**: `pgdusIWStressStrength_eq` (`= γ₁ / (γ₁ + γ₂)`), `pgdusIWStressStrengthLogLikelihood`, `pgdusIWStressStrengthMLE`, `existsUnique_isMaxOn_pgdusIWStressStrengthLogLikelihood`, `pgdusIWStressStrengthLogPS`, `pgdusIWStressStrengthMPSE`, `existsUnique_isMaxOn_pgdusIWStressStrengthLogPS`, `pgdusIWMulticomponentStressStrength_eq`, `pgdusIWMultiStressStrengthLogLikelihood`, `pgdusIWMultiGamMLE`, `pgdusIWMultiStressStrengthMLE`, `existsUnique_isMaxOn_pgdusIWMultiStressStrengthLogLikelihood`, `pgdusIWMultiStressStrengthLogPS`, `pgdusIWMultiStressStrengthMPSE`, `existsUnique_isMaxOn_pgdusIWMultiStressStrengthLogPS`, `pgdusIWStressStrength_nonvacuity_witness` (`StressStrength.lean`). Note: the prose in Section 5.1.2 (`main.tex:506`) writes `S_j^2, j = 1, 2, ..., M`, omitting `M + 1`, while equation `(5.7)` (`main.tex:516–518`) immediately includes all `M + 1` spacings formalized in `pgdusIWStressStrengthLogPS_eq_expanded`.

## Formalization Notes

This document records verified mathematical statement discrepancies in P Gauthami and V M Chacko, *"On a new PGDUS transformed model using Inverse Weibull distribution"* (`main.tex`, `arXiv:2504.12307v1`), together with machine-checked counterexamples and sharp repairs in `namespace Papers.arxiv_2504_12307` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Support Domain of the Three-Parameter Fréchet CDF and PDF (`eq:1.5`–`eq:1.6`, `main.tex:128–146`)

- **Statement discrepancy**: Equations `(1.5)` and `(1.6)` state the support condition as `t > 0` for arbitrary location `α ∈ ℝ`, whereas `((t - α) / θ)^(-λ)` requires `t > α`. When `α > 0` and `0 < t < α`, `(t - α)/θ < 0`, which can make `exp(-((t - α)/θ)^(-λ)) > 1` (contradicting CDF bounds `≤ 1`).
- **Counterexample**: `Papers.arxiv_2504_12307.threeParamFrechetCDFPaper_gt_one` proves that the literal `t > 0` branch gives `threeParamFrechetCDFPaper 1 1 1 (1 / 2) = Real.exp 2 > 1`.
- **Repair**: `threeParamFrechetCDF` and `threeParamFrechetPDFReal` require `α < t`, reducing to `0 < t` at `α = 0` (`threeParamFrechetCDF_zero`, `threeParamFrechetPDFReal_zero`).

### 2. Piecewise Survival Function Outside the Support (`eq:1.3`, `eq:2.5`, `main.tex:107–115, 199–207`)

- **Statement discrepancy**: Equations `(1.3)` and `(2.5)` define `S(t) = 0` for `t ≤ 0` ("Otherwise"), whereas the canonical survival function `S(t) = 1 - F(t)` equals `1` for `t ≤ 0`.
- **Counterexample**: `Papers.arxiv_2504_12307.pgdusIWSurvivalPaper_zero_ne_survivalFun` proves `pgdusIWSurvivalPaper lam θ γ 0 = 0 ≠ 1 = survivalFun (pgdusIWMeasure lam θ γ) 0`.
- **Repair**: `survivalFun_pgdusIWMeasure_of_pos` and `survivalFun_pgdusIWMeasure_of_nonpos` match `ProbabilityTheory.survivalFun` everywhere, agreeing with `pgdusIWSurvivalPaper` on `t > 0`.

### 3. Sign Omission in the Quantile Function (Section 2, `main.tex:237–240`)

- **Statement discrepancy**: The quantile formula prints `q_p = ((-1)^{-1/λ} θ) / {ln[ln(1 + (e - 1) p^{1/γ})]}^{1/λ}`. Since `0 < p < 1` and `γ > 0`, `1 < 1 + (e - 1) p^{1/γ} < e`, so `ln(1 + (e - 1) p^{1/γ}) ∈ (0, 1)` and its logarithm `ln[ln(...)] < 0`. Omitting the minus sign inside `{...}^{1/λ}` while factoring `(-1)^{-1/λ}` fails to produce the real positive quantile.
- **Counterexamples**:
  - `Papers.arxiv_2504_12307.pgdusIWQuantilePaperReal_two_eq_zero`: real fractional power vanishes at `λ = 2`, giving `pgdusIWQuantilePaperReal 2 θ γ p = 0` and `pgdusIWCDF 2 θ γ 0 = 0 ≠ p`.
  - `Papers.arxiv_2504_12307.pgdusIWQuantilePaperComplex_two_neg`: principal-branch complex evaluation at `λ = 2` gives `-pgdusIWQuantile 2 θ γ p < 0`.
  - `Papers.arxiv_2504_12307.pgdusIWQuantilePaperComplex_three_im_ne_zero`: principal-branch complex evaluation at `λ = 3` has strictly negative imaginary part (`im < 0`, hence non-real).
- **Repair**: `pgdusIWQuantile` replaces `((-1)^{-1/λ} / L^{1/λ})` with `(-L)^{-1/λ}`, proved equal to `(pgdusIWMeasure lam θ γ).quantile p` (`quantile_pgdusIWMeasure_eq`) and satisfying `pgdusIWCDF_pgdusIWQuantile`.

### 4. Alternating Sign `(-1)^{k-1}` and Summation Bound in Raw Moments (Section 2, `main.tex:257–260`)

- **Statement discrepancy**: The `s`-th raw moment expansion prints `(-1)^{k-1}` instead of `(-1)^k` (reversing the sign of every term) and writes `∑_{k=0}^{γ-1}` (requiring positive integer `γ`, whereas the distribution allows arbitrary real `γ > 0`).
- **Counterexample**: `Papers.arxiv_2504_12307.pgdusIWMomentPaper_zero_eq_neg_one` proves `pgdusIWMomentPaper 1 1 1 0 = -1 ≠ 1 = ∫ t, t ^ (0 : ℝ) ∂(pgdusIWMeasure 1 1 1)`.
- **Repair**: `pgdusIWMomentSeries` uses `(-1)^k * Ring.choose (γ - 1) k` over `k : ℕ`, proved equal to `∫ t, t ^ s ∂(pgdusIWMeasure lam θ γ)` for all `0 < lam, θ, γ` and `s < lam` (`integral_rpow_pgdusIWMeasure`), specializing to a finite sum `Finset.range n` when `γ = n ≥ 1` (`integral_rpow_pgdusIWMeasure_nat`).

### 5. MGF Divergence, Finite Moment Orders, and Alternating Sign in MGF and CF (Section 2, `main.tex:241–251`)

- **Statement discrepancies**:
  1. Both the MGF and CF expansions print `(-1)^{k-1}` instead of `(-1)^k` and finite upper bound `γ - 1` (`main.tex:244, 249`).
  2. The MGF does not exist for `s > 0` because the Inverse Weibull tail is heavy (`t^{-(\lambda+1)}`), so `t ↦ exp(s * t)` is non-integrable for every `s > 0`.
  3. Both formulas display an infinite series `∑_{n=0}^∞` side-by-side with `n < λ`, whereas `{n : ℕ | (n : ℝ) < λ}` is finite for any fixed `λ > 0`.
- **Counterexamples**:
  - `Papers.arxiv_2504_12307.not_integrable_exp_mul_pgdusIWMeasure_of_pos`: `¬ Integrable (fun t ↦ Real.exp (s * t)) (pgdusIWMeasure lam θ γ)` for all `s > 0`.
  - `Papers.arxiv_2504_12307.pgdusIWMGF_finite_moment_indices`: `{n : ℕ | (n : ℝ) < λ}` is finite and all `n ≥ ⌈λ⌉₊` have divergent moments.
  - `Papers.arxiv_2504_12307.pgdusIWMGFPaperTrunc_zero_eq_neg_one` & `pgdusIWMGFPaper_tsum_zero_eq_neg_one`: literal paper MGF formula evaluates to `-1 ≠ 1` at `λ = θ = γ = 1, s = 0`.
  - `Papers.arxiv_2504_12307.pgdusIWCFPaperTrunc_zero_eq_neg_one`: literal paper CF formula evaluates to `-1 ≠ 1` at `λ = θ = γ = 1, s = 0`.
- **Repair**: `GeneratingFunctions.lean` establishes `Integrable` MGF on `s ≤ 0` and finite `N`-th order Taylor expansions (`(N : ℝ) < λ`) for MGF on `s ≤ 0` (`pgdusIWMGF_taylor_isLittleO`) and CF at `0` (`taylorWithinEval_charFun_pgdusIWMeasure_zero`, `pgdusIWCF_taylor_isLittleO`).

### 6. Denominator and Sign Discrepancy in the CGF Formula (Section 2, `main.tex:252–256`)

- **Statement discrepancy**: Beyond the MGF sign and summation discrepancies above, the CGF formula prints `(m + 1)^{-n/λ} + 1` in the denominator instead of `(m + 1)^{-n/λ + 1}` (`main.tex:255`). At `n = 0`, the denominator becomes `1 + 1 = 2` rather than `m + 1`.
- **Counterexamples**:
  - `Papers.arxiv_2504_12307.pgdusIWCGFBracketPaperTrunc_zero_neg`: the inner bracket sum at `λ = θ = γ = 1, s = 0` equals `-(Real.exp 1 / 2) < 0` (negative logarithm argument).
  - `Papers.arxiv_2504_12307.pgdusIWCGFPaperTrunc_zero_ne_cgf`: even under Mathlib's totalized real logarithm, the formula evaluates to `Real.log (Real.exp 1 / (2 * (Real.exp 1 - 1))) < 0 ≠ 0 = cgf id (pgdusIWMeasure 1 1 1) 0`.
  - `Papers.arxiv_2504_12307.pgdusIWCGFPaperSignFixedTrunc_zero_ne_cgf`: even after replacing `(-1)^{k-1}` with `(-1)^k`, the `(m + 1)^{-n/λ} + 1` denominator typo still yields `Real.log (Real.exp 1 / (2 * (Real.exp 1 - 1))) < 0 ≠ 0`.
- **Repair**: CGF properties on `s ≤ 0` and `s > 0`, `s → 0⁻` limit `0` (`tendsto_cgf_pgdusIWMeasure_nhdsWithin_zero`), and first-order expansion for `1 < λ` (`cgf_pgdusIWMeasure_isLittleO_of_one_lt`).

### 7. Integrability Condition and Alternating Sign in Rényi Entropy and Extropy (Section 2, `main.tex:261–275`)

- **Statement discrepancies**:
  1. The Rényi differential entropy formula (`main.tex:266–268`) specifies only `δ > 0, δ ≠ 1`, omitting the integrability condition `1 / (λ + 1) < δ` required for `∫ f(t)^δ dt < ∞` (and positive Gamma argument `δ + (δ - 1) / λ > 0`).
  2. Both the Rényi entropy and extropy formulas print `(-1)^{k-1}` instead of `(-1)^k` and finite upper summation bounds `δ(γ - 1)` / `2(γ - 1)` assuming integrality (`main.tex:266, 273`).
- **Counterexamples**:
  - `Papers.arxiv_2504_12307.not_integrable_rpow_pgdusIWPDFReal_half`: `¬ Integrable (fun t ↦ pgdusIWPDFReal 1 1 1 t ^ (1 / 2 : ℝ)) volume` at `λ = θ = γ = 1, δ = 1/2`.
  - `Papers.arxiv_2504_12307.pgdusIWRenyiInnerSeriesPaper_neg`: at `λ = 1, γ = 1, δ = 2`, the literal paper inner series is strictly negative (`< 0`), whereas the true integral factor is strictly positive (`> 0`).
  - `Papers.arxiv_2504_12307.pgdusIWExtropyPaper_pos_ne`: at `λ = θ = γ = 1`, the literal paper extropy formula is strictly positive (`> 0`), contradicting `extropy < 0`.
- **Repair**: `integrable_rpow_pgdusIWPDFReal_iff` (`↔ 1 / (λ + 1) < δ`), closed-form Rényi entropy `renyiDiffEntropy_pgdusIWPDFReal` and finite-sum specialization `renyiDiffEntropy_pgdusIWPDFReal_nat`, and extropy series `extropy_pgdusIWMeasure_eq` and `extropy_pgdusIWMeasure_nat` using `(-1)^k` and `Ring.choose` (`InfoMeasures.lean`).
