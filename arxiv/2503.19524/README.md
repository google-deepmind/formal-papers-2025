# Formalization of `arXiv:2503.19524v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Subhashree Patra and Subarna Bhattacharjee, *"Use of Lambert $W$ function in the simulation of Weibull and non-Weibull distributions"*, `arXiv:2503.19524v1` (compiled text in `main.tex` up to `\end{document}` at line 1462; excluding `\begin{comment}...\end{comment}` draft blocks and `%`-commented planned Sections 5–6).

All formalized definitions, theorems, and counterexamples live in `namespace Papers.arxiv_2503_19524` and are proved without `sorry` strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Every compiled mathematical claim in Sections 2–4—including the Lambert $W$ preliminaries, all 14 closed-form Weibull models, all 6 Lambert-$W$-tractable Weibull models (Propositions 1–5) plus failure-rate/bathtub analysis for $WL$, all 4 non-Lambert Weibull models ($XLW, AW, NK, W_5$), and all 5 non-Weibull models (Propositions 6–10)—is formalized, together with explicit counterexamples and sharp repairs in [Formalization Notes](#formalization-notes) for source statement discrepancies in boundary parameter constraints and inverse-CDF/CDF formulas.

## Source & Attribution

- **Title**: *Use of Lambert W function in the simulation of Weibull and non-Weibull distributions*
- **Author(s)**: Subhashree Patra, Subarna Bhattacharjee
- **Copyright**: Copyright © 2025 Subhashree Patra, Subarna Bhattacharjee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.19524 (`arXiv:2503.19524v1`); arXiv stat.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Source section (`main.tex`) | Mathematical contents |
| :--- | :--- | :--- |
| `Papers.arxiv_2503_19524.QuantileFramework` | Sections 1–4 (shared infrastructure) | `measureOfCdf`, `IsCdf` constructors (`Ici`, `Ioi 0`, `Ioo`), quantile and inverse-transform `MeasurePreserving` bridges, `hazardRate` helper, and general `lambertW_*_exp_eq_iff` solvers. |
| `Papers.arxiv_2503_19524.LambertWOverview` | Section 2 (lines 285–307) | Defining equation `lambertW_defining_eq`, Euler tree function `eulerTree`, branch classification `mul_exp_real_branches_iff`, branch separation, power series `lambertW_hasSum_series`, and seven-term truncation `lambertWSeries_partialSum_seven`. |
| `Papers.arxiv_2503_19524.ClosedFormWeibullBasic` | Sections 3.1.1, 3.1.3, 3.1.4 (lines 329–371, 443–470) | CDFs, Borel probability measures, quantiles, and simulation theorems for $W_2(a, b)$, $GW(a, b)$, $TLW(a, b)$, $FW(a, b)$, $P(a, b)$, $KW_4(a, b, c, d)$, and $EKumW(a, b, c, d, e)$; bridges to `weibullMeasure`, `gompertzMeasure`, `gumbelMeasure`, `kumaraswamyMeasure`, and `propRevHazardMeasure`. |
| `Papers.arxiv_2503_19524.ClosedFormWeibullThreeParam` | Section 3.1.2 (lines 372–442) | CDFs, Borel probability measures, quantiles, and simulation theorems for $MS(a, b, c)$, $XTG(a, b, c)$, $KW_3(a, b, c)$, $GW_3(a, b, c)$, $EW(a, b, c)$, $GPW(a, b, c)$, and $OW(a, b, c)$; `propRevHazardMeasure` bridge for $MS$. |
| `Papers.arxiv_2503_19524.IntractableWeibullThree` | Section 3.2.1 (lines 897–963) | $WL(a, b, c)$ (`quantile_wlMeasure` / Prop. 1, `wlMeasure_zero`, `hazardRate_wlMeasure`, `hasDerivAt_wlHazardRate`, `isIFR_wlMeasure`, `wlHazardRate_bathtub`, `isDFR_wlMeasure_zero`), $IW(a, b, c)$ (`quantile_iwMeasure` / Prop. 2), and $XLW(a, b, c)$ (`quantile_xlwMeasure_eq_iff`, `xlwQuantile_equation`, `xlwMeasure_zero_left`). |
| `Papers.arxiv_2503_19524.IntractableWeibullExt` | Sections 3.2.2–3.2.3 (lines 964–1067) | $GMW(a, b, c, d)$ (Prop. 3, `propRevHazardMeasure` bridge), $SMW(a, b, c, d)$ (Prop. 4, shift pushforward), $AW(a, b, c, d)$ (implicit characterization), $NK(a, b, c, d)$ (implicit characterization), $KMW(a, b, c, d, \mu)$ (Prop. 5, Kumaraswamy–`WL` composition), and $W_5(a, b, c, d, e)$ (implicit characterization and $d = e$ Kies specialization). |
| `Papers.arxiv_2503_19524.NonWeibull` | Section 4 (lines 1166–1312) | $MLL(a, b, c)$ (Prop. 6 + `mllMeasure_zero` / $c = 0$ case), $GM(a, b, c)$ (Prop. 7 via `gompertzMakehamMeasure` / `expMeasure`), $MPL(a, b, c, d)$ (Prop. 8 + $d = 1$ bridge to $MLL$), repaired $MPIV(a, b, c, d, \mu)$ (Prop. 9 + shift bridge to $MPL$), and repaired $MLN(a, b, c, d, \mu)$ (Prop. 10 + `mlnMeasure_zero` / `Real.erfInv` bridge). |
| `Papers.arxiv_2503_19524.ErrataCounterexamples` | — | Explicit counterexamples (`¬ IsCdf`, wrong quantiles, wrong support cutoffs/bounds, $c = 0$ non-bathtub hazard, and intermediate exponent mismatch) corresponding to [Formalization Notes](#formalization-notes). |

## Canonical Library Foundations

The formalization builds directly on canonical shared definitions and theorems from `Mathlib`, `TauCeti`, and `PaperLib`:

- **Lambert $W$ and series**: `Real.lambertW`, `Real.lambertWNeg`, `Real.lambertWSeriesTerm`, and `Real.treeSeriesTerm` from `PaperLib.Analysis.SpecialFunctions.{LambertW,LambertWBranches,LambertWSeries}`.
- **CDFs, quantiles, and simulation**: `ProbabilityTheory.IsCdf`, `IsCdf.toStieltjesFunction`, `MeasureTheory.Measure.quantile`, `Measure.map_quantile_volume_Ioo`, and `Measure.measurable_quantile` from `PaperLib.Probability.Cdf.Basic`, `TauCeti.Probability.Quantile`, and `TauCeti.Probability.Quantile.Map`.
- **Reliability and aging**: `ProbabilityTheory.survivalFun`, `ProbabilityTheory.hazardRate`, `IsIFR`, `IsDFR`, and `propRevHazardMeasure` from `PaperLib.Statistics.Survival.{HazardAging,MonotoneHazard,ReversedHazard}`.
- **Standard distributions and error function**: `weibullMeasure`, `gompertzMeasure`, `gumbelMeasure`, `kumaraswamyMeasure`, `logLogisticMeasure`, `logNormalMeasure`, `ProbabilityTheory.gompertzMakehamMeasure`, `expMeasure`, `gaussianReal`, `gaussianPDFReal`, `TauCeti.Real.erf`, and `Real.erfInv` from `Mathlib`, `TauCeti`, and `PaperLib.Probability.Distributions.GompertzMakeham`.

## Correspondence Between Source Statements and Lean Theorems

- **Section 2 (`main.tex:285–307`)**: `lambertW_defining_eq`, `eulerTree_eq_mul_exp`, `eulerTree_hasSum_series`, `lambertW_principal_branch`, `lambertW_secondary_branch`, `mul_exp_real_branches_iff`, `lambertWNeg_lt_neg_one_lt_lambertW`, `lambertW_hasSum_series`, `lambertWSeries_partialSum_seven`.
- **Section 3.1.1 (`main.tex:329–371`)**: `quantile_w2Measure`, `w2Measure_eq_weibullMeasure`, `quantile_gw2Measure`, `gw2Measure_eq_gompertzMeasure`, `quantile_tlwMeasure`, `tlwMeasure_eq_neg_gumbelMeasure`, `quantile_fwMeasure` (repaired), `quantile_phamMeasure` (together with `measurePreserving_*Quantile`).
- **Section 3.1.2 (`main.tex:372–442`)**: `quantile_msMeasure`, `msMeasure_eq_propRevHazardMeasure`, `quantile_xtgMeasure` (repaired), `quantile_kw3Measure`, `quantile_gw3Measure` (with repaired support `(a * c) ^ (-(1 / b))`), `quantile_ewMeasure` (repaired), `quantile_gpwMeasure`, `quantile_owMeasure` (together with `measurePreserving_*Quantile`).
- **Sections 3.1.3–3.1.4 (`main.tex:443–470`)**: `quantile_kiesWeibullMeasure`, `quantile_ekumwMeasure` (repaired), `ekumwCdf_eq_kumaraswamy_comp_weibull`, `ekumwMeasure_eq_propRevHazard`, `measurePreserving_{kiesWeibull,ekumw}Quantile`.
- **Section 3.2.1 (`main.tex:897–963`)**:
  - **Proposition 1 (`WL`)**: `quantile_wlMeasure`, `measurePreserving_wlQuantile`, `wlMeasure_zero`, `hazardRate_wlMeasure`, `hasDerivAt_wlHazardRate`, `isIFR_wlMeasure` ($b \ge 1$), `wlHazardRate_bathtub` ($0 < b < 1, c > 0$, unique minimum at $t^* = (\sqrt{b} - b)/c$), `isDFR_wlMeasure_zero` ($c = 0, 0 < b \le 1$).
  - **Proposition 2 (`IW`)**: `quantile_iwMeasure`, `measurePreserving_iwQuantile`.
  - **Model `XLW` (no Lambert $W$ closed form)**: `isCdf_xlwCdf`, `quantile_xlwMeasure_eq_iff`, `xlwQuantile_equation`, `xlwMeasure_zero_left`.
- **Sections 3.2.2–3.2.3 (`main.tex:964–1067`)**:
  - **Proposition 3 (`GMW`)**: `quantile_gmwMeasure`, `measurePreserving_gmwQuantile`, `gmwMeasure_eq_propRevHazardMeasure`.
  - **Proposition 4 (`SMW`)**: `quantile_smwMeasure`, `measurePreserving_smwQuantile`, `smwMeasure_eq_map_add`.
  - **Models `AW`, `NK` (no Lambert $W$ closed form)**: `quantile_awMeasure_eq_iff`, `awQuantile_equation`, `quantile_nkMeasure_eq_iff`, `nkQuantile_equation`.
  - **Proposition 5 (`KMW`)**: `quantile_kmwMeasure`, `measurePreserving_kmwQuantile`, `kmwCdf_eq_kumaraswamy_comp_wl`.
  - **Model `W_5` (no Lambert $W$ closed form)**: `quantile_w5Measure_eq_iff`, `w5Quantile_equation`, `w5Cdf_eq_kiesWeibullCdf`.
- **Section 4 (`main.tex:1166–1312`)**:
  - **Proposition 6 (`MLL`)**: `quantile_mllMeasure`, `measurePreserving_mllQuantile`, `quantile_mllMeasure_zero`, `mllMeasure_zero`.
  - **Proposition 7 (`GM`)**: `quantile_gompertzMakehamMeasure`, `measurePreserving_gmQuantile_gompertzMakehamMeasure`, `quantile_gmMeasure`, `measurePreserving_gmQuantile`, `gmMeasure_eq_gompertzMakehamMeasure`, `gmMeasure_zero_left`, `gmMeasure_zero_right`.
  - **Proposition 8 (`MPL`)**: `quantile_mplMeasure`, `measurePreserving_mplQuantile`, `mplMeasure_one`.
  - **Proposition 9 (`MPIV`, repaired)**: `quantile_mpivMeasure`, `measurePreserving_mpivQuantile`, `mpivMeasure_eq_map_add`, `mpivQuantile_eq_add_mplQuantile`.
  - **Proposition 10 (`MLN`, repaired)**: `quantile_mlnMeasure`, `measurePreserving_mlnQuantile`, `mlnMeasure_zero`, `quantile_gaussianReal_zero_one`, `mlnQuantile_eq_erfInv`.

## Verification Scope & Formalization Notes

- Each continuous lifetime or real-line distribution is defined via its CDF `F : ℝ → ℝ` satisfying `ProbabilityTheory.IsCdf F` and realized as a Borel probability measure via `measureOfCdf F` or directly via canonical measures (such as `ProbabilityTheory.gompertzMakehamMeasure` and `expMeasure` for `GM(a, b, c)`), with `NullSingletonClass` proved for every family and canonical measure bridges proved for all special/boundary cases.
- Inverse-transform simulation is proved for every explicit-quantile model as `MeasurePreserving Q (volume.restrict (Ioo (0 : ℝ) 1)) μ` via `Measure.map_quantile_volume_Ioo`.
- Although Propositions 1–10 write $Q(u) \approx \dots$, using the principal real branch $W_0$ (`Real.lambertW`) on strictly positive arguments turns every repaired formula into the **exact** quantile function on $u \in (0, 1)$, so all ten propositions are proved as exact equalities.
- Several models require strict positivity on parameters where the compiled text states $\ge 0$ or $\mathbb{R}$, and several inverse CDFs/CDFs contain formula or support typos; all are documented with compiling counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Formalization Notes

All notes below refer to the compiled LaTeX source `main.tex` (`arXiv:2503.19524v1`, through `\end{document}` at line 1462). Every discrepancy below falls under the minor/repairable category: each is witnessed by an explicit compiling counterexample strictly under standard Lean axioms in [`Papers.arxiv_2503_19524.ErrataCounterexamples`](Papers/arxiv_2503_19524/ErrataCounterexamples.lean), paired with a sharp repaired statement and full proof in the main formalization.

### 1. Inverse-CDF, Support, and CDF Statement Discrepancies

### 1.1 Flexible Weibull `FW(a, b)` (`main.tex:363`, Section 3.1.1 $(iv)$)
- **Compiled statement**: Writes the inverse CDF as
  $$t = \frac{-\ln\big[-\ln(1-u) \pm \sqrt{(\ln(-\ln(1-u)))^2 + 4ab}\big]}{2a}.$$
- **Discrepancy**: Solving $\exp(-\exp(at - b/t)) = 1 - u$ yields $at - b/t = y$ where $y = \ln(-\ln(1-u))$, i.e., $at^2 - yt - b = 0$, whose unique positive root is $\frac{y + \sqrt{y^2 + 4ab}}{2a}$. The compiled formula introduces an extraneous outer $-\ln$ and retains a $\pm$ branch (where the minus branch makes the source's inner log argument negative and also makes the repaired quadratic root negative).
- **Lean counterexamples**:
  - `Papers.arxiv_2503_19524.fw_erratum_plus_neg` (at $a = b = 1$, $u = 1/2$, $s = +1$: `fwSourceQuantile 1 1 (1 / 2) 1 < 0`, `fwCdf 1 1 (...) ≠ 1 / 2`, and `fwSourceQuantile 1 1 (1 / 2) 1 ≠ (fwMeasure 1 1).quantile (1 / 2)`).
  - `Papers.arxiv_2503_19524.fw_erratum_minus_branch_neg` (at $a = b = 1$, $u = 1/2$: the minus-branch log argument and minus-branch quadratic root are both strictly negative).
- **Repair**: `fwQuantile` and `quantile_fwMeasure` in `ClosedFormWeibullBasic.lean` take the positive quadratic root $(y + \sqrt{y^2 + 4ab}) / (2a)$.

### 1.2 Modified Weibull Extension `XTG(a, b, c)` (`main.tex:393`, Section 3.1.2 $(ii)$)
- **Compiled statement**: Prints $t = a[\ln\{1 - \frac{1}{ab}\ln(1-u)\}]^{1/c}$.
- **Discrepancy**: In $\bar{F}_X(t) = \exp\{ab(1 - \exp((t/b)^c))\}$ (`main.tex:388`), $t$ is scaled by $1/b$, so inverting yields leading factor $b$ rather than $a$.
- **Lean counterexample**: `Papers.arxiv_2503_19524.xtg_erratum_quantile` (at $a = 1$, $b = 2$, $c = 1$, $u = 1 - e^{-2}$: `(xtgMeasure 1 2 1).quantile u ≠ xtgSourceQuantile 1 2 1 u` and `xtgCdf 1 2 1 (xtgSourceQuantile 1 2 1 u) ≠ u`).
- **Repair**: `xtgQuantile` and `quantile_xtgMeasure` in `ClosedFormWeibullThreeParam.lean` use leading factor $b$.

### 1.3 Generalized Weibull `GW_3(a, b, c)` (`main.tex:404`, Section 3.1.2 $(iv)$)
- **Compiled statement**: States support $0 \le t \le (ac)^{1/b}$ alongside $\bar{F}_X(t) = (1 - a c t^b)^{1/c}$.
- **Discrepancy**: $1 - a c t^b = 0$ occurs at $t = (ac)^{-1/b}$, not $(ac)^{1/b}$. Whenever $ac > 1$, $(ac)^{-1/b} < (ac)^{1/b}$ and $1 - act^b < 0$ on $((ac)^{-1/b}, (ac)^{1/b}]$.
- **Lean counterexample**: `Papers.arxiv_2503_19524.gw3_erratum_support_bound` (at $a = 2, b = 1, c = 1$: `(2 * 1) ^ (-1) < (2 * 1) ^ 1`, at $t = 1$ we have `1 - 2 * 1 * 1 ^ 1 < 0`, `gw3Cdf 2 1 1 (1 / 2) = 1`, and `gw3Measure 2 1 1 (Ioi (1 / 2)) = 0`).
- **Repair**: `gw3Cdf` and `quantile_gw3Measure` in `ClosedFormWeibullThreeParam.lean` truncate at `(a * c) ^ (-(1 / b))`.

### 1.4 Extended Weibull `EW(a, b, c)` (`main.tex:417`, Section 3.1.2 $(v)$)
- **Compiled statement**: Prints $t = \frac{1}{b}\{\ln[\frac{(2a-1) + u(1-a)}{u}]\}^{1/c}$.
- **Discrepancy**: Solving $1 - \frac{a e^{-(bt)^c}}{1 - (1-a)e^{-(bt)^c}} = u$ gives $e^{(bt)^c} = \frac{1 - u(1-a)}{1 - u}$, rather than $\frac{(2a-1) + u(1-a)}{u}$.
- **Lean counterexample**: `Papers.arxiv_2503_19524.ew_erratum_quantile` (at $a = 2, b = 1, c = 1, u = 1/2$: `(ewMeasure 2 1 1).quantile (1 / 2) ≠ ewSourceQuantile 2 1 1 (1 / 2)` and `ewCdf 2 1 1 (ewSourceQuantile 2 1 1 (1 / 2)) ≠ 1 / 2`).
- **Repair**: `ewQuantile` and `quantile_ewMeasure` in `ClosedFormWeibullThreeParam.lean` use `(1 - u * (1 - a)) / (1 - u)`.

### 1.5 Exponentiated Kumaraswamy Weibull `EKumW(a, b, c, d, e)` (`main.tex:468`, Section 3.1.4 $(i)$)
- **Compiled statement**: Prints $(1 - u)^{1/c}$ inside the innermost radical instead of $u^{1/c}$.
- **Discrepancy**: With $\bar{F}_X(t) = 1 - [1 - \{1 - (1 - e^{-dt^e})^a\}^b]^c$, the CDF is $F_X(t) = [1 - \{1 - (1 - e^{-dt^e})^a\}^b]^c$, so solving $F_X(t) = u$ extracts $u^{1/c}$ rather than $(1 - u)^{1/c}$.
- **Lean counterexample**: `Papers.arxiv_2503_19524.ekumw_erratum_quantile` (at $a = b = d = e = 1, c = 2, u = 3/4$: `(ekumwMeasure 1 1 2 1 1).quantile (3 / 4) ≠ ekumwSourceQuantile 1 1 2 1 1 (3 / 4)` and `ekumwCdf 1 1 2 1 1 (...) ≠ 3 / 4`).
- **Repair**: `ekumwQuantile` and `quantile_ekumwMeasure` in `ClosedFormWeibullBasic.lean` replace $(1 - u)^{1/c}$ with $u^{1/c}$.

### 1.6 Proof of Proposition 4 (`SMW(a, b, c, d)`, `main.tex:1008, 1012, 1016`, Section 3.2.2 $(ii)$)
- **Compiled statement**: Intermediate equations print $\exp(\frac{c}{a}(t - d))$ in place of $\exp(\frac{c}{b}(t - d))$ when taking $b$-th roots of $(a(t - d))^b \exp(c(t - d))$. The Proposition 4 statement itself (`main.tex:998`) is unaffected and exact for $a, b, c > 0$.
- **Lean counterexample**: `Papers.arxiv_2503_19524.smw_erratum_proof_exponent` (at $a = c = 1, d = 0, t = 1, b = 2$: `(1 * (1 - 0) * Real.exp ((1 / 1) * (1 - 0))) ^ (2 : ℝ) ≠ (1 * (1 - 0)) ^ (2 : ℝ) * Real.exp (1 * (1 - 0))`).
- **Repair**: Corrected proof in `quantile_smwMeasure` (`IntractableWeibullExt.lean`).

### 1.7 Modified Pareto IV `MPIV(a, b, c, d, \mu)` (`main.tex:1257–1280`, Section 4 $(iv)$, Proposition 9)
- **Compiled statement**: States $t \ge 0$ (`main.tex:1258`), prints $-\beta$ in place of $-d$ in the proof (`main.tex:1267`), omits the factor $cb$ in `main.tex:1274`, and states Proposition 9 (`main.tex:1260–1261, 1278–1279`) as
  $$Q(u) \approx \frac{1}{cb} W\Big[\big((1 - u)^{-1/d} - 1\big)^b\Big] + \mu.$$
- **Discrepancy**: For $\mu > 0$, $t \in [0, \mu)$ makes $t - \mu < 0$ inside $(a(t-\mu))^{1/b}$; moreover, inverting $(a(t-\mu))^{1/b} e^{c(t-\mu)} = (1-u)^{-1/d} - 1$ gives $(cb(t-\mu)) e^{cb(t-\mu)} = \frac{cb}{a}((1-u)^{-1/d} - 1)^b$, so the missing parameter $a$ and scaling factor $\frac{cb}{a}$ must appear inside $W$.
- **Lean counterexamples**:
  - `Papers.arxiv_2503_19524.mpiv_erratum_source_support_not_isCdf` (`mpivSourceCdf` with the compiled `t ≥ 0` cutoff: at `a = b = c = d = μ = 1`, `mpivSourceCdf 1 1 1 1 1 (1 / 2) < 0` and `¬ IsCdf (mpivSourceCdf 1 1 1 1 1)`; at `a = c = d = μ = 1, b = 1 / 2`, `¬ IsCdf (mpivSourceCdf 1 (1 / 2) 1 1 1)` via non-monotonicity on `(0, 1]`).
  - `Papers.arxiv_2503_19524.mpiv_erratum_boundary_not_isCdf` (`¬ IsCdf (mpivCdf 0 1 1 1 0) ∧ ¬ IsCdf (mpivCdf 1 1 1 0 0)`).
  - `Papers.arxiv_2503_19524.mpiv_erratum_quantile` (at $a = 2, b = c = d = 1, \mu = 0, u = 1/2$: `(mpivMeasure 2 1 1 1 0).quantile (1 / 2) ≠ mpivSourceQuantile 1 1 1 0 (1 / 2)` and `mpivCdf 2 1 1 1 0 (...) ≠ 1 / 2`).
- **Repair**: `mpivCdf` supported on $(\mu, \infty)$ for $a, b, d > 0, c \ge 0, \mu \in \mathbb{R}$ and `mpivQuantile` / `quantile_mpivMeasure` (`NonWeibull.lean`) with argument `(c * b / a) * ((1 - u) ^ (-1 / d) - 1) ^ b`.

### 1.8 Modified Lognormal `MLN(a, b, c, d, \mu)` (`main.tex:1282`, Section 4 $(v)$, Proposition 10)
- **Compiled statement**: Defines $\Phi(t) = \frac{1}{\sqrt{2\pi}} \int_0^t e^{-t^2/2}\,dt$ starting at $0$, writes $\bar{F}_X(t) = 1 - \Phi(\frac{\ln(at)^b \exp(ct) - d}{\mu})$ omitting outer parentheses around $(at)^b \exp(ct)$, and prints $\exp(cx)$ on line 1291.
- **Discrepancy**: Because the lower limit of integration is $0$ rather than $-\infty$, $\Phi(x) < 1/2$ for every $x \in \mathbb{R}$, so the resulting function stays strictly below $1/2$ and never tends to $1$ as $t \to +\infty$. Moreover, even with the genuine standard normal CDF $\Phi$, parsing the unparenthesized $\ln(at)^b \exp(ct)$ literally as $(\ln((at)^b)) \exp(ct)$ yields a non-monotone function on $(0, \infty)$.
- **Lean counterexamples**:
  - `Papers.arxiv_2503_19524.mlnSourcePhi_lt_half` (`mlnSourcePhi x < 1 / 2` for every `x : ℝ`).
  - `Papers.arxiv_2503_19524.mln_erratum_source_not_isCdf` (`¬ IsCdf (mlnSourceCdf a b c d μ)` for all parameters `a b c d μ : ℝ`).
  - `Papers.arxiv_2503_19524.mln_erratum_literal_log_not_isCdf` (`mlnLiteralLogCdf 1 1 10 0 1 (1 / 2) < mlnLiteralLogCdf 1 1 10 0 1 (1 / 4) ∧ ¬ IsCdf (mlnLiteralLogCdf 1 1 10 0 1)`).
- **Repair**: `mlnCdf` in `NonWeibull.lean` uses the standard normal CDF `cdf (gaussianReal 0 1)` with `Real.log ((a * t) ^ b * Real.exp (c * t))`, yielding Proposition 10 (`quantile_mlnMeasure` and `mlnQuantile_eq_erfInv`).

### 2. Boundary Parameter Discrepancies (`\ge 0` / `\mathbb{R}` vs. Strict Positivity)

Several models list parameter constraints that permit boundary values where CDF normalization, monotonicity, or right-continuity fails:

- **Gompertz `GW(a, b)` (`main.tex:337`)**: States $b \in \mathbb{R}$; for $b < 0$, $\lim_{t \to \infty} F(t) = 1 - e^{a/b} < 1$ (and $b = 0$ divides by zero). Witness: `Papers.arxiv_2503_19524.gw2_erratum_not_isCdf` (`¬ IsCdf (gw2Cdf 1 (-1))`). Repair: $a, b > 0$ (`isCdf_gw2Cdf`).
- **Exponentiated Inverse Weibull `KW_3(a, b, c)` (`main.tex:397`)**: Notation `KW(a, b)` omits $c$ and states $b \in \mathbb{R}$; for $b < 0$ the CDF takes negative values. Witness: `Papers.arxiv_2503_19524.kw3_erratum_not_isCdf` (`¬ IsCdf (kw3Cdf 1 (-1) 1)`). Repair: $a, b, c > 0$ (`isCdf_kw3Cdf`).
- **Extended Weibull `EW(a, b, c)` (`main.tex:413`)**: Omits the constraint on $c$; at $c = 0$ the expression is bounded by $1 - e^{-1} < 1$, and for $c < 0$ it decreases on $(0, \infty)$. Witness: `Papers.arxiv_2503_19524.ew_erratum_nonpos_c_not_isCdf` (`¬ IsCdf (ewCdf 1 1 0) ∧ ¬ IsCdf (ewCdf 1 1 (-1))`). Repair: $a, b, c > 0$ (`isCdf_ewCdf`).
- **Lai–Xie–Murthy `WL(a, b, c)` bathtub failure rate (`main.tex:904`)**: States that $r(t) = a(b + ct)t^{b-1}e^{ct}$ is bathtub-shaped for $0 < b < 1$ under the standing hypothesis $c \ge 0$; at $c = 0$, $r(t) = a b t^{b-1}$ is strictly decreasing on $(0, \infty)$ with no minimum (`IsDFR` rather than bathtub-shaped). Witnesses: `Papers.arxiv_2503_19524.wl_erratum_bathtub_zero_c` (and `wlHazardRate_strictAntiOn_of_zero`, `isDFR_wlMeasure_zero` in `IntractableWeibullThree.lean`). Repair: `wlHazardRate_bathtub` enforces `hc : 0 < c`.
- **Inverse Modified Weibull `IW(a, b, c)` (`main.tex:928`)**: States $a, b, c \ge 0$; fails normalization at $b = 0$, while at $a = 0$ `iwCdf 0 1 1` breaks right-continuity at $0$ under the $F(0) = 0$ cutoff (`iw_erratum_boundary_not_isCdf`), and even its genuine right-continuous extension `if t < 0 then 0 else 1` (`= cdf (Measure.dirac 0)`) carries a unit atom at $0$ and is discontinuous at $0$ (`iw_erratum_zero_a_rc_extension`), violating Section 3's standing assumption of a continuous nonnegative random variable (`main.tex:326`) as well as dividing by $a = 0$ in Proposition 2. Repair: $a, b > 0, c \ge 0$ (`isCdf_iwCdf`), and $c > 0$ for `quantile_iwMeasure`.
- **Shifted Modified Weibull `SMW(a, b, c, d)` (`main.tex:995`)**: States $a, b, c, d \ge 0$; vanishes identically at $a = 0$ and jumps at $d$ when $b = 0$. Witness: `Papers.arxiv_2503_19524.smw_erratum_zero_a_not_isCdf` (`¬ IsCdf (smwCdf 0 1 1 0)`). Repair: $a, b > 0, c \ge 0, d \in \mathbb{R}$ (`isCdf_smwCdf`), and $c > 0$ for `quantile_smwMeasure`.
- **Additive Weibull `AW(a, b, c, d)` (`main.tex:1028`)**: States both $a, b, c, d > 0$ and $a, b, c, d \ge 0$; vanishes identically at $a = c = 0$, while at $c > 0, d = 0$ `awCdf 1 1 1 0` breaks right-continuity at $0$ under the $F(0) = 0$ cutoff (`aw_erratum_boundary_not_isCdf`), and even its genuine right-continuous extension `if t < 0 then 0 else 1 - exp (-t - 1)` carries an atom of mass $1 - e^{-1}$ at $0$ and is discontinuous at $0$ (`aw_erratum_zero_d_rc_extension`), violating Section 3's continuous nonnegative random variable assumption (`main.tex:326`). Repair: $a, b, c, d > 0$ (`isCdf_awCdf`).
- **Nadarajah–Kotz Weibull `NK(a, b, c, d)` (`main.tex:1029`)**: States $a, d > 0, b, c \ge 0$; vanishes identically at $c = 0$. Witness: `Papers.arxiv_2503_19524.nk_erratum_zero_c_not_isCdf` (`¬ IsCdf (nkCdf 1 1 0 1)`). Repair: $a, c, d > 0, b \ge 0$ (`isCdf_nkCdf`).
- **Non-Weibull boundary cases (`MLL`, `GM`, `MPL`, `MLN`, `main.tex:1171, 1196, 1236, 1282`)**: Source states $\ge 0$ for all parameters in `MLL`, `GM`, `MPL` (and omits parameter positivity in `MLN`), which fails CDF normalization at $(a=0)$ or $(b=0, c=0)$ for `MLL`, $(a=b=0)$ for `GM`, $(d=0)$ for `MPL`, and $(b=0, c=0)$ for `MLN`—while `MLN` also violates monotonicity for $\mu < 0$ or $(b < 0, c = 0)$, and has domain singularities at $a = 0$ ($\ln 0$ undefined) and $\mu = 0$ (division by zero). Witnesses: `Papers.arxiv_2503_19524.nonweibull_errata_boundary_not_isCdf` and `Papers.arxiv_2503_19524.mln_erratum_boundary_not_isCdf` (`¬ IsCdf (mlnCdf 1 0 0 0 1) ∧ ¬ IsCdf (mlnCdf 1 1 0 0 (-1)) ∧ ¬ IsCdf (mlnCdf 1 (-1) 0 0 1)`). Repair: $a, b > 0, c \ge 0$ for `MLL` (with `mllMeasure_zero` / `quantile_mllMeasure_zero` handling $c = 0$ and `quantile_mllMeasure` handling $c > 0$), $a, b \ge 0, (a > 0 \lor b > 0), c > 0$ for `GM` (and $a, b, c > 0$ for `quantile_gmMeasure`), $a, b, d > 0, c \ge 0$ for `MPL` (and $c > 0$ for `quantile_mplMeasure`), and $a, b, \mu > 0, c \ge 0, d \in \mathbb{R}$ for `MLN` (with `mlnMeasure_zero` handling $c = 0$ and `quantile_mlnMeasure` handling $c > 0$).
- **Modified Pareto IV `MPIV(a, b, c, d, \mu)` (`main.tex:1258`)**: States $a, b, c, d, \mu \ge 0$ and $t \ge 0$; vanishes identically at $a = 0$ or $d = 0$ (while $b = 0$ divides by zero in $1/b$), and for $\mu > 0$ violates $[0, 1]$ bounds / monotonicity on $0 \le t < \mu$. Witnesses: `Papers.arxiv_2503_19524.mpiv_erratum_boundary_not_isCdf` and `Papers.arxiv_2503_19524.mpiv_erratum_source_support_not_isCdf`. Repair: $a, b, d > 0, c \ge 0, \mu \in \mathbb{R}$ supported on $(\mu, \infty)$ (`isCdf_mpivCdf`), with $c > 0$ for `quantile_mpivMeasure`.

### 3. Exact Quantiles vs. `\approx` and Minor Source Typos

- **Exactness in Propositions 1–10 (`main.tex:907–1311`)**: Each proposition writes $Q(u) \approx \dots$; using the principal real branch $W_0$ (`Real.lambertW`) on positive arguments, every (repaired) formula yields the exact quantile function `(μ.quantile u) = Q u` for every $u \in (0, 1)$, as well as exact inverse-transform simulation `MeasurePreserving Q (volume.restrict (Ioo 0 1)) μ`. Notice that Propositions 1, 2, 4, 6, 8, 9, and 10 additionally require $c > 0$ (with Propositions 2 and 4 also requiring $a, b > 0$, and Proposition 7 requiring $a, b, c > 0$) because their formulas contain factors of $1/c$ (or $b/c$, $c/b$ inside $W$).
- **Minor typographical remarks**:
  - `main.tex:291`: $W(z) e^{w(z)} = z$ prints lowercase $w(z)$ in the exponent.
  - `main.tex:436`: Odd Weibull inverse CDF opens `\bigg\{ \bigg(` and closes `\bigg\}` without closing the inner parenthesis.
  - `main.tex:931`: Proposition 2 (for `IW(a, b, c)`) prints `WL(a,b,c)` in place of `IW(a,b,c)`.
  - `main.tex:1291`: Proof of Proposition 10 prints $\exp(cx)$ in place of $\exp(ct)$.
