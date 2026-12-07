# Bounds for Monochromatic Solutions to $\{x+y,xy\}$ (`arXiv:2511.09365v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ben Green and Mehtaab Sawhney, *"Bounds for monochromatic solutions to
$\{x+y,xy\}$"* (`arXiv:2511.09365v2`, 2025-11-19), proving the double-exponential Ramsey bound
Theorem 1.1 (`thm_main`), its infinitary corollary (`infinite_monochromatic_sum_mul`), and the
matching single-exponential lower-bound construction (`exists_colouring_avoiding_sum_mul`) strictly
inside `namespace Papers.arxiv_2511_09365` and **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no custom axioms and no axiomatized external theorems.

## Formalization Notes

The notes below record three statement discrepancies identified during formalization of Ben Green and
Mehtaab Sawhney, *"Bounds for monochromatic solutions to $\{x+y,xy\}$"* (`arXiv:2511.09365v2`,
2025-11-19, `sums-products-main.tex`).
In all three cases, the paper's internal proofs and downstream applications already establish and
consume the corrected versions, and the main Ramsey theorem (`thm_main`) holds without change.
Each entry below links to both a compiled Lean counterexample to the literal printed statement and
the formalized theorem proving the corrected statement used in the paper.

### 1. Iterated Concatenation Exponent Direction

- **Source location**: `sums-products-main.tex:375–380` (`Lemma \ref{lem:input-concat-2-iter}`,
  `arXiv:2511.09365v2`).
- **Printed statement vs. proof**: The lemma states the upper-bound hypotheses as
  $T_i D_i \le (L'/\delta)^{C L^2} X$ and $H_i \le (L'/\delta)^{C L^2} T_i D_i$ (with $L'/\delta > 1$).
  However, the preceding single-step lemma (`Lemma \ref{lem:input-concat-2}`, line 365) requires
  $T D \le (\delta/L')^{50 L} X$ and $H \le (\delta/L')^{50 L} T D$, and the proof of
  `\label{lem:input-concat-2-iter}` (lines 389–395) invokes `\label{lem:input-concat-2}` twice;
  likewise, the downstream application in Section 5 (`sums-products-main.tex:660–662`) supplies the
  reciprocal bounds with $(\delta/L')^{C L^2}$.
- **Counterexample**: [`Concatenation.lean`](Papers/arxiv_2511_09365/Concatenation.lean) proves
  `Papers.arxiv_2511_09365.input_concat_iter_erratum_counterexample`: for every $\delta_0 > 0$,
  $C \ge 1$, and arbitrarily large threshold $X_0$, there exist valid parameters with $X \ge X_0$,
  $(1, 1, D_i)$-diophantine sets $S_i \subseteq [-4D_i, 4D_i]$, and a $1$-bounded indicator
  $\psi = \mathbf{1}_{[X, 2X)}$ satisfying the literal printed hypotheses (with $H_1 \approx
  (1/\delta)^C X$), yet whose $[2X] \times [H_1]^2 \times [H_2]^2$ box average is strictly smaller
  than $(\delta/L')^{C L^2}$ for all $q_1, q_2 \ge 1$.
- **Formalization**: `Papers.arxiv_2511_09365.input_concat_iter` (`Concatenation.lean`)
  replaces $(L'/\delta)^{C L^2}$ by $(\delta/L')^{C L^2}$ in the upper-bound hypotheses on $T_i D_i$
  and $H_i$ and proves the lemma in full.

### 2. Missing Squares or Square Root in Local $U^1_{\log}$ Comparison

- **Source location**: `sums-products-main.tex:1053–1056` (`Lemma \ref{gp-compar}`, Appendix A,
  `arXiv:2511.09365v2`).
- **Printed statement vs. proof**: The lemma states
  $$\|f\|_{U^1_{\log}[N; q, H]} \le \|f\|_{U^1_{\log}[N; \tilde q, \tilde H]} + O\Big(\frac{\log |H q|}{\log N} + \frac{\tilde H \tilde q}{H q}\Big),$$
  whereas its proof (`sums-products-main.tex:1058–1065`) bounds the *squared* norm:
  $$\|f\|_{U^1_{\log}[N; q, H]}^2 \le \|f\|_{U^1_{\log}[N; \tilde q, \tilde H]}^2 + O\Big(\frac{\log |H q|}{\log N} + \frac{\tilde H \tilde q}{H q}\Big).$$
  Taking square roots requires a square root on the $O(\cdot)$ error terms (which leaves the
  downstream deduction of `\label{main-sec3}` unaffected because only polynomial powers of $\delta$
  are tracked).
- **Counterexample**: [`U1NormComparisons.lean`](Papers/arxiv_2511_09365/U1NormComparisons.lean) proves
  `Papers.arxiv_2511_09365.gp_compar_erratum_counterexample`: for every $C > 0$, choosing
  $q = \tilde q = \tilde H = 1$, $H = 2^K$, $N = 2^{K^2}$ with $K$ sufficiently large, and
  $f = \mathbf{1}_{[2^{K-1}, 2^K]}$ satisfies $\|f\|_{U^1_{\log}[N;1,H]} \gg K^{-1/2}$ while
  $\|f\|_{U^1_{\log}[N;1,1]} + C\bigl(\frac{\log H}{\log N} + \frac{1}{H}\bigr) \ll K^{-1}$.
- **Formalized repairs**: `Papers.arxiv_2511_09365.u1LogNormSq_le_of_dvd` and
  `Papers.arxiv_2511_09365.u1LogNorm_le_of_dvd` (`U1NormComparisons.lean`) prove both the squared
  form from the proof and its unsquared square-root-error corollary.

### 3. Sign of the $\varepsilon$-Exponent in the Log-Free Weyl Bound

- **Source location**: `sums-products-main.tex:1072–1077` (`Lemma \ref{log-free-weyl}`, Appendix B, `arXiv:2511.09365v2`).
- **Printed statement vs. proof**: Equation `\label{log-free-0}` prints the rational-approximation
  bound as $\|\theta q\|_{\mathbb{R}/\mathbb{Z}} \le \varepsilon^{O_m(1)} X^{-m}$, omitting the
  minus sign in the exponent of $\varepsilon$ (compare `\label{with-logs}` on line 1082, which
  states $(\log X / \varepsilon)^{O_m(1)} X^{-m}$, and line 1085, which derives $\eta X^m \ll
  \varepsilon^{-1}$).
- **Counterexample**: [`PrimeExpSums.lean`](Papers/arxiv_2511_09365/PrimeExpSums.lean) proves
  `Papers.arxiv_2511_09365.log_free_weyl_erratum_counterexample`: for any constants $C_1, C_2 \ge 0$,
  taking $m = 1$, $\varepsilon = 1/12$, $X = N$ sufficiently large, and $\theta = 3 / (2 N)$ yields
  $\bigl|\sum_{n \le X} \Lambda(n) e(n \theta)\bigr| \ge \varepsilon X$, while for every
  $1 \le q \le \varepsilon^{-C_1}$, $\|\theta q\|_{\mathbb{R}/\mathbb{Z}} \ge \frac{3}{2N} >
  \varepsilon^{C_2} N^{-1}$ whenever $N$ is large enough that $q \le N/3$.
- **Formalization**: `Papers.arxiv_2511_09365.log_free_weyl` (`PrimeExpSums.lean`) states
  and proves the intended bound $\|\theta q\|_{\mathbb{R}/\mathbb{Z}} \le \varepsilon^{-C} X^{-m}$,
  which is then used via partial summation in `log_free_weyl_two`.

## Source & Attribution

- **Title**: *Bounds for monochromatic solutions to $\{x+y,xy\}$*
- **Author(s)**: Ben Green, Mehtaab Sawhney
- **Copyright**: Copyright © 2025 Ben Green, Mehtaab Sawhney (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.09365 (`arXiv:2511.09365v2`, formalized version `arXiv:2511.09365v2`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Dependencies

- **Formalized scope**: Covers all 29 formalizable compiled definitions, lemmas, propositions, and
  theorems in `sums-products-main.tex` (`arXiv:2511.09365v2`),
  including the sharp single-exponential lower-bound colouring on $[(3^r + 7)/2]$, the Fourier
  decomposition of a Selberg prime majorant, bilinear and almost-prime Diophantine estimates,
  Diophantine concatenation, the inverse theorem for bilinear-product correlations, local
  projection and energy-telescoping inequalities, Theorem 1.1, and the infinitary corollary.
- **Upstream dependencies**: All cited analytic number theory prerequisites (Siegel–Walfisz,
  Bombieri–Vinogradov, Farey arc decomposition, Vaughan's identity, Weyl differencing and Weyl's
  inequality, Ramanujan sums, divisor/totient bounds, and Meissel–Mertens estimates) are consumed
  from upstream `Mathlib`, `TauCeti`, and `PaperLib` modules.
- **Statement notes and discrepancies**:
  - Three printed statements in `arXiv:2511.09365v2` require minor statement repairs
    (`\label{lem:input-concat-2-iter}`, and `\label{log-free-weyl}`).
    Explicit Lean counterexamples to the literal printed statements and proofs of the repaired
    formulations are included and documented in `## Formalization Notes`.
  - In Proposition 5.1 (`\label{main-sec3}`, `sums-products-main.tex:532–535`), the printed
    hypotheses assume $P_1 < P_2$, whereas the proof (line 584) partitions $[P_1, P_2]$ into
    intervals $I$ with $\frac{3}{2} \le \max(I)/\min(I) \le 2$ (and Section 7 remarks, line 967,
    emphasize $\sum_{p \in \mathcal{P}} 1/p \gg 1$ is crucial). `main_sec3` makes explicit this
    tacit proof-implicit interval-ratio condition `(3 / 2 : ℝ) * P₁ ≤ P₂`, which holds with room
    to spare ($P_2 \ge P_1^2$) in the sole downstream application (`proj_ramsey_46`).

## Module Map

Root entry point: [`../arxiv-2511.09365.lean`](Papers/arxiv_2511_09365/) (re-exporting all 31
submodules below).

| Module | Mathematical Role |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2511_09365/Defs.lean) | Intervals, $1$-boundedness, averages (`unifAvg`, `logAvg`), difference operators, local $U^1_{\log}$ / $U^1$ norms |
| [`Averages.lean`](Papers/arxiv_2511_09365/Averages.lean) | Harmonic bounds, shift invariance (`ord_avg_shift`, `log_avg_shift`), `residue_split`, `frobenius_coin` |
| [`MultiplicativeAverages.lean`](Papers/arxiv_2511_09365/MultiplicativeAverages.lean) | Logarithmic dilation (`logAvg_dilate`), Elliott's inequality (`elliot_logAvg`), `iterLogAvg` |
| [`U1NormComparisons.lean`](Papers/arxiv_2511_09365/U1NormComparisons.lean) | Local $U^1_{\log}$ comparisons (`u1LogNormSq_le_of_dvd`, `u1LogNorm_le_of_dvd`) and `gp_compar_erratum_counterexample` |
| [`Projections.lean`](Papers/arxiv_2511_09365/Projections.lean) | Averaging projections `proj`, `almost_per_proj`, `u1LogNorm_proj_sub_le`, `tel_help`, `maximal`, `avg_max` |
| [`DiophantineBasic.lean`](Papers/arxiv_2511_09365/DiophantineBasic.lean) | $(L, L', D)$-diophantine sets (`IsDiophantine`), `vino_lemma`, circle Fourier tools |
| [`WeylMinor.lean`](Papers/arxiv_2511_09365/WeylMinor.lean) | Polynomial Weyl estimates and reduced-residue Gauss sum decay |
| [`PrimeMajorantAux.lean`](Papers/arxiv_2511_09365/PrimeMajorantAux.lean) | Ramanujan-sum expansion and dyadic moments of the Selberg prime majorant |
| [`PrimeMajorantDecomp.lean`](Papers/arxiv_2511_09365/PrimeMajorantDecomp.lean) | Fourier decomposition of a Selberg prime majorant (`lem4point3`) |
| [`Diophantine.lean`](Papers/arxiv_2511_09365/Diophantine.lean) | Single-step Diophantine concatenation (`input_concat`, `input_concat_unif`) |
| [`Concatenation.lean`](Papers/arxiv_2511_09365/Concatenation.lean) | Iterated concatenation (`input_concat_iter`) and `input_concat_iter_erratum_counterexample` |
| [`PrimeExpSumsTypeI.lean`](Papers/arxiv_2511_09365/PrimeExpSumsTypeI.lean) | Type 0/I Vaughan sums, Fejér amplification, and progression helpers |
| [`PrimeExpSumsMinor.lean`](Papers/arxiv_2511_09365/PrimeExpSumsMinor.lean) | Log-power exponential sum estimate over primes (`exists_nat_approx_withLogs_vonMangoldt_pow`) |
| [`PrimeExpSums.lean`](Papers/arxiv_2511_09365/PrimeExpSums.lean) | Log-free Weyl estimates (`log_free_weyl`, `log_free_weyl_two`) and `log_free_weyl_erratum_counterexample` |
| [`AlmostPrimeDiophantineAux.lean`](Papers/arxiv_2511_09365/AlmostPrimeDiophantineAux.lean) | Sorting, prime-density, and dyadic-tail helpers for almost-prime Diophantine estimates |
| [`AlmostPrimeDiophantine.lean`](Papers/arxiv_2511_09365/AlmostPrimeDiophantine.lean) | Bilinear and almost-prime Diophantine estimates (`bilinear_standard`, `crit_estimate`) |
| [`PositivityScales.lean`](Papers/arxiv_2511_09365/PositivityScales.lean) | Lower-bound colouring (`exists_colouring_avoiding_sum_mul`), `iterLogAvg` calculus, and Section 7.1 scale hierarchy |
| [`Positivity.lean`](Papers/arxiv_2511_09365/Positivity.lean) | Multiplicative $\{x, xy\}$ positivity (`main_ramsey_statement`) |
| [`EnergyTelescoping.lean`](Papers/arxiv_2511_09365/EnergyTelescoping.lean) | Small/large projections (`large_proj_positivity`), monochromatic extraction, and infinitary bridge |
| [`InverseTheoremAux.lean`](Papers/arxiv_2511_09365/InverseTheoremAux.lean) | Almost-prime sets, `coprimality_lem`, and subdyadic prime blocks |
| [`InverseTheoremFourier.lean`](Papers/arxiv_2511_09365/InverseTheoremFourier.lean) | Dirichlet kernel $L^p$ estimates and `gowers_box_to_complexDyadicFourierSup` |
| [`InverseTheoremClaimAux.lean`](Papers/arxiv_2511_09365/InverseTheoremClaimAux.lean) | Auxiliary reductions from subblock averages to Gowers box norms |
| [`InverseTheoremClaim.lean`](Papers/arxiv_2511_09365/InverseTheoremClaim.lean) | Claim `gen-avg-tau` (`claim_gen_avg_l1`, `claim_gen_avg_fourier`) and `refute_eq306e` |
| [`InverseTheoremReductionAux.lean`](Papers/arxiv_2511_09365/InverseTheoremReductionAux.lean) | Reduction from `key-assump` to dyadic prime slice (`key_assump_to_dyadic_X`) |
| [`InverseTheoremReduction.lean`](Papers/arxiv_2511_09365/InverseTheoremReduction.lean) | Dichotomy (`dyadic_X_to_eq304a_or_eq304b`) and localization (`eq304a_to_eq306e`) |
| [`InverseTheoremCaseBAux.lean`](Papers/arxiv_2511_09365/InverseTheoremCaseBAux.lean) | Residue-class and subdyadic helpers for Case 2 (`eq304b`) |
| [`InverseTheoremCaseBThresholds.lean`](Papers/arxiv_2511_09365/InverseTheoremCaseBThresholds.lean) | Effective parameter thresholds for Case 2 (`caseB_thresholds`) |
| [`InverseTheoremCaseBSteps1to6.lean`](Papers/arxiv_2511_09365/InverseTheoremCaseBSteps1to6.lean) | Steps 1–6 reduction to quadratic difference averages in Case 2 |
| [`InverseTheoremCaseB.lean`](Papers/arxiv_2511_09365/InverseTheoremCaseB.lean) | Deduction of local $U^1_{\log}$-norm lower bound in Case 2 (`case_eq304b_implies_u1LogNorm`) |
| [`InverseTheorem.lean`](Papers/arxiv_2511_09365/InverseTheorem.lean) | Proposition 5.1 (`main_sec3`) combining reduction, Case 1 refutation, and Case 2 |
| [`MainTheorem.lean`](Papers/arxiv_2511_09365/MainTheorem.lean) | `proj_ramsey_46`, `desired_result`, Theorem 1.1 (`thm_main`), and `infinite_monochromatic_sum_mul` |

## Source Correspondence

| Source Reference (`sums-products-main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 1, Theorem 1.1 (`\label{thm:main}`, L203–205) | `thm_main` (`MainTheorem.lean`) |
| Section 1, Lower bound on $[(3^r+7)/2]$ (L208) | `exists_colouring_avoiding_sum_mul` (`PositivityScales.lean`) |
| Section 1.1, Infinitary corollary (L213) | `infinite_monochromatic_sum_mul`, `infinite_monochromatic_sum_mul_pairs` (`MainTheorem.lean`) |
| Section 2, `\label{dioph-def}` | `IsDiophantine` (`DiophantineBasic.lean`) |
| Section 2, `\label{vino-lemma}` | `vino_lemma` (`DiophantineBasic.lean`) |
| Section 2, `\label{non-log-u1-def}` | `u1LogNorm`, `u1Norm` (`Defs.lean`) |
| Section 2, `\label{lem:input-concat}` | `input_concat` (`Diophantine.lean`) |
| Section 2, `\label{lem:input-concat-2}` | `input_concat_unif` (`Diophantine.lean`) |
| Section 2, `\label{lem:input-concat-2-iter}` | `input_concat_iter`, `input_concat_iter_erratum_counterexample` (`Concatenation.lean`) |
| Section 3, `\label{bilinear-standard}` | `bilinear_standard` (`AlmostPrimeDiophantine.lean`) |
| Section 3, `\label{lem:crit-estimate}` | `crit_estimate` (`AlmostPrimeDiophantine.lean`) |
| Section 4, `\label{lem4point3}` | `lem4point3` (`PrimeMajorantDecomp.lean`) |
| Section 5, Proposition 5.1 | `main_sec3` (`InverseTheorem.lean`) |
| Section 5.1, `\label{coprimality-lem}` | `coprimality_lem` (`InverseTheoremAux.lean`) |
| Section 5.2, Claim `\label{gen-avg-tau}` | `claim_gen_avg_l1`, `claim_gen_avg_fourier` (`InverseTheoremClaim.lean`) |
| Section 6, `\label{maximal}` | `proj`, `almost_per_proj`, `u1LogNorm_sub_proj_le`, `tel_help`, `maximal`, `avg_max` (`Projections.lean`) |
| Section 7.1–7.2, `\label{main-ramsey-statement}` | `paramK`, `paramT`, `paramV`, `paramN0`, `bSet0`, `scaleH`, `primeSetP` (`PositivityScales.lean`), `main_ramsey_statement` (`Positivity.lean`) |
| Section 7.3, `\label{proj-ramsey-44}`–`\label{proj-ramsey-46}`, `\label{desired-result}` | `large_proj_positivity` (`EnergyTelescoping.lean`), `proj_ramsey_46`, `desired_result` (`MainTheorem.lean`) |
| Appendix A, `\label{frobenius-coin}` | `ord_avg_shift`, `log_avg_shift`, `residue_split`, `frobenius_coin` (`Averages.lean`) |
| Appendix A, `\label{lem:Elliot}` | `logAvg_dilate`, `elliot_logAvg` (`MultiplicativeAverages.lean`) |
| Appendix A, `\label{gp-compar}` | `u1LogNormSq_le_of_dvd`, `u1LogNorm_le_of_dvd`, `gp_compar_erratum_counterexample` (`U1NormComparisons.lean`) |
| Appendix B, `\label{log-free-weyl-2}` | `log_free_weyl`, `log_free_weyl_two`, `log_free_weyl_erratum_counterexample` (`PrimeExpSums.lean`) |

## Verification

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2511_09365'
```
