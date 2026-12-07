# MacMahon-type $q$-series (`arXiv:2512.00978v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mircea Merca, *"MacMahon-type $q$-series"* (`arXiv:2512.00978v1`, `elsarticle-template-num-names_1.tex`), formalized in `namespace Papers.arxiv_2512_00978` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *MacMahon-type $q$-series*
- **Author(s)**: Mircea Merca
- **Copyright**: Copyright © 2025 Mircea Merca (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.00978 (`arXiv:2512.00978v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, constructions, worked numerical examples, lemmas, theorems, and corollaries in the compiled text of `elsarticle-template-num-names_1.tex` (up to `\end{document}` at line 837), stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- `TauCeti.qPochhammer`, `TauCeti.qPochhammerInf` (`PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer`)
- `QAnalogue.qBinom`, `QAnalogue.polyQBinom`, `QCalculus.phi21`, and $q$-binomial/Euler series (`PaperLib.Analysis.QCalculus.{Basic,QGauss}`)
- `Nat.Partition.overpartitions`, `overpartitionCount`, `overpartitionSeries`, `oddDistinctParts`, `podCount`, `podSeries`, `oddDistincts`, `oddDistinctsSeries`, `partitionSeries` (`PaperLib.Combinatorics.Overpartition.{Basic,GeneratingSeries}`)
- `PowerSeries.ramanujanPhi`, `PowerSeries.ramanujanPsi` (`PaperLib.NumberTheory.QSeries.RamanujanTheta`)
- `TauCeti.divisorSumSeries`, `TauCeti.divisorSumAt` (`TauCeti.NumberTheory.ArithmeticFunction.Sigma.Evaluation`)

Every theorem compiles under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. Analytic series identities hold over arbitrary complete normed fields `𝕜` (`[NormedField 𝕜] [CompleteSpace 𝕜]`), generalizing $|q| < 1$ in $\mathbb{C}$ to $\lVert q \rVert < 1$, with three statement discrepancies logged and repaired (each backed by explicit compiling Lean counterexamples) in [Formalization Notes](#formalization-notes):

1. **Sharp convergence radius for Theorems 1 and 3**: the binomial sums diverge at $q = \pm 1/2$ ($\lVert q \rVert < 1$), hold unconditionally as formal identities in $\mathbb{Z}\llbracket X \rrbracket$, and converge analytically on the sharp domain $4\lVert q \rVert < (1 - \lVert q \rVert)^2$ ($\lVert q \rVert < 3 - 2\sqrt{2}$). Theorems 2 and 4 hold on all of $\lVert q \rVert < 1$.
2. **Boundary $m = 0$ / $n = 0$ for ${m \brack k}_q$ and `\label{Cauchy}`**: Cauchy's identity holds for $n \ge 1$ under the piecewise convention (`qBinomInt`), while defining `seriesH` via $q$-Pochhammer ratios (${}_2\phi_1$) covers all $m \ge 0$ (matching the Gaussian-polynomial series for $m \ge 1$).
3. **Shift $2 T_j$ vs. $T_j$ in the $\mathrm{pod}_{-2}(n)$ inequality (line 427)**: both the exact $2 T_j$-shifted equivalence and the literal $T_j$-shifted inequality hold for all $k, n \in \mathbb{N}$ (via monotonicity of $\mathrm{pod}_{-2}$), while at $(k, n) = (0, 1)$ the literal sum evaluates to $1 \neq 2$.

## Module Map

| Module | Contents & Main Source Correspondence |
| :--- | :--- |
| `Papers/arxiv_2512_00978.lean` | Umbrella re-export of all formalization modules. |
| [`Inversion.lean`](Papers/arxiv_2512_00978/Inversion.lean) | Inverse Chebyshev–Catalan kernel `invCoeffB` (Section 1, lines 338–345), rational/binomial/polynomial closed forms (`add_mul_invCoeffB`, `invCoeffB_eq_coeff_poly`), growth bounds, orthogonality (`sum_invCoeffB_mul_choose`, `sum_choose_mul_invCoeffB`), finite and $\mathbb{Z}\llbracket X \rrbracket$ inversion (`macMahonInversion_finset_iff`, `macMahonInversion_series_int`, Section 3), and formal-to-analytic Fubini bridge (`hasSum_eval_intPowerSeries`). |
| [`FalseTheta.lean`](Papers/arxiv_2512_00978/FalseTheta.lean) | Piecewise integer Gaussian polynomials `qBinomInt` (lines 289–297), Cauchy's $q$-binomial identity for $n \ge 1$ (`hasSum_qBinomInt_cauchy`, `tsum_qBinomInt_cauchy_zero_ne`), hypergeometric series `seriesH` / `seriesHPowerSeries` (lines 312–320, `seriesH_eq_phi21`, `seriesH_eq_tsum_qBinomInt`, `tsum_qBinomInt_zero_zero_ne_seriesH`, `tendsto_mul_seriesH_atTop`), and false-theta identities (`\label{Lemma1}`, `\label{Lemma2}`: `qPochhammerInf_sq_mul_tsum_div_eq_falseThetaV`, `qPochhammerInf_sq_sq_mul_tsum_div_eq_falseThetaW`, `falseThetaVSeries`, `falseThetaWSeries`). |
| [`Defs.lean`](Papers/arxiv_2512_00978/Defs.lean) | Partition functions `aCoeff`, `cCoeff`, `vCoeff`, `wCoeff`, `vTruncCoeff`, `wTruncCoeff` (Section 1, lines 198–286; Definition 1), worked examples (`vCoeff_one_three_five = 27`, `vCoeff_neg_one_three_five = 19`, `wCoeff_one_three_five = 22`), parity (`wCoeff_neg_one`), formal series `aSeries`–`wTruncSeries`, evaluation calculus `HasEvalAt`, analytic series `macMahonA`–`macMahonWTrunc`, Abstract factored forms (`macMahonV_one_eq`, `macMahonW_one_eq`), and $m \to \infty$ limits (`tendsto_macMahonVTrunc`, `tendsto_macMahonWTrunc`). |
| [`TruncatedTheorems.lean`](Papers/arxiv_2512_00978/TruncatedTheorems.lean) | Formal lift `seriesHWPowerSeries`, Theorem 1 (`\label{T1}`: `hasSum_choose_mul_vTruncSeries`, `hasSum_choose_mul_wTruncSeries`, `hasSum_choose_mul_macMahonVTrunc`, `hasSum_choose_mul_macMahonWTrunc`), sharp radius (`four_mul_lt_one_sub_sq_iff`), `q = ±1/2` divergence witnesses (`theorem1_{v,w,v_neg}_not_summable_at_{half,neg_half}`), and Theorem 2 (`\label{TT2}`: `vTruncSeries_eq_tsum_invCoeffB`, `wTruncSeries_eq_tsum_invCoeffB`, `macMahonVTrunc_eq_tsum_invCoeffB`, `macMahonWTrunc_eq_tsum_invCoeffB`). |
| [`ThetaAndPartitions.lean`](Papers/arxiv_2512_00978/ThetaAndPartitions.lean) | Combinatorial carriers `overpartitionPairs` / `overpartitionPairCount` (`overpartitionPairSeries_eq_sq`) and `podBipartitions` / `podBipartitionCount` (`podBipartitionSeries_eq_sq`), monotonicity of `podBipartitionCount` (`podBipartitionCount_mono`), and `HasEvalAt` bridges for pentagonal, partition, overpartition, `pod`, `Ramanujan` $\varphi(-q)$, and $\psi(q)$ series on $\lVert q \rVert < 1$. |
| [`InfiniteLimitTheorems.lean`](Papers/arxiv_2512_00978/InfiniteLimitTheorems.lean) | Pre-false-theta $m \to \infty$ limits (`hasSum_choose_mul_macMahon{V,W}_eq_qPochhammerInf`), Theorem 3 (`\label{T4}`: formal and sharp-radius analytic forms, $k = 0$ specializations `tsum_choose_mul_macMahon{V,W}_zero`, and `q = ±1/2` divergence witnesses), Theorem 4 (`\label{TT4}`: formal and $\lVert q \rVert < 1$ analytic forms `macMahon{V,W}_eq_tsum_invCoeffB`), Section 5 double sums (`macMahon{V,W}_eq_tsum_double_invCoeffB`), and the $j = 1$ sum-of-divisors Lambert identity (`vSeries_one_one_eq_divisorSumSeries`, `macMahonV_one_one_eq_divisorSumAt`, `tsum_lambert_divisor_eq_double_sum`). |
| [`PartitionCorollaries.lean`](Papers/arxiv_2512_00978/PartitionCorollaries.lean) | Analytic generating functions for $\overline{pp}(n)$ and $\mathrm{pod}_{-2}(n)$, coefficient nonnegativity for $\varepsilon = -1$, alternating triangular-number inequalities (`vCoeff_neg_one_ineq_iff_overpartitionPair`, `wCoeff_neg_one_ineq_iff_podBipartition`, `podBipartition_literal_alternating_sum_nonneg`, `podBipartition_literal_sum_ne_lhs`), and Ramanujan $\varphi(-q)^2$ / $\psi(q)^2$ expansions (`hasSum_sq_tsum_neg_mul_pow_sq`, `hasSum_sq_tsum_pow_tri`, `coeff_sq_rescale_neg_one_ramanujanPhi`, `coeff_sq_ramanujanPsi`). |

## Formalization Notes

All references below refer to the compiled LaTeX source of Mircea Merca, *"MacMahon-type $q$-series"*, `arXiv:2512.00978v1` (`elsarticle-template-num-names_1.tex`). Every counterexample and repaired statement below is proved in `namespace Papers.arxiv_2512_00978` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Analytic convergence domain in Theorems 1 and 3

- **Source location**: Section 1, Theorem 1 (`\label{T1}`, lines 323–333) and Theorem 3 (`\label{T4}`, lines 367–374, 429–434).
- **Statement discrepancy**: Both theorems assume $|q| < 1$, whereas the left-hand binomial series
  $$\sum_{j=k}^\infty (\mp 1)^{j-k} \binom{2j}{j-k} V_{j,m}^\pm(q), \qquad \sum_{j=k}^\infty (\mp 1)^{j-k} \binom{2j}{j-k} W_{j,m}^\pm(q)$$
  (and their $m \to \infty$ counterparts with $V_j^\pm(q)$ and $W_j^\pm(q)$) need not converge on all of $|q| < 1$. Because $\binom{2j}{j} \sim 4^j / \sqrt{\pi j}$ and the $n_i = 1$ term already contributes $(q / (1 \mp q)^2)^j$, the series diverges whenever $|q| \ge 3 - 2\sqrt{2} \approx 0.17157$ along the positive (for $\varepsilon = +1$) or negative (for $\varepsilon = -1$) real axis.
- **Explicit counterexamples at $q = \pm 1/2$ ($\lVert q \rVert < 1$)**:
  - `TruncatedTheorems.lean`: `theorem1_v_not_summable_at_half`, `theorem1_w_not_summable_at_half`, and `theorem1_v_neg_not_summable_at_neg_half` show that for $k = 0, m = 1$, $V_{j,1}^+(1/2) = W_{j,1}^+(1/2) = 2^j$ and $V_{j,1}^-(-1/2) = (-2)^j$, so the binomial sums are not summable (and their Lean `tsum` value $0$ differs from the right-hand side).
  - `InfiniteLimitTheorems.lean`: `theorem3_v_not_summable_at_half`, `theorem3_w_not_summable_at_half`, and `theorem3_w_neg_not_summable_at_neg_half` prove the same divergence and non-equality for $V_j^+(1/2)$, $W_j^+(1/2)$, and $W_j^-(-1/2)$ at $k = 0$.
- **Sharp repair**:
  - As formal power series in $\mathbb{Z}\llbracket X \rrbracket$, all four binomial identities hold unconditionally in the $X$-adic topology (`hasSum_choose_mul_vTruncSeries`, `hasSum_choose_mul_wTruncSeries`, `hasSum_choose_mul_vSeries`, `hasSum_choose_mul_wSeries`).
  - Analytically over any complete normed field `𝕜`, the identities hold on the sharp convergence region $4\lVert q \rVert < (1 - \lVert q \rVert)^2$ (equivalently $\lVert q \rVert < 3 - 2\sqrt{2}$ when $\lVert q \rVert < 1$, `four_mul_lt_one_sub_sq_iff`): `hasSum_choose_mul_macMahonVTrunc`, `hasSum_choose_mul_macMahonWTrunc`, `hasSum_choose_mul_macMahonV`, `hasSum_choose_mul_macMahonW`, together with the $k = 0$ specializations `tsum_choose_mul_macMahonV_zero` and `tsum_choose_mul_macMahonW_zero`.
  - Theorems 2 and 4, where the binomial sums are inverted via $B_{k,j} = O(k^2)$, converge on the full open unit disk $\lVert q \rVert < 1$.

### 2. Boundary case $m = 0$ / $n = 0$ under the piecewise $q$-binomial convention

- **Source location**: Section 1 (lines 292–296, 313–314) and Section 2 (`\label{Cauchy}`, lines 503–506).
- **Statement discrepancy**: Lines 292–296 define ${m \brack k}_q = 0$ outside $0 \le k \le m$ (`qBinomInt`). Under this convention, ${-1 + k \brack k}_q = 0$ for every $k \ge 0$, so:
  - In Cauchy's identity `\label{Cauchy}` (line 505, stated for "any nonnegative integer" $n$), at $n = 0$ the left-hand side evaluates to $0$ while the right-hand side $1 / (t; q)_0$ equals $1$ (`tsum_qBinomInt_cauchy_zero_ne` in `FalseTheta.lean` at $q = t = 1/2$).
  - In the definition of $H_{k,m}(q, z)$ (lines 313–314), at $(k, m) = (0, 0)$ the Gaussian-polynomial series on line 313 evaluates to $0$ (`tsum_qBinomInt_zero_zero_ne_seriesH` at $(q, z) = (1/2, 1/4)$), whereas the ${}_2\phi_1$ formula on line 314 and Theorem 1 at $(k, m) = (0, 0)$ give $H_{0,0}(q, z) = 1$.
- **Resolution**: `hasSum_qBinomInt_cauchy` and `tsum_qBinomInt_cauchy` prove Cauchy's identity for all $n \ge 1$; `seriesH` is defined via the $q$-Pochhammer ratios matching ${}_2\phi_1$ (`seriesH_eq_phi21`) for all $k, m \in \mathbb{N}$ (giving `seriesH_zero_right`: $H_{k,0}(q, z) = \delta_{k,0}$), and `seriesH_eq_tsum_qBinomInt` equates it with the Gaussian-polynomial sum for all $m \ge 1$.

### 3. Shift $2 T_j$ vs. $T_j$ in the $\mathrm{pod}_{-2}(n)$ inequality

- **Source location**: Section 1, line 427.
- **Statement discrepancy**: Following Theorem 3(ii), where the false-theta exponent is $j(j+1) - k^2 = 2 T_j - k^2$ (with $T_j = j(j+1)/2$), line 427 prints
  $$\sum_{j=k}^\infty (-1)^{j-k}\,\mathrm{pod}_{-2}(n - T_j + k^2) \ge 0$$
  rather than $\mathrm{pod}_{-2}(n - 2 T_j + k^2)$.
- **Explicit counterexample and resolution** (`PartitionCorollaries.lean`):
  - The generating-function identity equates $\sum_{j=k}^\infty \binom{2j}{j-k} w_j^-(n)$ with $\sum_{j=k}^\infty (-1)^{j-k} \mathrm{pod}_{-2}(n - 2 T_j + k^2)$ (`tsum_choose_mul_wCoeff_neg_one_eq_podBipartition`, yielding `wCoeff_neg_one_ineq_iff_podBipartition`).
  - At $(k, n) = (0, 1)$, the left-hand side equals $2$ whereas the literal $T_j$-shifted alternating sum equals $\mathrm{pod}_{-2}(1) - \mathrm{pod}_{-2}(0) = 2 - 1 = 1$ (`podBipartition_literal_sum_ne_lhs`).
  - By proving monotonicity of $\mathrm{pod}_{-2}(n)$ (`podBipartitionCount_mono`, `podBipartitionCountInt_mono`), consecutive terms in the literal $T_j$-shifted sum pair nonnegatively (`podBipartition_literal_alternating_sum_nonneg`), so both the exact $2 T_j$ inequality and the literal $T_j$ inequality hold unconditionally for all $k, n \in \mathbb{N}$ (`wCoeff_neg_one_ineq_iff_podBipartition_literal`).
