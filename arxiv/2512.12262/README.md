# On a Roll Again: Analysis of a Dice Removal Game

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *On a Roll Again: Analysis of a Dice Removal Game* (`arXiv:2512.12262v3`).

## Formalization Notes

# Statement Discrepancies and Formalization Notes (`arXiv:2512.12262v3`)

This document records boundary and domain discrepancies identified while formalizing Camellini, Ghantous, Lanocita, Mangiapanello, Miller, Tresch, and Yildirim, *On a Roll Again: Analysis of a Dice Removal Game* (`arXiv:2512.12262v3`, `onARollAgain-LongVersion.tex`).

## Source & Attribution

- **Title**: *On a Roll Again: Analysis of a Dice Removal Game*
- **Author(s)**: Francesco Camellini, Wissam Ghantous, Andrea M. Lanocita, Layna E. Mangiapanello, Steven J. Miller, Garrett Tresch, Elif Z. Yildirim
- **Copyright**: Copyright © 2026 Francesco Camellini, Wissam Ghantous, Andrea M. Lanocita, Layna E. Mangiapanello, Steven J. Miller, Garrett Tresch, Elif Z. Yildirim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.12262 (`arXiv:2512.12262v3`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Source file**: `onARollAgain-LongVersion.tex` (`arXiv:2512.12262v3`, compiled body lines 1–991 up to `\end{document}`).
- **Completeness**: All definitions, examples, lemmas, propositions, theorems, and analytical figure comparisons across Sections 1–5 and Appendices A–C are formalized. Discrepancies in the preprint are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`:
  1. In Proposition 3.1 (Equation (3.1)), the factored probability mass formula contains $1 / q^k - 1$ where $q = 1 - 1/s$, which divides by zero at the boundary case $s = n = 1$ (`prop_nonRecDistrib_boundary_s_eq_one`); we formalize both the exact factored formula for $1 < s$ (`measureReal_maxThrow_eq`) and the unfactored polynomial formula valid for all $s \ge n > 0$ (`measureReal_maxThrow_eq_unfactored`).
  2. In Appendix B, Lemma B.2 (Cauchy–Hadamard), uniform convergence of an entire real power series is stated globally on $\mathbb{R}$ rather than on compact intervals $[-R, R] \subset \mathbb{R}$; we prove that global uniform convergence on $\mathbb{R}$ holds only for polynomials (`eventually_eq_zero_of_tendstoUniformly_powerSeries`) and formalize the compact-interval uniform convergence (`tendstoUniformlyOn_powerSeries_Icc_of_root_tendsto_zero`) and global continuity (`continuous_tsum_powerSeries_of_root_tendsto_zero`) used in Theorems B.3 and B.4.
  3. In Appendix A, proof of Lemma A.1 (line 806), an intermediate display prints $(1 - x)^2$ instead of $(1 - x)^3$ in the denominator (`lemma_series_display_typo_counterexample`), while the stated Equation (A.1) correctly uses $(1 - a^b)^3$.

## Module Overview

- **[`Papers/arxiv_2512_12262.lean`](Papers/arxiv_2512_12262/)** (`Papers.arxiv_2512_12262`): Top-level module re-exporting all six formalization modules.
- **[`InitialConsiderations.lean`](Papers/arxiv_2512_12262/InitialConsiderations.lean)** (Sections 1 & 2): Single-turn rolls (`Turn`, `IsSuccessfulRoll`, `removedCount`), the single-turn binomial law `Bin(k, 1/s)` (`hasLaw_removedCount`), possibly infinite games (`Game`), finite termination and elimination signatures (`Game.IsFinite`, `Game.duration`, `Game.signatureList`, `Game.signature`), the four-dice six-faced finite and infinite examples (`exampleGame46`, `infiniteGame46`), and the exact count $2^{n-1}$ of valid signatures (`ncard_validSignatures`, `validSignatures_four_six`).
- **[`SeriesAndGeneratingFunctions.lean`](Papers/arxiv_2512_12262/SeriesAndGeneratingFunctions.lean)** (Appendices A & B): Arithmetico-geometric series (`tsum_succ_mul_rpow_of_abs_rpow_lt_one`, `tsum_succ_sq_mul_rpow_of_abs_rpow_lt_one`, and `lemma_series_display_typo_counterexample`), exponential generating function binomial convolution (`egf_mul_eq`), compact-interval Cauchy–Hadamard uniform convergence (`tendstoUniformlyOn_powerSeries_Icc_of_root_tendsto_zero`), algebraic recurrences and uniqueness for the closed-form first and second moments (`eq_nonRecExpectedValueFormula_of_recurrence`, `eq_nonRecSecondMomentFormula_of_recurrence`), and algebraic lower bounds (`inv_le_nonRecExpectedValueFormula`, `one_sub_div_sq_le_nonRecVarianceFormula`).
- **[`SubsequentThrows.lean`](Papers/arxiv_2512_12262/SubsequentThrows.lean)** (Section 3): Shifted geometric distribution on $\{1, 2, \dots\}$ (`shiftedGeometricMeasure`, `shiftedGeometricRealLaw`), maximum of $n$ i.i.d. elimination turns (`maxThrow`), cumulative distribution (`cdf_maxThrow`), probability mass function (`measureReal_maxThrow_eq`, `measureReal_maxThrow_eq_unfactored`), square-integrability (`memLp_maxThrow`), and closed-form alternating binomial formulas for the expected value, second moment, and variance (`expectedValue_maxThrow`, `secondMoment_maxThrow`, `variance_maxThrow`).
- **[`MarkovianApproach.lean`](Papers/arxiv_2512_12262/MarkovianApproach.lean)** (Section 4): Discrete-time Markov kernel on active-dice counts (`diceTransitionKernel`), path law (`diceChainLaw`), exponential tail bound and almost-sure absorption (`measureReal_lt_absorptionTime_le`, `ae_absorptionTime_ne_top`), Markovian moment recurrences (`expectedAbsorptionTime_recurrence`, `secondMomentAbsorptionTime_recurrence`, `varianceAbsorptionTime_recurrence`), and identification with the closed-form expressions (`expectedAbsorptionTime_eq_formula`, `varianceAbsorptionTime_eq_formula`).
- **[`ExpectedValueBounds.lean`](Papers/arxiv_2512_12262/ExpectedValueBounds.lean)** (Appendix C & Section 5.1): Elementary expected value bounds $n \le s \le \mathbb{E}[Y_n^s] \le n s$ (`expectedValue_maxThrow_elementary_bounds`), $O(n)$ and $O(s)$ asymptotic bounds (`expectedValue_maxThrow_isBigO_right`, `expectedValue_maxThrow_isBigO_left`), improved pairwise upper bounds for even and odd $n$ (`expectedValue_maxThrow_le_of_even`, `expectedValue_maxThrow_le_odd_sharp`, `expectedValue_maxThrow_le_of_odd`), and Figure 1 bound comparisons (`even_pair_bound_lt_elementary`, `odd_pair_bound_le_elementary`).
- **[`VarianceBounds.lean`](Papers/arxiv_2512_12262/VarianceBounds.lean)** (Appendix C, Section 5.2 & Section 1): Elementary second-moment and variance bounds $s^2 - s \le \mathrm{Var}(Y_n^s) \le s^2(2n - 1) - n s$ (`variance_maxThrow_elementary_bounds`), $O(s^2)$ face and $O(n)$ dice asymptotics (`variance_maxThrow_isBigO_faces`, `variance_maxThrow_isBigO_dice`), non-negativity of covariance for monotone functions of independent variables (`covariance_nonneg_of_iIndepFun_monotone`), variance subadditivity for maxima (`variance_maxThrow_le_sum`), the linear-in-$n$ variance upper bound $\mathrm{Var}(Y_n^s) \le n s (s - 1)$ (`variance_maxThrow_le_mul`), Figure 2 bound comparisons (`linear_var_bound_le_elementary`), cross-approach moment equivalence (`expectedAbsorptionTime_eq_expectedValue_maxThrow`, `varianceAbsorptionTime_eq_variance_maxThrow`), and the Section 1 summary bounds (`game_expected_turns_bounds`, `game_variance_turns_bounds`).

## 1. Boundary Case $s = n = 1$ in Proposition 3.1 (Equation (3.1))

- **Compiled location**: Section 3.1, Proposition 3.1, Equation (3.1), `onARollAgain-LongVersion.tex` lines 243–249.
- **Note**: Under the standing assumption $s \ge n > 0$, Proposition 3.1 states that for $q = 1 - p = 1 - 1/s$,
  $$\mathbb{P}(Y_n^s = y) = \sum_{k=1}^n \binom{n}{k} (-1)^{k+1} q^{yk} \left(\frac{1}{q^k} - 1\right).$$
  When $s = n = 1$, every hypothesis of Proposition 3.1 holds, yet $p = 1$ and $q = 0$, so $1 / q^k$ divides by zero. In Lean's totalized real division (`x / 0 = 0`), the right-hand side evaluates to $0$ at $y = 1$, whereas a single $1$-faced die is eliminated on turn $1$ with probability $\mathbb{P}(Y_1^1 = 1) = 1$.
- **Counterexample**: `Papers.arxiv_2512_12262.prop_nonRecDistrib_boundary_s_eq_one` in [`SubsequentThrows.lean`](Papers/arxiv_2512_12262/SubsequentThrows.lean) proves the conjunction of $0 < 1 \le 1$, $(1 - 1^{-1})^1 = 0$, $\mathbb{P}(Y_1^1 = 1) = 1$ on the canonical space, and vanishing of the factored sum at $(n, s, y) = (1, 1, 1)$.
- **Formalization**:
  - `Papers.arxiv_2512_12262.measureReal_maxThrow_eq` in [`SubsequentThrows.lean`](Papers/arxiv_2512_12262/SubsequentThrows.lean) proves Equation (3.1) verbatim under the additional hypothesis $1 < s$ (and $1 \le y$).
  - `Papers.arxiv_2512_12262.measureReal_maxThrow_eq_unfactored` in [`SubsequentThrows.lean`](Papers/arxiv_2512_12262/SubsequentThrows.lean) proves the unfactored polynomial formula
    $$\mathbb{P}(Y_n^s = y) = \sum_{k=1}^n \binom{n}{k} (-1)^{k+1} \left(q^{(y-1)k} - q^{yk}\right)$$
    from the preceding line of the proof (line 265), which holds for all $s \ge n > 0$ and $y \ge 1$, including $s = 1$.

## 2. Global vs. Compact-Interval Uniform Convergence in Appendix B, Lemma B.2

- **Compiled location**: Appendix B, Lemma B.2 (`\label{lemma:CH}`, "Cachy-Hadamard"), `onARollAgain-LongVersion.tex` lines 824–830, invoked in the proofs of Theorem B.3 (line 871) and Theorem B.4 (line 918).
- **Note**: Lemma B.2 states that if a real power series $\sum_{n=0}^\infty a_n z^n$ satisfies $\lim_{n \to \infty} \sqrt[n]{|a_n|} = 0$, then the series converges uniformly for all $z \in \mathbb{R}$. Uniform convergence of the partial sums $\sum_{n < N} a_n z^n$ on all of $\mathbb{R}$ holds if and only if $a_n = 0$ for all sufficiently large $n$ (i.e., for polynomials). For any non-polynomial entire series, such as $a_n = 1 / n!$ or the dominating series $a_n = n / (p \cdot n!)$ with $p = 1/s$ used in the proof of Theorem B.3, the tail $\sup_{z \in \mathbb{R}} |a_N z^N|$ is unbounded as $|z| \to \infty$, so uniform convergence on all of $\mathbb{R}$ fails.
- **Counterexamples**:
  - `Papers.arxiv_2512_12262.eventually_eq_zero_of_tendstoUniformly_powerSeries` in [`SeriesAndGeneratingFunctions.lean`](Papers/arxiv_2512_12262/SeriesAndGeneratingFunctions.lean) proves that global uniform convergence on $\mathbb{R}$ forces $a_n = 0$ eventually.
  - `Papers.arxiv_2512_12262.not_tendstoUniformly_inv_factorial` and `Papers.arxiv_2512_12262.not_tendstoUniformly_paperDominatingSeries` prove that $\lim_{n \to \infty} |a_n|^{1/n} = 0$ holds while global uniform convergence on $\mathbb{R}$ fails for $a_n = 1 / n!$ and for $a_n = n / ((1/s) \cdot n!)$ ($0 < s$).
- **Formalization**:
  - `Papers.arxiv_2512_12262.summable_norm_powerSeries_of_root_tendsto_zero` and `Papers.arxiv_2512_12262.tendstoUniformlyOn_powerSeries_Icc_of_root_tendsto_zero` in [`SeriesAndGeneratingFunctions.lean`](Papers/arxiv_2512_12262/SeriesAndGeneratingFunctions.lean) prove pointwise absolute convergence on $\mathbb{R}$ and uniform convergence on every compact interval $[-R, R] \subset \mathbb{R}$ under $\lim_{n \to \infty} |a_n|^{1/n} = 0$.
  - `Papers.arxiv_2512_12262.continuous_tsum_powerSeries_of_root_tendsto_zero` deduces continuity of $z \mapsto \sum_{n=0}^\infty a_n z^n$ on all of $\mathbb{R}$ from compact-interval uniform convergence, which is the exact property needed in the proofs of Theorems B.3 and B.4.

## 3. Typographical Display Exponent in Appendix A, Proof of Lemma A.1

- **Compiled location**: Appendix A, proof of Lemma A.1, `onARollAgain-LongVersion.tex` line 806.
- **Note**: In the intermediate display for $\sum_{i=0}^\infty i^2 x^i$ ($|x| < 1$), the denominator is printed as $(1 - x)^2$ instead of $(1 - x)^3$ (line 802 correctly gives $(1 + x)/(1 - x)^3$ for $\sum_{i=0}^\infty i^2 x^{i-1}$), whereas the stated theorem in Equation (A.1) (line 778) correctly has $(1 - a^b)^3$.
- **Counterexample**: `Papers.arxiv_2512_12262.lemma_series_display_typo_counterexample` in [`SeriesAndGeneratingFunctions.lean`](Papers/arxiv_2512_12262/SeriesAndGeneratingFunctions.lean) proves at $x = 1/2$ that $|1/2| < 1$ and $\sum_{i=0}^\infty i^2 (1/2)^i = 6$, whereas the printed right-hand side $(1/2)(1 + 1/2)/(1 - 1/2)^2$ evaluates to $3 \ne 6$.
- **Formalization**: Both identities are proved with the exact denominator exponent $3$ in `Papers.arxiv_2512_12262.tsum_succ_sq_mul_pow_of_abs_lt_one` and `Papers.arxiv_2512_12262.tsum_succ_sq_mul_rpow_of_abs_rpow_lt_one` in [`SeriesAndGeneratingFunctions.lean`](Papers/arxiv_2512_12262/SeriesAndGeneratingFunctions.lean).
