# Probabilistic Degenerate Poly-Bell Polynomials Associated with Random Variables (`arXiv:2503.06616v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the mathematical statement discrepancies encountered while formalizing `main.tex` (`arXiv:2503.06616v1`), together with compiling Lean 4 counterexamples under the paper's standing assumptions and the amended theorems.

### 1. Theorem 2.1: Domain at `m = 0` and Subscript in the `x = 1` Specialization

- **Source location**: `main.tex`, Theorem 2.1 (lines 235–244), `arXiv:2503.06616v1`.
- **Source statement**: Line 236 states "For $m \in \mathbb{Z}$, we have"
  $$\mathrm{Bel}_{m,\lambda}^{(1,Y)}(x) = \sum_{n=1}^{m} (1)_{n,\lambda} {m \brace n}_{Y,\lambda} x^{n},$$
  and line 242 writes "In particular, letting $x = 1$ gives"
  $$\mathrm{Bel}_{n,\lambda}^{(1,Y)} = \sum_{n=1}^{m} (1)_{n,\lambda} {m \brace n}_{Y,\lambda}.$$
- **Formalization note**: Two typographical discrepancies occur in this statement. First, eq. (17) defines $\mathrm{Bel}_{0,\lambda}^{(k,Y)}(x) = 1$ (line 225) and eq. (18) sums over $m \ge 1$ (line 232), whereas the quantified range $m \in \mathbb{Z}$ includes $m = 0$ (and negative integers), where the left-hand side is $1$ while the right-hand empty sum is $0$. (Elsewhere in Section 2, the authors write $\mathbb{N}$ for the positive integers $\{1, 2, \dots\}$.) Second, on line 242, the left-hand subscript $n$ on $\mathrm{Bel}_{n,\lambda}^{(1,Y)}$ is a misprint for $m$.
- **Lean counterexample**: `Papers.arxiv_2503_06616.counterexample_theorem21_source_zero` in [`MainTheorems.lean`](Papers/arxiv_2503_06616/MainTheorems.lean), instantiated on $Y \sim \mathrm{Bernoulli}(1/2)$ with $\lambda = 2 \neq 0$ (satisfying $\lambda \neq 0$, probability measure, and $0 \in \mathrm{int}(\mathcal{D}_{Y,\mu}) = \mathbb{R}$), shows that $\mathrm{Bel}_{0,2}^{(1,Y)}(1) = 1 \neq 0 = \sum_{n=1}^{0} (1)_{n,2} {0 \brace n}_{Y,2} 1^n$, and at $m = 1, n = 2$ shows that $\mathrm{Bel}_{2,2}^{(1,Y)} = -3/4 \neq 1/2 = \sum_{n=1}^{1} (1)_{n,2} {1 \brace n}_{Y,2}$.
- **Amended formalization**: `Papers.arxiv_2503_06616.probDegPolyBellPoly_one_eq_sum` and `Papers.arxiv_2503_06616.probDegPolyBellNum_one_eq_sum` in [`MainTheorems.lean`](Papers/arxiv_2503_06616/MainTheorems.lean) assume `{m : ℕ} (hm : m ≠ 0)` and state the $x = 1$ specialization with subscript `m`.

### 2. Theorem 2.5: Second Argument of `S_1` on the Right-Hand Side

- **Source location**: `main.tex`, eq. (22) (lines 314–315) and Theorem 2.5 (lines 318–323), `arXiv:2503.06616v1` (compiled as Theorem 2.5 since Remark 2.4 shares the Section 2 `[theorem]` counter; referred to informally as Theorem 2.4 in the Section 1 outline).
- **Source statement**: For $n \in \mathbb{N}$, Theorem 2.5 writes
  $$\sum_{l=1}^{n} S_{1,\lambda}(n, l) \mathrm{Bel}_{l,\lambda}^{(k,Y)}(x) = \sum_{j=1}^{n} \sum_{l=1}^{j} \frac{(1)_{l,\lambda}}{l^{k-1}} {j \brace l}_{Y} S_{1}(n, l) x^{l}.$$
- **Formalization note**: In eq. (22), line 313 contains $\frac{1}{j!}(\log(1 + t))^j$, which expands by eq. (3) as $\sum_{n=j}^{\infty} S_1(n, j) \frac{t^n}{n!}$ with second argument $j$. Lines 314, 315, and 321 inadvertently write $S_1(n, l)$ in place of $S_1(n, j)$.
- **Lean counterexample**: `Papers.arxiv_2503_06616.counterexample_theorem24_source_typo` in [`MainTheorems.lean`](Papers/arxiv_2503_06616/MainTheorems.lean), instantiated on $Y \sim \mathrm{Bernoulli}(1/2)$ with $\lambda = 2 \neq 0$, $k = 1$, $n = 2$, and $x = 1$ (satisfying all standing assumptions), shows that the left-hand side (and the repaired $S_1(2, j)$ right-hand sum) evaluates to $-1/4$, whereas the source right-hand sum with $S_1(2, l)$ evaluates to $-5/4$.
- **Amended formalization**: `Papers.arxiv_2503_06616.sum_carlitzStirlingFirst_mul_probDegPolyBellPoly` in [`MainTheorems.lean`](Papers/arxiv_2503_06616/MainTheorems.lean) replaces $S_1(n, l)$ with $S_1(n, j)$ and holds for all $n \in \mathbb{N}$.

## Source & Attribution

- **Title**: *Probabilistic degenerate poly-Bell polynomials associated with random variables*
- **Author(s)**: Pengxiang Xue, Yuankui Ma, Taekyun Kim, Dae San Kim, Wenpeng Zhang
- **Copyright**: Copyright © 2025 Pengxiang Xue, Yuankui Ma, Taekyun Kim, Dae San Kim, Wenpeng Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.06616 (`arXiv:2503.06616v1`); arXiv math.NT (2025-03-09)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory provides a complete formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Sections 1–3 of `main.tex` (`arXiv:2503.06616v1`), with zero `sorry`s and zero custom axioms. All paper-specific definitions, theorems, and counterexamples live under `namespace Papers.arxiv_2503_06616` and build directly on Mathlib's probability, MGF, analytic power-series, Gamma, Bernoulli, Poisson, and infinite-product-measure (`Measure.infinitePi`) infrastructure together with degenerate Stirling and Bell theory.

Conventions and amended statements:
- **Positive-integer convention for `n ∈ ℕ`**: Throughout Theorems 2.2, 2.3, 2.7, 2.8, and 2.9 (where `main.tex` sets $\mathrm{Bel}_{0, \lambda}^{(k, Y)}(x) = 1$ in eq. (17) and starts generating sums at $n \ge 1$), the index hypothesis `hn : n ≠ 0` is made explicit.
- **Repaired source discrepancies**: Theorems 2.1 and 2.5 contain typographical discrepancies in `arXiv:2503.06616v1` (at $m = 0$ and the $x = 1$ subscript in Theorem 2.1, and $S_1(n, l)$ vs. $S_1(n, j)$ in Theorem 2.5); both the amended theorems and formal Bernoulli($1/2$) counterexamples are provided and detailed in `## Formalization Notes`.
- **Non-vacuity**: `exists_probDegPolyBell_infinitePi_witnesses` explicitly constructs infinite sequences of i.i.d. Bernoulli($1/2$), Gamma($2, 3$), Gamma($1, 1$), and Poisson($1$) random variables on `ℕ → ℝ` via `Measure.infinitePi` and verifies non-zero evaluations.

## Module Structure

| File | Mathematical scope |
|:--- |:--- |
| [`Papers/arxiv_2503_06616.lean`](Papers/arxiv_2503_06616/) | Top-level public umbrella re-exporting all submodules. |
| [`SeriesPreliminaries.lean`](Papers/arxiv_2503_06616/SeriesPreliminaries.lean) | Carlitz degenerate Stirling numbers of the first kind $S_{1, \lambda}(n, k)$, formal and inverse degenerate logarithms $\log_\lambda(1 + X)$, Lah EGF, formal degenerate polyexponential series $\mathrm{Ei}_{k, \lambda}(X)$, degenerate poly-Bell polynomials $\mathrm{Bel}_{n, \lambda}^{(k)}(x)$, and real-analytic convergence of $\mathrm{Ei}_{k, \lambda}(x)$ on $\{|\lambda x| < 1\}$. |
| [`ProbabilisticVariable.lean`](Papers/arxiv_2503_06616/ProbabilisticVariable.lean) | Degenerate exponential expectation $E[e_\lambda^Y(t)]$, formal series $M_Y(X)$ and $E[e_\lambda^Y(X)]$, probabilistic Stirling/Bell/degenerate poly-Bell definitions (`probStirlingSecond`, `probBellPoly`, `probDegStirlingSecond`, `probDegBellPoly`, `probDegPolyBellPoly`, `probDegPolyBellNum`), deterministic $Y = 1$ and $\lambda = 0$ specializations, and local analyticity/Taylor expansions near $t = 0$. |
| [`MainTheorems.lean`](Papers/arxiv_2503_06616/MainTheorems.lean) | Main Section 2 theorems for general random variables with $0 \in \mathrm{int}(\mathcal{D}_{Y, \mu})$: Theorems 2.1–2.3, Remark 2.4 identities, Theorems 2.5–2.6, and counterexamples to the source discrepancies in Theorems 2.1 and 2.5. |
| [`AnalyticIdentities.lean`](Papers/arxiv_2503_06616/AnalyticIdentities.lean) | Classical limits $\lambda \to 0$, real degenerate logarithm $\log_\lambda(u)$ and Taylor/inversion theorems, convergent neighborhood expansions near $t = 0$, `HasLaw` pushforward transfer lemmas, and Gamma MGF/moment/alternating identities from Remark 2.4. |
| [`SpecialDistributions.lean`](Papers/arxiv_2503_06616/SpecialDistributions.lean) | Bernoulli($p$) (Theorem 2.7), triple-sum composition identities (Theorem 2.8), $\Gamma(1, 1)$ Lah–Stirling explicit formulas (Theorem 2.9), Poisson($\alpha$) generating identities and the Section 3 alternating binomial degenerate Bell identity, plus joint `Measure.infinitePi` non-vacuity witnesses. |

## Source-to-Lean Theorem Mapping

| Source item (`main.tex`, `arXiv:2503.06616v1`) | Lean declaration(s) |
|:--- |:--- |
| Section 1, eqs. (1)–(7) (MGF, ${n \brace k}_Y$, $\phi_n^Y(x)$) | `mgfPowerSeries`, `probStirlingSecond`, `probStirlingSecond_eq_sum_indep`, `probBellPoly`, `eventually_hasSum_probStirlingSecond`, `eventually_hasSum_probBellPoly` |
| Section 1, eqs. (8)–(11) ($(x)_{n, \lambda}$, ${n \brace k}_\lambda$, $S_{1, \lambda}(n, k)$, $\log_\lambda$) | `carlitzStirlingFirst`, `descPochhammer_eq_sum_carlitzStirlingFirst`, `paperDegLog`, `subst_degExp_one_sub_one_paperDegLog`, `subst_paperDegLog_degExp_one_sub_one`, `tendsto_degenerateStirlingSecond_zero`, `tendsto_carlitzStirlingFirst_zero`, `paperRealDegLog`, `hasSum_paperRealDegLog`, `degenerateExp_paperRealDegLog`, `paperRealDegLog_degenerateExp` |
| Section 1, eqs. (12)–(16) (${n \brace k}_{Y, \lambda}$, $\phi_{n, \lambda}^Y(x)$, $\mathrm{Ei}_{k, \lambda}$, $\mathrm{Bel}_{n, \lambda}^{(k)}$, $L(n, k)$) | `probDegStirlingSecond`, `probDegBellPoly`, `degPolyExpSeries`, `degPolyExp`, `degPolyExp_one_eq`, `degeneratePolyBellPoly`, `subst_degPolyExpSeries_degExp_sub_one`, `lahPow`, `X_mul_invOneSubPow_pow_eq_factorial_smul_lahPow` |
| Section 2, eq. (17) ($\mathrm{Bel}_{n, \lambda}^{(k, Y)}(x)$, $\mathrm{Bel}_{n, \lambda}^{(k, Y)}$, $Y = 1$) | `probDegPolyBellPoly`, `probDegPolyBellNum`, `probDegPolyBellPoly_const_one`, `eventually_hasSum_probDegPolyBellPoly`, `iteratedDeriv_degPolyExp_degExpMoment_zero` |
| Theorem 2.1 (repaired, $m \ge 1$) & source counterexample | `probDegPolyBellPoly_one_eq_sum`, `probDegPolyBellNum_one_eq_sum`, `counterexample_theorem21_source_zero` |
| Theorem 2.2 ($n \ge 1$) | `probDegPolyBellPoly_eq_sum` |
| Theorem 2.3 ($n \ge 1$, $l \ge n + 1$) | `degExpMomentSeries_pow_indep`, `probDegStirlingSecond_eq_sum_indep`, `probDegPolyBellPoly_eq_sum_indep`, `descPochhammer_mul_sum_choose_degDescFactorial_indep_eq_zero` |
| Remark 2.4, eqs. (20-1)–(20-3) & Gamma identities | `sum_choose_degDescFactorial_indep_eq_zero`, `sum_choose_moment_indep_eq_zero`, `mgf_gammaMeasure`, `mgf_sum_gammaMeasure`, `moment_sum_gammaMeasure`, `hasSum_moment_sum_gammaMeasure`, `sum_choose_rising_factorial_eq_zero`, `sum_choose_rising_factorial_eq_zero_of_gamma` |
| Theorem 2.5 (repaired) & source counterexample | `sum_carlitzStirlingFirst_mul_probDegPolyBellPoly`, `counterexample_theorem24_source_typo` |
| Theorem 2.6 (differential-difference recurrence) | `sum_choose_probDegPolyBellPoly_mul_expect_eq` |
| Theorem 2.7 (Bernoulli($p$), $n \ge 1$) | `degExpMoment_bernoulli`, `degExpMomentSeries_bernoulli`, `probDegStirlingSecond_bernoulli`, `probDegPolyBellPoly_bernoulli_eq_sum`, `probDegPolyBellNum_bernoulli_eq_sum` |
| Theorem 2.8 (triple sums, $n \ge 1$) | `subst_degPolyExpSeries_paperDegLog`, `probDegPolyBellPoly_eq_triple_sum`, `probDegPolyBellPoly_bernoulli_eq_triple_sum` |
| Theorem 2.9 ($\Gamma(1, 1)$, $n \ge 1$, eqs. (31)–(32)) | `integral_Ioi_degenerateExp_mul_exp_neg`, `degExpMoment_gamma_one_one`, `mgfPowerSeries_gamma_one_one`, `inv_factorial_smul_degExpMomentSeries_sub_one_pow_gamma_one_one`, `probDegStirlingSecond_gamma_one_one`, `probDegPolyBellPoly_gamma_one_one_eq_sum`, `probDegPolyBellNum_gamma_one_one_eq_sum` |
| Section 3, eqs. (33)–(36) (Poisson($\alpha$) & concluding identity) | `poisson_pmf_apply`, `poisson_real_pmf_apply`, `degExpMoment_poisson`, `degExpMomentSeries_poisson`, `degExpMomentSeries_pow_poisson`, `expect_degenerateDescFactorial_sum_poisson`, `hasSum_expect_degenerateDescFactorial_sum_poisson`, `sum_choose_degenerateBellPoly_eq_zero`, `sum_choose_degenerateBellPoly_eq_zero_of_poisson` |
| Joint intended-domain non-vacuity witnesses | `exists_probDegPolyBell_infinitePi_witnesses` |
