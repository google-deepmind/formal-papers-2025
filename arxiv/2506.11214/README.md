# Normalized Stochastic First-Order Methods with Momentum under Heavy-Tailed Noise

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *Complexity of normalized stochastic first-order methods with momentum under heavy-tailed noise* by Chuan He, Zhaosong Lu, Defeng Sun, and Zhanwang Deng (`arXiv:2506.11214v2`, compiled source `main.tex`).

## Source & Attribution

- **Title**: *Complexity of normalized stochastic first-order methods with momentum under heavy-tailed noise*
- **Author(s)**: Chuan He, Zhaosong Lu, Defeng Sun, Zhanwang Deng
- **Copyright**: Copyright © 2026 Chuan He, Zhaosong Lu, Defeng Sun, Zhanwang Deng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.11214 (`arXiv:2506.11214v2`); DOI: https://doi.org/10.1287/moor.2025.1081; Mathematics of Operations Research
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formal theorems and supporting libraries in this formalization are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axiomatized external theorems:

- **Algorithms, Assumptions & Remarks (Sections 2–3)**: Formalizes higher-order Riesz directional gradients, Taylor residuals $\mathcal{R}_p$, Lyapunov potentials $\mathcal{P}_k$, Assumption 1 (`BasicAssumption`), Assumption 2 (`HighOrderSmoothAssumption`), Assumption 3 (`WeaklyAverageSmoothAssumption`), Remarks 1, 2(ii), 3(i), and 4(i)–(ii) (quadratic smoothness descent, exponent monotonicity from bounded variance $\alpha = 2$, Polyak unknown-$\alpha$ schedule coincidence at $\alpha = 2$ and schedule-comparison refutation/repair for $\alpha \in (1, 2)$, Vandermonde linear system equivalence, reduction of Assumption 3 at $\alpha = 2$ to mean-squared smoothness, sufficiency of uniform almost-sure Lipschitz continuity, and exponent unification at $\min\{\alpha_1, \alpha_2\}$), and Algorithms 1–3 (`polyakIter`/`polyakDir`, `multiExtrapIter`/`multiExtrapPoint`/`multiExtrapDir`, `recursiveIter`/`recursiveDir`) on canonical `EuclideanSpace ℝ (Fin n)` and `ProbabilityTheory.IsIIDSample` spaces.
- **Complexity Theorems & Technical Lemmas (Sections 3 & 5)**: Formalizes Lemmas 1–18 (together with the Weierstrass product inequalities in `ExtrapolationWeights` and Rodomanov–Nesterov Theorem 6.3 in `PaperLib.Optimization.FirstOrder.PowerNormHolder`) and all six main oracle-complexity results: Theorems 1–2 (Polyak momentum, known/unknown $\alpha$), Theorems 3–4 (multi-extrapolated momentum, known/unknown $\alpha$), and Theorems 5–6 (recursive momentum, known/unknown $\alpha$).
- **Theorem 4 Base-Clamping Note**: As documented in [Formalization Notes](#formalization-notes), the first horizon term in Theorem 4 (Section 3.2) raises a negative logarithm to a fractional power `(3p + 1) / p` when `4(3p + 1) M̃_{p,α} / (p ε) < 1`. `multiExtrap_unknown_complexity` repairs this via nonnegative base clamping `max (...) 0`, `multiExtrap_unknown_complexity_of_one_le_ratio` preserves the exact unclamped formula under `1 ≤ 4(3p + 1) M̃_{p,α} / (p ε)`, and `exists_smooth_heavyTailed_neg_unknownMemBase` constructs a concrete smooth infinite-variance instance witnessing the negative base.
- **Section 4 Examples & Empirical Scope**: Formalizes the heavy-tailed probability measure `p(t) = 3 / (4 (1 + |t|)^{5/2})`, moment convergence for `α ∈ (1, 3/2)` and divergence for `α ≥ 3/2`, additive and multiplicative infinite-variance stochastic gradient oracles, strictness counterexamples separating `WeaklyAverageSmoothAssumption` from mean-squared smoothness and almost-sure Lipschitz continuity, and end-to-end joint instantiations of Theorems 1–6 on `ℝ²` (`Fin K × (ℕ → ℝ)`). Empirical runtime plots and UCI/Flickr/MSCOCO/CC3M dataset experiments in Section 4 (Figures 1–9) are outside the scope of mathematical theorem proving.

## Module Structure

| Module | Contents | Source correspondence |
| :--- | :--- | :--- |
| [`PaperLib.Optimization.FirstOrder.PowerNormHolder`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/FirstOrder/PowerNormHolder.lean) | Global Fréchet differentiability and sharp $(\alpha - 1)$-Hölder gradient continuity of `‖x‖^α` (Rodomanov–Nesterov 2020, Theorem 6.3) with optimality witnesses | Reusable prerequisite cited in Section 5 |
| [`Papers.arxiv_2506_11214.Defs`](Papers/arxiv_2506_11214/Defs.lean) | Riesz higher derivatives, Taylor residual, Lyapunov potential, Assumptions 1–3, `IsUniformOutputIndex`, Algorithms 1–3, schedules, constants | Sections 2, 3.1–3.3, 5 |
| [`Papers.arxiv_2506_11214.AnalyticTools`](Papers/arxiv_2506_11214/AnalyticTools.lean) | Symmetric multilinear norm, convex series-integral bounds, rate inversion, normalized descent, Taylor gradient residual bound | Section 2 & Lemmas 2–5 |
| [`Papers.arxiv_2506_11214.ExtrapolationWeights`](Papers/arxiv_2506_11214/ExtrapolationWeights.lean) | Weierstrass product inequalities, punctured Euler sine product, Vandermonde matrix system, Lagrange extrapolation weight bounds | Remark 3(i) & Lemmas 8–9 |
| [`Papers.arxiv_2506_11214.MomentTools`](Papers/arxiv_2506_11214/MomentTools.lean) | Fractional power-norm expansions, filtration disintegration, deterministic ball bounds, measurability, integrability | Lemma 1 & Sections 5.1–5.3 |
| [`Papers.arxiv_2506_11214.PolyakMomentum`](Papers/arxiv_2506_11214/PolyakMomentum.lean) | Remark 2(ii) schedule comparison, variance reduction, potential descent, known-`α` and unknown-`α` stationarity and complexity bounds for Algorithm 1 | Remark 2(ii), Lemmas 6–7 & Theorems 1–2 |
| [`Papers.arxiv_2506_11214.MultiExtrapolatedMomentum`](Papers/arxiv_2506_11214/MultiExtrapolatedMomentum.lean) | Higher-order Taylor extrapolation identity, variance reduction, potential descent, schedule verification, and complexity bounds for Algorithm 2 | Lemmas 10–14 & Theorems 3–4 |
| [`Papers.arxiv_2506_11214.RecursiveMomentum`](Papers/arxiv_2506_11214/RecursiveMomentum.lean) | Remark 4 characterizations, variance reduction, potential descent, weight step bounds, and complexity bounds for Algorithm 3 | Remark 4 & Lemmas 15–18, Theorems 5–6 |
| [`Papers.arxiv_2506_11214.HeavyTailedExamples`](Papers/arxiv_2506_11214/HeavyTailedExamples.lean) | Remark 1 exponent monotonicity, Section 4.1 heavy-tailed measure and oracles, strictness witnesses, Theorem 4 negative-base example, joint non-vacuity of Theorems 1–6 | Remarks 1 & 4(i), Section 4.1, Theorems 1–6 |

## Formalization Notes

Read against `main.tex` (`arXiv:2506.11214v2`, *Complexity of normalized stochastic first-order methods with momentum under heavy-tailed noise*, Mathematics of Operations Research, DOI `10.1287/moor.2025.1081`). Note that in the `v2` revision, Theorem 1 (Section 3.1, Eq. (9), `main.tex` line 284) simplifies $\sigma^\alpha + \dots + 2\sigma^\alpha$ to $3\sigma^\alpha$ (matched directly in `M1Alpha`), while Theorem 4 (Section 3.2) preserves the formula below.

### 1. Theorem 4 (Section 3.2, `main.tex` lines 396–417 & 1415–1418): Negative Logarithm Base Under Fractional Power

- **Location**: Section 3.2, Theorem 4 (lines 396–417; horizon display lines 413–414) and its proof in Section 5.2 (lines 1387–1421; Lemma 3 application at lines 1415–1418).
- **Source statement**: For every $\epsilon \in (0, 1)$, Theorem 4 asserts $\mathbb{E}[\|\nabla f(x^{\iota_K})\|] \le \epsilon$ whenever
  \[
    K \ge \max\Bigg\{
      \Big(\frac{4(3p + 1)\widetilde{M}_{p,\alpha}}{p\epsilon}\ln\Big(\frac{4(3p + 1)\widetilde{M}_{p,\alpha}}{p\epsilon}\Big)\Big)^{(3p+1)/p},\;
      \Big(\frac{2(3p\alpha + \alpha)\widehat{M}_{p,\alpha}}{p(\alpha - 1)\epsilon}\ln\Big(\frac{2(3p\alpha + \alpha)\widehat{M}_{p,\alpha}}{p(\alpha - 1)\epsilon}\Big)\Big)^{(3p\alpha + \alpha)/(2p(\alpha - 1))},\;
      5
    \Bigg\},
  \]
  where
  \[
    \widetilde{M}_{p,\alpha} := 4\Big(f(x^0) - f_{\mathrm{low}} + 4^{1/3}\sigma^\alpha + \frac{L_1}{2} + \frac{306 p^{2p\alpha} L_p^\alpha}{(p!)^\alpha}\Big).
  \]
- **Discrepancy**: Unlike Theorems 1, 3, and 5 (where the constants $M_{1,\alpha}$, $M_{p,\alpha}$, and $M_\alpha$ satisfy $M > 2$, ensuring the corresponding logarithm ratios exceed $1$), and unlike the $\widetilde{M}_{1,\alpha}$ and $\widetilde{M}_\alpha$ terms of Theorems 2 and 6 (which use integer exponents $4$ and $3$), $\widetilde{M}_{p,\alpha}$ can be arbitrarily small when $f(x^0) - f_{\mathrm{low}}$, $L_1$, $L_p$, and $\sigma$ are all small. Writing
  \[
    R := \frac{4(3p + 1)\widetilde{M}_{p,\alpha}}{p\epsilon},
  \]
  whenever $0 < R < 1$ we have $\ln R < 0$ and hence $R \ln R < 0$. Raising this strictly negative base to the non-integer rational exponent $(3p + 1) / p$ ($\gcd(3p + 1, p) = 1$ for all integers $p \ge 2$) is ill-defined over $(0, \infty)$ (and in the proof at lines 1415–1418, applying Lemma 3 (Section 5) requires $u = R^{-1} < e^{-1}$, i.e., $R > e$, which fails for $R \le e$).
- **Compiling witness**: [`Papers.arxiv_2506_11214.exists_smooth_heavyTailed_neg_unknownMemBase`](Papers/arxiv_2506_11214/HeavyTailedExamples.lean) constructs an explicit problem on $\mathbb{R}^1$ ($f(x) = c\cos(x_0)$ with $c = 1/2000000$, multiplicative heavy-tailed oracle `multHeavyTailedOracle`, probability measure `heavyTailedMeasure`, $p = 2$, $\alpha = 5/4$, $x^0 = 0$, and $\epsilon = 1/2 \in (0, 1)$) satisfying `BasicAssumption`, `HighOrderSmoothAssumption`, `WeaklyAverageSmoothAssumption`, $\nabla f \ne 0$, and infinite variance at $x^0 = 0$, for which $R \ln R < 0$.
- **Sharp repair in the formalization**:
  - [`Papers.arxiv_2506_11214.multiExtrap_unknown_complexity`](Papers/arxiv_2506_11214/MultiExtrapolatedMomentum.lean) replaces the base $R \ln R$ with $\max(R \ln R, 0)$, which equals $R \ln R$ whenever $R \ge 1$ and makes the horizon condition well-defined and valid for every $\epsilon \in (0, 1)$ and every $\widetilde{M}_{p,\alpha} > 0$ (using `rpow_neg_mul_log_le_of_one_le`, since when $R \le e$ the decay bound $\widetilde{M}_{p,\alpha} (\ln K) K^{-p/(3p+1)} \le \epsilon / 2$ already holds unconditionally for all $K \ge 1$).
  - [`Papers.arxiv_2506_11214.multiExtrap_unknown_complexity_of_one_le_ratio`](Papers/arxiv_2506_11214/MultiExtrapolatedMomentum.lean) retains the exact unclamped formula under the additional small-$\epsilon$ regime condition $1 \le R$ (jointly instantiated across all $p \ge 2$ and $\epsilon \in (0, 1)$ in `exists_heavyTailed_multiExtrap_stationary_point`).

### 2. Remark 2(ii) (`main.tex` line 320): Schedule Decay Comparison Direction

- **Location**: Section 3.1, Remark 2(ii) (`main.tex`, line 320, `arXiv:2506.11214v2`).
- **Source statement**: Remark 2(ii) notes that for unknown $\alpha \in (1, 2)$, the Algorithm 1 schedules $\eta_k = (k + 1)^{-3/4}$ (`pmUnknownEta`) and $\theta_k = (k + 1)^{-1/2}$ (`pmUnknownTheta`) coincide with the known-$\alpha$ schedules at $\alpha = 2$, and adds: *"In particular, they decay faster than the step-size and momentum sequences designed for the known-$\alpha$ setting (see Theorem~1)."*
- **Discrepancy**: While the $\alpha = 2$ coincidence holds (`pmKnownEta_two_eq_pmUnknownEta`, `pmKnownTheta_two_eq_pmUnknownTheta`), the decay comparison is reversed for every $\alpha \in (1, 2)$ and $k \ge 1$. Since $(2\alpha - 1)/(3\alpha - 2) - 3/4 = (2 - \alpha)/(4(3\alpha - 2)) > 0$ and $\alpha/(3\alpha - 2) - 1/2 = (2 - \alpha)/(2(3\alpha - 2)) > 0$, the known-$\alpha$ schedules of Theorem 1 decay strictly faster (are strictly smaller for $k \ge 1$, and equal $1$ at $k = 0$) than the unknown-$\alpha$ schedules of Theorem 2 (for instance, at $\alpha = 3/2$ and $k = 1$, $2^{-4/5} < 2^{-3/4}$ and $2^{-3/5} < 2^{-1/2}$).
- **Formalization**:
  - [`Papers.arxiv_2506_11214.pmKnownEta_two_eq_pmUnknownEta`](Papers/arxiv_2506_11214/PolyakMomentum.lean) and [`Papers.arxiv_2506_11214.pmKnownTheta_two_eq_pmUnknownTheta`](Papers/arxiv_2506_11214/PolyakMomentum.lean) formalize the $\alpha = 2$ coincidence.
  - [`Papers.arxiv_2506_11214.not_pmUnknownEta_le_pmKnownEta`](Papers/arxiv_2506_11214/PolyakMomentum.lean) and [`Papers.arxiv_2506_11214.not_pmUnknownTheta_le_pmKnownTheta`](Papers/arxiv_2506_11214/PolyakMomentum.lean) refute the reversed inequalities for all $\alpha \in (1, 2)$ and $k \ge 1$ under standard Lean axioms.
  - [`Papers.arxiv_2506_11214.pmKnownEta_le_pmUnknownEta`](Papers/arxiv_2506_11214/PolyakMomentum.lean), [`Papers.arxiv_2506_11214.pmKnownEta_lt_pmUnknownEta`](Papers/arxiv_2506_11214/PolyakMomentum.lean), [`Papers.arxiv_2506_11214.pmKnownTheta_le_pmUnknownTheta`](Papers/arxiv_2506_11214/PolyakMomentum.lean), and [`Papers.arxiv_2506_11214.pmKnownTheta_lt_pmUnknownTheta`](Papers/arxiv_2506_11214/PolyakMomentum.lean) establish the sharp corrected comparisons.
