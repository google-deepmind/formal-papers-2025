# Designing Optimal Dual Frames for $\ell^p$-Average Error Optimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shankhadeep Mondal, Deguang Han, and R. N. Mohapatra, *"Designing optimal dual frames for $\ell^p$-average error optimization"* (`arXiv:2508.07158`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2508_07158`.

## Formalization Notes

The items below record mathematical boundary conditions and statement discrepancies identified in the compiled source manuscript `Arxiv_lp_average.tex` (`arXiv:2508.07158`, version dated 2025-08-10), together with compiling Lean counterexamples and amended statements inside `namespace Papers.arxiv_2508_07158`.

---

### 1. Strict Inequality Endpoints in Proposition 2.4

- **Source location**: `Arxiv_lp_average.tex`, lines 180–189 (`Proposition 2.4`).
- **Note**: The proposition states that for $a > 0$ with $a \neq 1$ and $m \in \mathbb{Q}$, $a^m - 1 > m(a - 1)$ whenever $m \notin (0, 1)$. At the endpoints $m = 0$ and $m = 1$ (both of which satisfy $m \notin (0, 1)$), equality $a^m - 1 = m(a - 1)$ holds instead of strict inequality.
- **Lean counterexample**: `Papers.arxiv_2508_07158.not_rpow_sub_one_gt_mul_at_zero_one` in [`PowerMeanInequalities.lean`](Papers/arxiv_2508_07158/PowerMeanInequalities.lean) (evaluates $a = 2$ at $m = 0$ and $m = 1$).
- **Amended formalization**:
  - Strict inequality for $m \notin [0, 1]$ ($m < 0 \vee 1 < m$): `rpow_sub_one_gt_mul` and `rpow_rat_sub_one_gt_mul`.
  - Non-strict inequality for $m \notin (0, 1)$ ($m \le 0 \vee 1 \le m$): `rpow_sub_one_ge_mul`.

---

### 2. Equality Characterization Endpoints in Theorem 2.7

- **Source location**: `Arxiv_lp_average.tex`, lines 228–238 (`Theorem 2.7`).
- **Note**: The weighted power-mean inequality states that equality holds if and only if $a_1 = a_2 = \dots = a_s$, without excluding the exponents $m = 0$ and $m = 1$. For $m = 0$ or $m = 1$, equality holds identically for arbitrary positive $a_1, \dots, a_s$ and positive weights $q_1, \dots, q_s$.
- **Lean counterexample**: `Papers.arxiv_2508_07158.not_weighted_rpow_mean_eq_iff_at_zero_one` in [`PowerMeanInequalities.lean`](Papers/arxiv_2508_07158/PowerMeanInequalities.lean) (uses $a = (1, 2)$ and $q = (1, 1)$ on `Fin 2` at $m = 0$ and $m = 1$).
- **Amended formalization**: `weighted_rpow_mean_eq_iff` in [`PowerMeanInequalities.lean`](Papers/arxiv_2508_07158/PowerMeanInequalities.lean) proves the equality characterization under $m \neq 0 \wedge m \neq 1$.

---

### 3. Exponent Endpoint $p = 2$ in Lemma 3.3

- **Source location**: `Arxiv_lp_average.tex`, lines 376–410 (`Lemma 3.3`).
- **Note**: The lemma states that if $L > 0$, $L_i \ge L$, $\sum_{i=1}^s \alpha_i = 0$, and $\sum_{i=1}^s (L_i^2 + \alpha_i)^{p/2} \le s L^p$ with $p \ge 2$, then $\alpha_i = 0$ and $L_i = L$ for all $i$. At $p = 2$, the exponent $p/2 = 1$ makes $(L_i^2 + \alpha_i)^{p/2} = L_i^2 + \alpha_i$ linear, so $L_i = L$ with $\sum_{i=1}^s \alpha_i = 0$ satisfies the inequality without forcing $\alpha_i = 0$. (Theorem 3.2 only invokes Lemma 3.3 for $p > 2$, where strict convexity holds.)
- **Lean counterexample**: `Papers.arxiv_2508_07158.not_sum_sq_add_rpow_half_rigidity_at_two` in [`PowerMeanInequalities.lean`](Papers/arxiv_2508_07158/PowerMeanInequalities.lean) ($s = 2$, $p = 2$, $L = 1$, $L_1 = L_2 = 1$, $\alpha = (1/2, -1/2)$).
- **Amended formalization**: `sum_sq_add_rpow_half_eq_left` (proving $L_i = L$ for $p \ge 2$) and `sum_sq_add_rpow_half_rigidity` (proving $\alpha_i = 0$ and $L_i = L$ for $p > 2$) in [`PowerMeanInequalities.lean`](Papers/arxiv_2508_07158/PowerMeanInequalities.lean).

---

### 4. Exponent Range and $m = N$ Uniqueness in Theorem 3.4

- **Source location**: `Arxiv_lp_average.tex`, lines 480–538 (`Theorem 3.4`).
- **Discrepancies**:
  1. The theorem statement assumes $p > 0$, whereas its proof applies convexity of $x \mapsto x^p$ (requiring $p \ge 1$, and $p > 1$ for strict convexity) and $x \mapsto x^{p/2}$ (requiring $p \ge 2$). For $0 < p < 1$, both the stated formula for $\mathrm{AE}_{\mathfrak{F}}^{(m),p}(F)$ and the optimality of the canonical dual fail.
  2. When $m = N$ (all $N$ coefficients erased) and $N > n$, every dual frame $G$ satisfies $T_G^* I_N T_F = I_{\mathcal{H}_n}$ and attains the identical error $\mathrm{AE}_{\mathfrak{F}}^{(N),p}(F, G) = \sqrt{n}$, so the canonical dual is not the unique global minimizer among all dual frames at $m = N$ (though it remains unique under the inductive optimal-dual hierarchy $\zeta_{\mathfrak{F}}^{(m),p}(F) \subseteq \zeta_{\mathfrak{F}}^{(m-1),p}(F)$ for $p > 1$).
- **Lean counterexamples**:
  - `Papers.arxiv_2508_07158.not_avgFrobeniusError_canonicalDual_le_at_half` in [`FrobeniusOptimality.lean`](Papers/arxiv_2508_07158/FrobeniusOptimality.lean): for the $3$-element Mercedes–Benz equiangular tight frame in $\mathbb{R}^2$ at $m = 1$ and $p = 1/2$, a non-canonical dual frame achieves $\mathrm{AE}_{\mathfrak{F}}^{(1), 1/2}(F, G) = \frac{8}{9\sqrt{3}} < \frac{2}{3} = \mathrm{AE}_{\mathfrak{F}}^{(1), 1/2}(F, S_F^{-1}F)$.
  - `Papers.arxiv_2508_07158.avgFrobeniusError_card_eq_sqrt_finrank` in [`FrobeniusOptimality.lean`](Papers/arxiv_2508_07158/FrobeniusOptimality.lean): proves $\mathrm{AE}_{\mathfrak{F}}^{(N), p}(F, G) = \sqrt{\dim E}$ for every dual frame $G$ of $F$.
- **Amended formalization**:
  - Inductive hierarchy ($p > 1$, $1 \le m \le N$): `equiangular_tight_canonicalDual_unique_inductiveFrobOptimalDuals` in [`FrobeniusOptimality.lean`](Papers/arxiv_2508_07158/FrobeniusOptimality.lean).
  - Global optimality over all dual frames ($p \ge 2$, $1 \le m \le N$, with uniqueness for $1 \le m < N$): `equiangular_tight_canonicalDual_le_avgFrobeniusError` and `equiangular_tight_canonicalDual_unique_global_of_lt_card` in [`FrobeniusOptimality.lean`](Papers/arxiv_2508_07158/FrobeniusOptimality.lean).

---

### 5. Sign Condition in Lemma 5.4 and Proof Typo in Theorem 5.5

- **Source location**: `Arxiv_lp_average.tex`, lines 746–757 (`Lemma 5.4`) and line 778 (proof of `Theorem 5.5`).
- **Discrepancies**:
  1. Lemma 5.4 states that if $\{a_i\}_{i=1}^s \subset \mathbb{R}$ satisfies $\sum_{i=1}^s a_i = 0$ and $|c + a_i| = |c + a_j|$ for some $c > 0$, then $a_i = 0$ for all $i$. When $s \ge 3$, sign flips allow $|c + a_i|$ to be constant without $a_i = 0$: for $s = 3$ and $c = 1$, taking $a = (2, 2, -4)$ gives $\sum_{i=1}^3 a_i = 0$ and $|1 + a_i| = 3$ for every $i$. In the intended application (Theorem 5.5), $|c + a_i| \le c$ and $\sum_{i=1}^s (c + a_i) = s c$, which forces $c + a_i \ge 0$ and eliminates sign flips.
  2. In the sketch of the proof of Theorem 5.5 (line 778), the diagonal inner product $\langle f_i, S_F^{-1} f_i \rangle = \|S_F^{-1/2} f_i\|^2 = L^2$ for $i \in I_1$ is written as $L$ inside $|L + \langle f_i, u_i \rangle|^p \le L^p$; the theorem statement itself holds verbatim with $L^2$ in place of $L$.
- **Lean counterexample**: `Papers.arxiv_2508_07158.not_abs_add_const_eq_imp_zero` in [`PowerMeanInequalities.lean`](Papers/arxiv_2508_07158/PowerMeanInequalities.lean) ($s = 3$, $c = 1$, $a = (2, 2, -4)$).
- **Amended formalization**: `abs_add_const_eq_imp_zero_of_nonneg` and `abs_add_const_eq_imp_zero_of_le` in [`PowerMeanInequalities.lean`](Papers/arxiv_2508_07158/PowerMeanInequalities.lean), applied in `canonicalDual_unique_specOptimalDuals_one_of_disjoint_span` in [`SpectralRadiusOptimality.lean`](Papers/arxiv_2508_07158/SpectralRadiusOptimality.lean).

---

### 6. Dual Frame Parameterization in Example 5.9

- **Source location**: `Arxiv_lp_average.tex`, lines 842–874 (`Example 5.9`).
- **Note**: For the frame $F = \{(1, 0)^T, (0, 1)^T, (1, 1)^T\}$ in $\mathbb{C}^2$, the manuscript writes a one-parameter family
  $$G_\alpha = \left\{ \begin{bmatrix} 2/3 \\ -1/3 + \alpha \end{bmatrix}, \begin{bmatrix} -1/3 + \alpha \\ 2/3 \end{bmatrix}, \begin{bmatrix} 1/3 - \alpha \\ 1/3 - \alpha \end{bmatrix} \right\}, \quad \alpha \in \mathbb{C},$$
  and reports $\mathrm{AE}_{\mathfrak{F}}^{(1), 2}(F, G_{0.05}) \approx 0.435$. However, $\sum_{i=1}^3 \langle f, f_i \rangle g_i = (1 - \alpha) f$, so $G_\alpha$ is a dual frame of $F$ only when $\alpha = 0$ (which also explains why $0.435 < 2/3$ violates the lower bound $\mathrm{AE}_{\mathfrak{F}}^{(1), p}(F, G) \ge n/N = 2/3$ of `\eqref{eqn4.6}`). Because $f_1 + f_2 - f_3 = 0$, the dual frames of $F$ form the two-parameter family
  $$G_{\alpha, \beta} = \left\{ \begin{bmatrix} 2/3 + \alpha \\ -1/3 + \beta \end{bmatrix}, \begin{bmatrix} -1/3 + \alpha \\ 2/3 + \beta \end{bmatrix}, \begin{bmatrix} 1/3 - \alpha \\ 1/3 - \beta \end{bmatrix} \right\}, \quad \alpha, \beta \in \mathbb{C}.$$
  For this true dual family, $\mathrm{AE}_{\mathfrak{F}}^{(1), 2}(F, G_{\alpha, \beta})$ attains its global minimum $\frac{1}{\sqrt{2}} \approx 0.7071 < \sqrt{\frac{14}{27}} \approx 0.7201$ uniquely at $\alpha = \beta = \frac{1}{12}$, confirming the example's conclusion that $S_F^{-1} F \notin \zeta_{\mathfrak{F}}^{(1), 2}(F)$.
- **Lean counterexample**: `Papers.arxiv_2508_07158.not_isDualFrame_paperExampleCandidate_of_ne_zero` in [`SpectralRadiusOptimality.lean`](Papers/arxiv_2508_07158/SpectralRadiusOptimality.lean) (proves $\neg\,\mathrm{IsDualFrame}\ \mathbb{C}\ F\ (G_\alpha)$ for every $\alpha \neq 0$).
- **Amended formalization**: `exampleDualFamily`, `isDualFrame_exampleFrameFinTwo_iff`, `avgFrobeniusError_exampleDualFamily_optimal` (establishing $\mathrm{AE}_{\mathfrak{F}}^{(1), 2}(F, G_{1/12, 1/12}) = 1 / \sqrt{2}$), `le_avgFrobeniusError_exampleFrameFinTwo`, and `canonicalDual_exampleFrameFinTwo_not_mem_frobOptimalDualsOne` in [`SpectralRadiusOptimality.lean`](Papers/arxiv_2508_07158/SpectralRadiusOptimality.lean).

## Source & Attribution

- **Title**: *Designing optimal dual frames for $\ell^p-$average error optimization*
- **Author(s)**: Shankhadeep Mondal, Deguang Han, R. N. Mohapatra
- **Copyright**: Copyright © 2025 Shankhadeep Mondal, Deguang Han, R. N. Mohapatra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.07158 (`arXiv:2508.07158v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, inequalities, propositions, theorems, corollaries, and examples from the compiled manuscript `Arxiv_lp_average.tex` (`arXiv:2508.07158`), stated over a general scalar field `𝕜` (`[RCLike 𝕜]`, specializing to both `ℝ` and `ℂ`) and finite-dimensional inner product space `E` (`[InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]`):

- **Section 2 (Preliminaries on Erasure)**: Dual frames, perturbation parameterization $G = S_F^{-1} F + U$, the trace identity $\sum_i \langle g_i, f_i \rangle = \dim E$, canonical dual $\ell^2$-minimality (Proposition 2.5), $1$-uniform and $2$-uniform duals (Definitions 2.1 and 2.3, Remark 2.2, Proposition 2.6), erasure error operators $E_{\Lambda, F, G} = T_G^* D_\Lambda T_F$, and scalar/weighted power-mean inequalities (Proposition 2.4 and Theorem 2.7).
- **Section 3 (Frobenius Norm Error)**: Single-erasure closed form (`\eqref{eqn2point5}`), the universal lower bound $\mathrm{AE}_{\mathfrak{F}}^{(1),p}(F, G) \ge n / N$ (`\eqref{eqn4.6}`), unique optimality of the canonical dual for uniform normalized tight frames (Proposition 3.1), the disjoint-span sufficient condition (Theorem 3.2 and Lemma 3.3), the multi-erasure Frobenius norm formula (`\eqref{eqn4point8}`), the exact $m$-erasure value and uniqueness for equiangular tight frames (Theorem 3.4), and $1$-uniformity of $1$-erasure optimal duals (Corollary 3.5).
- **Section 4 (Numerical Radius Error)**: Single-erasure closed form (`\eqref{eqn5point14}`) via the rank-one numerical radius formula, unique optimality of the canonical dual for uniform Parseval frames (Proposition 4.1 and Remark 4.2), and comparison between numerical-radius and Frobenius optimality for tight frames (Proposition 4.3).
- **Section 5 (Spectral Radius Error & Cross-Measure Comparisons)**: Single-erasure closed form (`\eqref{equation2}`), characterization of spectrally optimal duals for $1$-uniform frames (Proposition 5.1, Corollary 5.2, Remark 5.3), the disjoint-span sufficient condition (Theorem 5.5 and Lemma 5.4), implications from spectral optimality to numerical-radius and Frobenius optimality for tight frames (Proposition 5.6 and Corollary 5.7), simultaneous optimality across all three measures for uniform Parseval frames (Proposition 5.8), and the non-tight $3$-element frame in $\mathbb{C}^2$ (Example 5.9).

Boundary and exponent refinements identified during formalization are documented in `## Formalization Notes`, together with compiling Lean counterexamples and amended theorem statements.

## Module Structure

| Module | Source Coverage | Key Lean Declarations (`Papers.arxiv_2508_07158`) |
|:--- |:--- |:--- |
| [`PowerMeanInequalities.lean`](Papers/arxiv_2508_07158/PowerMeanInequalities.lean) | Sec. 2 & auxiliary lemmas (Prop. 2.4, Thm. 2.7, Lem. 3.3, Lem. 5.4) | `rpow_sub_one_gt_mul`, `rpow_sub_one_lt_mul`, `weighted_rpow_mean_ge`, `weighted_rpow_mean_le`, `weighted_rpow_mean_eq_iff`, `rpow_mean_ge`, `rpow_mean_eq_iff`, `sum_sq_add_rpow_half_rigidity`, `abs_add_const_eq_imp_zero_of_nonneg` |
| [`DualFramesAndError.lean`](Papers/arxiv_2508_07158/DualFramesAndError.lean) | Sec. 2 (Defs. 2.1, 2.3; Rem. 2.2; Props. 2.5, 2.6; error operators) | `IsDualFrame`, `isDualFrame_iff_exists_perturbation`, `IsDualFrame.sum_inner_eq_finrank`, `sum_norm_sq_eq_canonicalDual_add`, `IsOneUniformDual`, `IsTwoUniformDual`, `IsOneUniformDual.inner_eq_finrank_div_card`, `IsOneUniformDual.finrank_sub_sq_div_card_le_sum_offDiag`, `erasureErrorOp` |
| [`FrobeniusOptimality.lean`](Papers/arxiv_2508_07158/FrobeniusOptimality.lean) | Sec. 3 (Eqs. `(2.5)`, `(3.6)`, `(3.8)`; Prop. 3.1; Thms. 3.2, 3.4; Cor. 3.5) | `hilbertSchmidtNorm`, `avgFrobeniusError`, `avgFrobeniusError_one_eq`, `finrank_div_card_le_avgFrobeniusError_one`, `isEqualNormParseval_canonicalDual_unique_frobOptimalDualsOne`, `canonicalDual_unique_frobOptimalDualsOne_of_disjoint_span`, `avgFrobeniusError_canonicalDual_of_equiangular_tight`, `equiangular_tight_canonicalDual_unique_inductiveFrobOptimalDuals`, `frobOptimalDualsOne_subset_isOneUniformDual` |
| [`NumericalRadiusOptimality.lean`](Papers/arxiv_2508_07158/NumericalRadiusOptimality.lean) | Sec. 4 (Eq. `(4.14)`; Props. 4.1, 4.3; Rem. 4.2) | `avgNumericalRadiusError`, `numericalRadius_erasureErrorOp_singleton`, `avgNumericalRadiusError_one_eq`, `finrank_div_card_le_avgNumericalRadiusError_one`, `isEqualNormParseval_optAvgNumericalRadiusErrorOne`, `isEqualNormParseval_unique_numOptimalDualsOne`, `IsTight.frobOptimalOne_of_canonicalDual_mem_numOptimalDualsOne` |
| [`SpectralRadiusOptimality.lean`](Papers/arxiv_2508_07158/SpectralRadiusOptimality.lean) | Sec. 5 (Eq. `(5.2)`; Props. 5.1, 5.6, 5.8; Cors. 5.2, 5.7; Rem. 5.3; Thm. 5.5; Ex. 5.9) | `toReal_spectralRadius_rankOne`, `avgSpectralRadiusError`, `specOptimalDuals_one_iff_isOneUniformDual`, `isTight_isEqualNorm_canonicalDual_mem_specOptimalDuals`, `canonicalDual_unique_specOptimalDuals_one_of_disjoint_span`, `IsTight.canonicalDual_mem_numOptimalDualsOne_of_mem_specOptimalDuals`, `isEqualNormParseval_canonicalDual_mem_all_optimal`, `exampleFrameFinTwo`, `isDualFrame_exampleFrameFinTwo_iff` |
| [`../arxiv-2508.07158.lean`](Papers/arxiv_2508_07158/) | Top-level entry point | Re-exports all modules above |
