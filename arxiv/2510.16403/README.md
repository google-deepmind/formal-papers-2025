# Optimal Error Bounds for Generalized Two-Step Iterative Processes in Banach Spaces (`arXiv:2510.16403v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Applications of optimal error bounds for some generalized two-step iterative processes in Banach spaces*
- **Author(s)**: Tan-Phuc Nguyen, Thai-Hung Nguyen, Tien-Khai Nguyen, Cong-Duy-Nguyen Nguyen, Trung-Hieu Huynh
- **Copyright**: Copyright © 2025 Tan-Phuc Nguyen, Thai-Hung Nguyen, Tien-Khai Nguyen, Cong-Duy-Nguyen Nguyen, Trung-Hieu Huynh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.16403 (`arXiv:2510.16403v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of `arXiv:2510.16403v1` (`OEB-2024-final.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization covers:
1. $(\kappa, \alpha)$-nonexpansive and $(\kappa, \alpha)$-contraction mappings on subsets $\Omega$ of real normed spaces, abstract iterative processes, lower/upper and optimal error bounds, the four two-step iterative schemes `(I)`, `(IM)`, `(IG)`, and `(G)`, convergence-rate comparison ratios, and elementary logarithmic, series-equivalence, and infinite-product lemmas (Section 2, start of Section 3, and Section 4 setup).
2. Explicit optimal upper and lower error bounds $\mathcal{U}_n^{IG}, \mathcal{L}_n^{IG}$ in arbitrary nontrivial real normed spaces, series-divergence criteria for their vanishing, counterexamples to unguarded equivalence and lower-bound formulas, and strong convergence of `(IG)` to a common fixed point (Section 3.1; see `## Formalization Notes` below).
3. Explicit optimal upper and lower error bounds $\mathcal{U}_n^G, \mathcal{L}_n^G$ in arbitrary nontrivial real normed spaces, series-divergence criteria for their vanishing, counterexamples to unguarded equivalence, boundary-equality, and lower-bound convergence claims, and repaired strong convergence theorems for `(G)` (Section 3.2; see `## Formalization Notes` below).
4. Convergence-rate comparison theorems proving strong convergence and faster convergence of `(IG)` over `(I)` and `(IM)`, and faster convergence of `(G)` over `(I)`, `(IM)`, and `(IG)` under explicit step-size and divergence conditions (Section 4).
5. Unconditional non-degenerate joint-hypothesis non-vacuity witnesses for all headline theorems in Sections 3 and 4 (`Witnesses.lean`).

## Module Map

| Source section (`OEB-2024-final.tex`) | Lean module | Main declarations |
| :--- | :--- | :--- |
| Section 2 (lines 93–146), bound definitions (lines 179–555), and Section 4 ratio / Definition 4.1 (lines 426–439) | `Papers/arxiv_2510_16403/Defs.lean` | `IsKappaAlphaNonexpansiveOn`, `IsKappaAlphaContractionOn`, `IsAlphaNonexpansiveOn`, `IsAlphaContractionOn`, `abstractIterSeq`, `IsLowerErrorBound`, `IsOptimalLowerErrorBound`, `IsUpperErrorBound`, `IsOptimalUpperErrorBound`, `ishikawaIterI`, `ishikawaIterIM`, `ishikawaIterIG`, `generalizedIterG`, `upperBoundIG`, `lowerBoundIG`, `upperBoundG`, `lowerBoundG`, `lowerBoundI`, `lowerBoundIM`, `convRateRatio`, `ConvergesFasterThan` |
| Section 3 lemmas (Lemma 3.1, Lemma 3.2, lines 151–166), Section 4 log inequality (line 503), invariance & scaling witnesses | `Papers/arxiv_2510_16403/AnalysisLemmas.lean` | `ishikawaIterI_mem`, `ishikawaIterIM_mem`, `ishikawaIterIG_mem`, `generalizedIterG_mem`, `convRateRatio_succ_le_div`, `div_add_one_le_log_one_add`, `log_one_add_le`, `log_sub_log_le_div`, `summable_div_one_sub_mul_iff`, `tendsto_prod_range_succ_zero_iff_exists_zero_or_not_summable_sub`, `isKappaAlphaNonexpansiveOn_smul_closedBall`, `exists_mem_closedBall_norm_eq` |
| Section 3.1 (Theorem 3.3, Theorem 3.4, Corollary 3.5, lines 168–284) | `Papers/arxiv_2510_16403/OptimalBoundsIG.lean` | `IsAdmissibleIG`, `ishikawaIterIG_norm_sub_le_upperBoundIG`, `isUpperErrorBound_upperBoundIG`, `isOptimalUpperErrorBound_upperBoundIG`, `theorem_3_3_zero_factor_counterexample`, `tendsto_upperBoundIG_zero_iff_or_exists_zero`, `tendsto_upperBoundIG_zero_iff`, `lowerBoundG_mul_le_ishikawaIterIG_norm_sub`, `isLowerErrorBound_lowerBoundG_of_IG`, `isOptimalLowerErrorBound_lowerBoundIG`, `theorem_3_4_counterexample_of_lt`, `tendsto_lowerBoundIG_zero_of_lt_one`, `tendsto_lowerBoundIG_zero_iff_of_eq_one`, `tendsto_ishikawaIterIG_of_not_summable` |
| Section 3.2 (Theorem 3.6, Theorem 3.7, Corollary 3.8, lines 285–415) | `Papers/arxiv_2510_16403/OptimalBoundsG.lean` | `IsAdmissibleG`, `generalizedIterG_norm_sub_le_upperBoundG`, `isUpperErrorBound_upperBoundG`, `isOptimalUpperErrorBound_upperBoundG`, `theorem_3_6_zero_factor_counterexample`, `tendsto_upperBoundG_zero_iff_or_exists_zero`, `tendsto_upperBoundG_zero_iff`, `lowerBoundG_mul_le_generalizedIterG_norm_sub`, `isLowerErrorBound_lowerBoundG`, `isOptimalLowerErrorBound_lowerBoundG`, `tendsto_lowerBoundG_zero_of_lt_one`, `theorem_3_7_part2_boundary_counterexample`, `tendsto_lowerBoundG_zero_iff_of_eq_one_le`, `tendsto_lowerBoundG_zero_iff_of_eq_one`, `cor38_part1_counterexample`, `cor38_part2_counterexample`, `tendsto_generalizedIterG_of_not_summable`, `tendsto_generalizedIterG_of_eq_one`, `tendsto_generalizedIterG_iff_of_eq_one` |
| Section 4.1–4.3 (Theorems 4.2–4.5, lines 441–623) | `Papers/arxiv_2510_16403/Comparison.lean` | `ishikawaIterI_norm_sub_le`, `tendsto_ishikawaIterI_of_not_summable`, `ishikawaIterIM_norm_sub_le`, `tendsto_ishikawaIterIM_of_not_summable`, `lowerBoundI_mul_le_ishikawaIterI_norm_sub`, `lowerBoundIM_mul_le_ishikawaIterIM_norm_sub`, `ishikawaIterIGLowerBound`, `ishikawaIterIGLowerBound_mul_le_ishikawaIterIG_norm_sub`, `theorem_4_2_IG_faster_than_I`, `theorem_4_3_IG_faster_than_IM`, `generalizedIterG_convergesFasterThan_ishikawaIterI`, `generalizedIterG_convergesFasterThan_ishikawaIterIM`, `tendsto_prod_ratio_aStar_zero_iff`, `tendsto_prod_ratio_bStar_zero_iff`, `generalizedIterG_convergesFasterThan_ishikawaIterIG` |
| Joint-hypothesis non-vacuity witnesses (Sections 3 & 4) | `Papers/arxiv_2510_16403/Witnesses.lean` | `witness_section_3_1_upper_and_convergence`, `witness_section_3_1_lower_bounds`, `witness_section_3_2_G_bounds_and_convergence`, `witness_theorem_4_2_IG_faster_than_I`, `witness_theorem_4_3_IG_faster_than_IM`, `witness_theorems_4_4_and_4_5` |
| Umbrella re-export | `Papers/arxiv_2510_16403.lean` | Re-exports all six submodules above |

## Formalization Notes

During formalization of `OEB-2024-final.tex` (`arXiv:2510.16403v1`), five source-statement discrepancies were identified, each formalized with explicit Lean 4 counterexamples and sharp repaired theorems proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

### 1. Theorem 3.3 (`OEB-2024-final.tex:181-184,208-221`, `arXiv:2510.16403v1`): Zero Step Factors in $\mathcal{U}_n^{IG} \to 0$

- **Source statement and derivation**: Theorem 3.3 states unconditionally for $\alpha_1, \alpha_2 \in [0, 1]$ with $0 < \alpha_1 + \alpha_2 < 2$ and $(a_k), (b_k) \subset [0, 1]$ that
  $$\lim_{n \to \infty} \mathcal{U}_n^{IG} = 0 \Longleftrightarrow (1-\alpha_1)\sum_{k \in \mathbb{N}} a_k + (1-\alpha_1)\sum_{k \in \mathbb{N}} (1-b_k) + (1-\alpha_2)\sum_{k \in \mathbb{N}} b_k = +\infty.$$
  Lines 208–220 apply $\ln(\mathcal{U}_n^{IG})$ and Lemma 3.2, which requires each step factor $[1 - (1 - \alpha_1)a_k][\alpha_1 + (\alpha_2 - \alpha_1)b_k] > 0$.
- **Discrepancy**: When a single step factor vanishes (for instance $\alpha_1 = 0$, $\alpha_2 = 1$, $a_k = 0$, $b_0 = 0$, and $b_{k+1} = 1$), $\mathcal{U}_n^{IG} = 0$ for all $n \in \mathbb{N}$ while the series has only one nonzero term and converges. (Also in line 204, the optimality witness domain $\Omega = (0, 1/2)$ is neither closed nor contains $x^* = 0$; our formalization uses $\Omega = \overline{B}(0, 1/2)$ in any nontrivial real normed space.)
- **Lean counterexample**: `Papers.arxiv_2510_16403.theorem_3_3_zero_factor_counterexample` (`Papers/arxiv_2510_16403/OptimalBoundsIG.lean`).
- **Repaired formulation**:
  - `tendsto_upperBoundIG_zero_iff_or_exists_zero`: unconditional equivalence $\mathcal{U}_n^{IG} \to 0 \iff (\exists k,\, \text{step factor } k = 0) \lor \text{series diverges}$.
  - `tendsto_upperBoundIG_zero_iff` and `tendsto_upperBoundIG_zero_iff_of_mem_Ioo`: the exact series-divergence equivalence under strict positivity of step factors (in particular, when $\alpha_1, \alpha_2 \in (0, 1)$).

### 2. Theorem 3.4 (`OEB-2024-final.tex:224-279`, `arXiv:2510.16403v1`): Lower Error Bound Factor for `(IG)`

- **Source statement and derivation**: Theorem 3.4 states that for $T_1 \in \mathcal{N}_{\kappa_1,\alpha_1}(\Omega)$ and $T_2 \in \mathcal{N}_{\kappa_2,\alpha_2}(\Omega)$ with $a_k < \frac{1}{1+\kappa_1}$ and $b_k < \frac{\kappa_1}{\kappa_1+\alpha_2}$, the optimal lower error bound of `(IG)` is
  $$\mathcal{L}_n^{IG} = \prod_{k=0}^n [1 - (1 + \kappa_1)a_k][\kappa_1 - (\kappa_1 + \alpha_2)b_k].$$
  In lines 242–243, the derivation estimates
  $$\|y_n - x^*\| \ge (1 - a_n)\|x_n - x^*\| - a_n\|T_1(x_n) - T_1(x^*)\| \ge [1 - (1 + \kappa_1)a_n]\|x_n - x^*\|.$$
- **Discrepancy**: Because the term $-a_n\|T_1(x_n) - T_1(x^*)\|$ enters with a negative sign, bounding it from below requires the *upper* Lipschitz constant $\alpha_1$ ($\|T_1(x_n) - T_1(x^*)\| \le \alpha_1 \|x_n - x^*\|$), yielding the factor $[1 - (1 + \alpha_1)a_k]$ rather than $[1 - (1 + \kappa_1)a_k]$. When $\kappa_1 < \alpha_1$, $\mathcal{L}_n^{IG}$ can strictly exceed $\|x_{n+1} - x^*\| / \|x_0 - x^*\|$.
- **Lean counterexample**: `Papers.arxiv_2510_16403.theorem_3_4_counterexample_of_lt` (`Papers/arxiv_2510_16403/OptimalBoundsIG.lean`) takes $\Omega = [-1/2, 1/2] \subseteq \mathbb{R}$, $\kappa_1 = 9/10$, $\alpha_1 = 1$, $\kappa_2 = \alpha_2 = 0$, $a_k = 1/2$, $b_k = 0$, $T_1(x) = -x \in \mathcal{N}_{9/10, 1}(\Omega)$, $T_2(x) = 0 \in \mathcal{N}_{0,0}(\Omega)$, $x^* = 0$, and $x_0 = 1/4$. All standing and theorem hypotheses hold, yet $y_0 = 0$ and $x_1 = 0$, while $\mathcal{L}_0^{IG} \|x_0 - x^*\| = \frac{9}{800} > 0$, refuting both `IsLowerErrorBound` and `IsOptimalLowerErrorBound` for $\mathcal{L}_n^{IG}$.
- **Repaired formulation**:
  - For general $\kappa_1 \le \alpha_1$, assuming $a_k < \frac{1}{1+\alpha_1}$ and $b_k < \frac{\kappa_1}{\kappa_1+\alpha_2}$, the valid lower error bound is $\prod_{k=0}^n [1 - (1 + \alpha_1)a_k][\kappa_1 - (\kappa_1 + \alpha_2)b_k]$ (`lowerBoundG 1 κ₁ α₁ α₂`, proved in `lowerBoundG_mul_le_ishikawaIterIG_norm_sub` and `isLowerErrorBound_lowerBoundG_of_IG`).
  - When $\alpha_1 = \kappa_1$ (in particular, when $\kappa_1 = 1$), $\mathcal{L}_n^{IG}$ is indeed the optimal lower error bound (`isLowerErrorBound_lowerBoundIG`, `isOptimalLowerErrorBound_lowerBoundIG`).

### 3. Theorem 3.6 (`OEB-2024-final.tex:298-302,319-339`, `arXiv:2510.16403v1`): Zero Step Factors in $\mathcal{U}_n^G \to 0$

- **Source statement and derivation**: Theorem 3.6 states unconditionally for $\alpha_1, \alpha_2, \beta_1, \beta_2 \in [0, 1]$ with $0 < \alpha_1 + \alpha_2 + \beta_1 + \beta_2 < 4$ and $(a_k), (b_k) \subset [0, 1]$ that $\lim_{n \to \infty} \mathcal{U}_n^G = 0$ if and only if $(1-\alpha_1)\sum_{k \in \mathbb{N}} a_k + (1-\alpha_2)\sum_{k \in \mathbb{N}} b_k + (1-\beta_1)\sum_{k \in \mathbb{N}} (1-a_k) + (1-\beta_2)\sum_{k \in \mathbb{N}} (1-b_k) = +\infty$.
- **Discrepancy**: As in Theorem 3.3, taking $\ln \mathcal{U}_n^G$ in lines 319–338 requires strictly positive step factors. If $\alpha_1 = 0$, $\alpha_2 = \beta_1 = \beta_2 = 1$, $a_0 = 1$, $a_{k+1} = 0$, and $b_k = 0$, then $\mathcal{U}_n^G = 0$ for all $n \in \mathbb{N}$ while the series converges.
- **Lean counterexample**: `Papers.arxiv_2510_16403.theorem_3_6_zero_factor_counterexample` (`Papers/arxiv_2510_16403/OptimalBoundsG.lean`).
- **Repaired formulation**: `tendsto_upperBoundG_zero_iff_or_exists_zero` (unconditional equivalence including a zero-factor disjunct), `tendsto_upperBoundG_zero_iff` (under strict step-factor positivity), and `tendsto_upperBoundG_zero_iff_of_Ioo` (for $\alpha_1, \alpha_2, \beta_1, \beta_2 \in (0, 1)$).

### 4. Theorem 3.7 (`OEB-2024-final.tex:342-389`, `arXiv:2510.16403v1`): Optimality Witness Signs and Boundary Equality in Part (ii)

- **Source proof (line 365)**: To show that $\mathcal{L}_n^G = \prod_{k=0}^n [\kappa_1 - (\kappa_1 + \alpha_1)a_k][\kappa_2 - (\kappa_2 + \alpha_2)b_k]$ is attained, line 365 chooses $S_1(x) = \kappa_1 x$, $S_2(x) = \kappa_2 x$, $T_1(x) = \alpha_1 x$, and $T_2(x) = \alpha_2 x$ on $B(0, 1/2)$. With positive signs on $T_1, T_2$, the iterates produce $\mathcal{U}_n^G$ rather than $\mathcal{L}_n^G$ whenever $\alpha_1 a_k \ne 0$ or $\alpha_2 b_k \ne 0$.
  - **Repaired witness**: Taking $S_1(x) = \kappa_1 x$, $S_2(x) = \kappa_2 x$, $T_1(x) = -\alpha_1 x$, and $T_2(x) = -\alpha_2 x$ on $\Omega = \overline{B}(0, 1/2)$ attains $\|x_{n+1} - x^*\| = \mathcal{L}_n^G \|x_0 - x^*\|$ for all $n \in \mathbb{N}$ (`isOptimalLowerErrorBound_lowerBoundG` in `Papers/arxiv_2510_16403/OptimalBoundsG.lean`).
- **Source statement in Part (ii) (lines 344–355 & 375–388)**: Assuming non-strict inequalities $a_n \le \frac{\kappa_1}{\kappa_1 + \alpha_1}$ and $b_n \le \frac{\kappa_2}{\kappa_2 + \alpha_2}$, Part (ii) states for $\kappa_1 = \kappa_2 = 1$ that $\lim_{n \to \infty} \mathcal{L}_n^G = 0 \iff \sum_{n \in \mathbb{N}} (a_n + b_n) = +\infty$.
  - **Discrepancy**: When $\kappa_1 = \kappa_2 = 1$ and equality holds at a single index (e.g., $\alpha_1 = \alpha_2 = 1/2$, $a_0 = 2/3$, $a_{k+1} = 0$, $b_k = 0$), $\mathcal{L}_n^G = 0$ for all $n \in \mathbb{N}$ even though $\sum_{n \in \mathbb{N}} (a_n + b_n) = 2/3 < +\infty$.
  - **Lean counterexample & repairs**: `Papers.arxiv_2510_16403.theorem_3_7_part2_boundary_counterexample`, `tendsto_lowerBoundG_zero_iff_of_eq_one_le`, and `tendsto_lowerBoundG_zero_iff_of_eq_one` (`Papers/arxiv_2510_16403/OptimalBoundsG.lean`).

### 5. Corollary 3.8 (`OEB-2024-final.tex:391-414`, `arXiv:2510.16403v1`): Convergence Criterion for `(G)`

- **Source statement and derivation**: Corollary 3.8 claims that under the hypotheses of Theorem 3.7, $(x_n^G)$ converges to $x^*$ if either (i) $\min\{\kappa_1, \kappa_2\} < 1$ or (ii) $\kappa_1 = \kappa_2 = 1$ and $\sum_{n \in \mathbb{N}} (a_n + b_n) = +\infty$, and states in Eq. (21) that for $\alpha_1, \alpha_2 \in (0, 1)$ and $\kappa_1 = \kappa_2 = 1$, $\lim_{n \to \infty} x_n = x^* \iff \sum_{i \in \mathbb{N}} (a_i + b_i) = +\infty$. The proof deduces $\lim_{n \to \infty} x_n^G = x^*$ from $\lim_{n \to \infty} \mathcal{L}_n^G = 0$.
- **Discrepancy**: Because $\mathcal{L}_n^G \|x_0 - x^*\| \le \|x_{n+1}^G - x^*\|$ bounds the fixed-point distance from *below*, $\mathcal{L}_n^G \to 0$ does not imply $x_n^G \to x^*$ (even when strict step-size inequalities $a_n < \frac{\kappa_1}{\kappa_1 + \alpha_1}$, $b_n < \frac{\kappa_2}{\kappa_2 + \alpha_2}$ hold). Moreover, in Eq. (21) of Corollary 3.8, the forward implication ($\lim_{n \to \infty} x_n^G = x^* \implies \sum (a_i + b_i) = +\infty$) requires $x_0 \ne x^*$ and strict step bounds $a_n < 1/(1 + \alpha_1)$, $b_n < 1/(1 + \alpha_2)$.
- **Lean counterexamples**:
  - `Papers.arxiv_2510_16403.cor38_part1_counterexample` (`Papers/arxiv_2510_16403/OptimalBoundsG.lean`): on $\Omega = \mathbb{R}$ with $\alpha_1 = 1$, $\alpha_2 = 1/2$, $\beta_1 = \beta_2 = 1$, $\kappa_1 = 1/2$, $\kappa_2 = 1$, $a_n = b_n = 0$, $S_1 = S_2 = T_1 = \mathrm{id}$, $T_2(x) = \frac{1}{2} x$, $x^* = 0$, and $x_0 = 1$, every hypothesis of Theorem 3.7 (with strict step bounds), $\min\{\kappa_1, \kappa_2\} < 1$, and $x_0 \ne x^*$ holds, yet $x_n^G = 1$ for all $n \in \mathbb{N}$.
  - `Papers.arxiv_2510_16403.cor38_part2_counterexample` (`Papers/arxiv_2510_16403/OptimalBoundsG.lean`): on $\Omega = \mathbb{R}$ with $\alpha_1 = 1$, $\alpha_2 = 0$, $\beta_1 = \beta_2 = 1$, $\kappa_1 = \kappa_2 = 1$, $a_n = 1/3$, $b_n = 0$, $S_1 = S_2 = T_1 = \mathrm{id}$, $T_2(x) = 0$, $x^* = 0$, and $x_0 = 1$, every hypothesis of Theorem 3.7 (with strict step bounds), $\kappa_1 = \kappa_2 = 1$, $\sum_{n \in \mathbb{N}} (a_n + b_n) = +\infty$, and $x_0 \ne x^*$ holds, yet $x_n^G = 1$ for all $n \in \mathbb{N}$.
- **Repaired theorems**: Using the upper error bound $\mathcal{U}_n^G \to 0$ from Theorem 3.6, `Papers/arxiv_2510_16403/OptimalBoundsG.lean` proves:
  - `tendsto_generalizedIterG_of_not_summable`: strong convergence $x_n^G \to x^*$ whenever $(1 - \alpha_1)\sum a_k + (1 - \alpha_2)\sum b_k + (1 - \beta_1)\sum (1 - a_k) + (1 - \beta_2)\sum (1 - b_k) = +\infty$.
  - `tendsto_generalizedIterG_of_eq_one`: strong convergence $x_n^G \to x^*$ when $\kappa_1 = \kappa_2 = 1$, $\alpha_1 < 1$, $\alpha_2 < 1$, and $\sum_{n \in \mathbb{N}} (a_n + b_n) = +\infty$.
  - `tendsto_generalizedIterG_iff_of_eq_one`: the sharp equivalence $\lim_{n \to \infty} x_n^G = x^* \iff \sum_{n \in \mathbb{N}} (a_n + b_n) = +\infty$ when $\kappa_1 = \kappa_2 = 1$, $\alpha_1 < 1$, $\alpha_2 < 1$, $a_n < 1/(1 + \alpha_1)$, $b_n < 1/(1 + \alpha_2)$, and $x_0 \ne x^*$.
