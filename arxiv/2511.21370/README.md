# Bounds for the Success Probability in the Odds Theorem (`arXiv:2511.21370`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Bounds for the Success Probability in the Odds Theorem* by A. M. Kabaeva, A. V. Logachov, and A. A. Yambartsev, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This section documents a discrepancy identified while formalizing `stat1_v4.tex` (`arXiv:2511.21370`, 2025-11-26) in which a necessity claim does not hold under the stated hypotheses, together with compiling Lean counterexamples on genuine probability spaces and the repaired sharp characterizations.

### Discrepancy 1: Equality characterization in Theorem 2

- **Source location**: `stat1_v4.tex` (`arXiv:2511.21370`), Section 1, Theorem 2 (lines 333–336, Eq. (3)) and Section 2.1, proof of Theorem 2 (lines 440–444).
- **Note**: Theorem 2 asserts that the upper bound $V_n \le R_s / (1 + R_s)$ is attained *only* for the probability sequence
  $$p_s = \frac{R_s}{1 + R_s}, \qquad p_j = 0 \quad \text{for all } j \neq s,$$
  and the proof on lines 440–444 writes that $\prod_{j=s}^n (1 + r_j) = 1 + R_s$ holds only when $r_s = R_s$ and $r_j = 0$ for all $j \ne s$. While this configuration is sufficient whenever it is consistent with the threshold $s$ (namely when $s = 1$, or when $s \ge 2$ and $R_s \ge 1$), necessity fails in two respects:
  1. When $s \ge 2$, the probabilities $p_1, \dots, p_{s-1}$ do not appear in $\prod_{j=s}^n (1 + r_j)$ or $R_s$ and only contribute nonnegative terms to $R_l$ for $l < s$. Hence any $p_1, \dots, p_{s-1} \in [0, 1)$ preserve $s$, $R_s$, and equality $V_n = R_s / (1 + R_s)$.
  2. When $s = 1$ and $0 < R_1 < 1$, the identity $\prod_{j=1}^n (1 + r_j) = 1 + \sum_{j=1}^n r_j$ with $r_j \ge 0$ holds whenever *at most one* coordinate $i \in \{1, \dots, n\}$ has $r_i > 0$; the active coordinate $i$ need not equal $s = 1$.
- **Compiling Lean counterexamples** (in `Papers/arxiv_2511_21370/UpperBound.lean`, on `Fin 2 → Bool` equipped with the independent Bernoulli product measure `ProbabilityTheory.brussBernoulliMeasure`, satisfying `0 < n`, `0 ≤ p_j < 1`, and `iIndepFun`):
  - `Papers.arxiv_2511_21370.erratum_th3_counterexample_below_threshold`: takes $n = 2$ and $(p_1, p_2) = (1/2, 1/2)$, giving $r_1 = r_2 = 1$, $s = 2$, $R_2 = 1$, and $V_2 = 1/2 = R_2 / (1 + R_2)$, yet $p_1 = 1/2 \neq 0$.
  - `Papers.arxiv_2511_21370.erratum_th3_counterexample_threshold_one`: takes $n = 2$ and $(p_1, p_2) = (0, 1/3)$, giving $r_1 = 0$, $r_2 = 1/2$, $s = 1$, $R_1 = 1/2$, and $V_2 = 1/3 = R_1 / (1 + R_1)$, yet $p_1 = 0 \neq R_1 / (1 + R_1)$ and $p_2 = 1/3 \neq 0$.
- **Repaired sharp characterization** (in `Papers/arxiv_2511_21370/UpperBound.lean`):
  - `Papers.arxiv_2511_21370.brussValue_eq_div_one_add_iff` / `Papers.arxiv_2511_21370.measureReal_brussWinEvent_eq_div_one_add_iff`: equality $V_n = R_s / (1 + R_s)$ holds if and only if at most one index $j \in \{s, \dots, n\}$ satisfies $p_j \neq 0$ (equivalently, either $R_s = 0$, or there exists $i \in \{s, \dots, n\}$ with $p_i = R_s / (1 + R_s)$ and $p_j = 0$ for all $j \in \{s, \dots, n\} \setminus \{i\}$).
  - `Papers.arxiv_2511_21370.brussValue_eq_div_one_add_iff_of_one_le` / `Papers.arxiv_2511_21370.brussValue_eq_div_one_add_iff_of_two_le`: under $1 \le R_s$ (and in particular whenever $s \ge 2$), equality holds if and only if $p_s = R_s / (1 + R_s)$ and $p_j = 0$ for all $j > s$ (with $p_1, \dots, p_{s-1} \in [0, 1)$ arbitrary).

## Source & Attribution

- **Title**: *Bounds for the Success Probability in the Odds Theorem*
- **Authors**: A. M. Kabaeva, A. V. Logachov, A. A. Yambartsev
- **Source**: https://arxiv.org/abs/2511.21370 (`arXiv:2511.21370v1`, 2025-11-26, `stat1_v4.tex`)
- **Copyright**: Copyright © 2025 A. M. Kabaeva, A. V. Logachov, A. A. Yambartsev.
- **Source Paper License**: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties (CC BY 4.0, Section 5).
- **Modifications**: This Lean 4 formalization (`Papers/arxiv_2511_21370.lean`, `Papers/arxiv_2511_21370/*.lean`, and `README.md`) is an AI-generated adaptation derived from the preprint.
- **Non-Endorsement**: No endorsement by the original authors is implied.

## Scope & Formalization Notes

- **Scope**: Formalizes all compiled mathematical results in `stat1_v4.tex`: Bruss's odds theorem (Theorem 1), the Bruss (2003) and Allaart–Islas (2016) lower bounds, the simplex log-sum bound (Lemma 1), the sharp upper bound and amended equality characterization (Theorem 2), all three casewise lower bounds with equality and infimum-attainment realizations (Theorem 3), the threshold-only lower bound (Corollary 1), Remarks 1–3, and the Lindley secretary-problem correspondence (with Martin Gardner's 10-candidate example).
- **Probabilistic carriers & domain conventions**: Random indicators are modeled as measurable `{0, 1}`-valued mutually independent random variables `I : Fin n → Ω → ℝ` (`iIndepFun I P`) on an arbitrary probability space `(Ω, m0, P)` (`IsProbabilityMeasure P`), with natural filtration `ProbabilityTheory.brussFiltration` and Mathlib stopping times (`MeasureTheory.IsStoppingTime`). Sharpness, equality, and counterexample witnesses are realized explicitly on the finite product space `Fin n → Bool` under `ProbabilityTheory.brussBernoulliMeasure`. Routine standing hypotheses (`0 < n`, `p_j < 1` so odds `p_j / (1 - p_j)` are finite real numbers, and `s < n` in Theorem 3, item 3 / Remark 3) are stated explicitly.
- **Note**: Necessity in the equality condition of Theorem 2 (Eq. (3)) does not hold as stated; see [Formalization Notes](#formalization-notes) for compiling counterexamples on `Fin 2 → Bool` and the repaired sharp characterization.

## Module Map

| Source section / result | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1, Theorem 1 | `PaperLib.Probability.OptimalStopping.OddsTheorem` | `ProbabilityTheory.brussThreshold`, `ProbabilityTheory.brussValue`, `ProbabilityTheory.brussStoppingTime`, `ProbabilityTheory.bruss_odds_theorem`, `ProbabilityTheory.iIndepSet.bruss_odds_theorem`, `ProbabilityTheory.brussBernoulliMeasure` |
| Section 2.1, Lemma 1 | `Papers.arxiv_2511_21370.UpperBound` | `Papers.arxiv_2511_21370.simplexDomain`, `Papers.arxiv_2511_21370.sSup_neg_sum_log_one_add_le`, `Papers.arxiv_2511_21370.sSup_neg_sum_log_one_add_eq`, `Papers.arxiv_2511_21370.neg_sum_log_one_add_eq_of_single` |
| Section 1 & Section 2.1, Theorem 2 | `Papers.arxiv_2511_21370.UpperBound` | `Papers.arxiv_2511_21370.brussValue_le_div_one_add`, `Papers.arxiv_2511_21370.measureReal_brussWinEvent_le_div_one_add`, `Papers.arxiv_2511_21370.brussValue_eq_div_one_add_iff`, `Papers.arxiv_2511_21370.brussValue_eq_div_one_add_iff_of_one_le`, `Papers.arxiv_2511_21370.erratum_th3_counterexample_below_threshold`, `Papers.arxiv_2511_21370.erratum_th3_counterexample_threshold_one` |
| Section 1 & Section 2.2, Theorem 3, Items 1–2 | `Papers.arxiv_2511_21370.LowerBounds` | `Papers.arxiv_2511_21370.brussValue_ge_case1`, `Papers.arxiv_2511_21370.exists_bruss_case1_equality_realization`, `Papers.arxiv_2511_21370.brussValue_ge_case2`, `Papers.arxiv_2511_21370.exists_bruss_case2_equality_realization` |
| Section 1 & Section 2.2, Theorem 3, Item 3 & Corollary 1 | `Papers.arxiv_2511_21370.LowerBoundsCase3` | `Papers.arxiv_2511_21370.brussValue_gt_case3`, `Papers.arxiv_2511_21370.tendsto_brussValue_case3WitnessProb`, `Papers.arxiv_2511_21370.exists_bruss_case3_near_infimum`, `Papers.arxiv_2511_21370.brussValue_ge_of_two_le_brussThreshold`, `Papers.arxiv_2511_21370.measureReal_brussWinEvent_ge_of_two_le_brussThreshold` |
| Section 1, Remarks 1–3, literature bounds & secretary problem | `Papers.arxiv_2511_21370.Corollaries` | `Papers.arxiv_2511_21370.brussValue_remark1_chain`, `Papers.arxiv_2511_21370.case2_lowerBound_strictMono_threshold`, `Papers.arxiv_2511_21370.brussValue_ge_allaartIslas_of_one_le_oddsTailSum`, `Papers.arxiv_2511_21370.exists_bruss_allaartIslas_equality_realization`, `Papers.arxiv_2511_21370.brussValue_gt_exp_neg_one_of_one_le_oddsTailSum`, `Papers.arxiv_2511_21370.not_const_odds_in_case3`, `Papers.arxiv_2511_21370.oddsTailSum_secretarySuccessProb_eq_lindleyTailSum`, `Papers.arxiv_2511_21370.exists_gardner_ten_candidate_secretary_realization` |
| Umbrella re-export | `Papers.arxiv_2511_21370` | Re-exports all modules above |
