# Formalization of `arXiv:2508.21409v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of A. J. E. M. Janssen, *Analysis of quantities determining the critical inverse temperature in the annealed Potts model with Pareto vertex weights* (`arXiv:2508.21409v3`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Three minor discrepancies in the compiled source text `2026juliArxiv.tex` (`arXiv:2508.21409v3`) were identified during formalization, verified with explicit Lean counterexamples on genuine Pareto parameters, and repaired in the formal statements.

## Source & Attribution

- **Title**: *Analysis of quantities determining the critical inverse temperature in the annealed Potts model with Pareto vertex weights*
- **Author(s)**: A. J. E. M. Janssen
- **Copyright**: Copyright © 2026 A. J. E. M. Janssen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.21409 (`arXiv:2508.21409v3`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all analytical definitions, identities, root characterizations, upper bounds, asymptotic regimes ($q \to \infty$ and $q \downarrow 2$), homogeneous-limit sharpness ($\tau \to \infty$, modeled by `MeasureTheory.Measure.dirac 1`), and Lemmas 9.1–9.3 in Sections 1–9 and Appendices A–B of `arXiv:2508.21409v3`, stated on Mathlib's probability-measure and Pareto-distribution carriers (`ProbabilityTheory.paretoMeasure 1 (τ - 1)`).

All declarations live inside `namespace Papers.arxiv_2508_21409`. Floating-point numerical tables in Sections 5, 6, and Appendix B (such as numerical approximations of $t_c'$ or $x_c$ at specific parameter tuples) are illustrative examples and are not formalized as floating-point approximations; the conjectured lower bound `(e83)` for all $q > 2$ is formalized in its proven large-$q$ asymptotic regime for $\tau > 4$ (`paretoTc_gt_conjectured_lower_eventually`) and its conditional consequence (`(b19)`, `paretoTc_div_log_of_conjectured_lower`). Three minor discrepancies in the compiled source text are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section | Equations / Results | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Sec. 1 | `(e1)`–`(e11+2)` | [`Defs.lean`](Papers/arxiv_2508_21409/Defs.lean), [`ParetoCriticality.lean`](Papers/arxiv_2508_21409/ParetoCriticality.lean) | `annealedF0`, `annealedPressure`, `annealedK`, `criticality_iff_annealedK_eq_zero`, `annealedK_eq_integral_F0`, `equal_area_at_critical`, `paretoF0_strictMonoOn`, `tendsto_paretoF0_atTop`, `deriv_paretoK_eq_F0`, `deriv_deriv_paretoK_eq_F0`, `paretoTcPrime_eq_tb`, `paretoTcDoublePrime_eq_tstar`, `paretoK_eq_integral_F0`, `pareto_equal_area_at_critical`, `pareto_critical_pair_unique` |
| Sec. 1 | `(e12)`–`(e14)` | [`ParetoRoots.lean`](Papers/arxiv_2508_21409/ParetoRoots.lean) | `paretoTc_spec`, `paretoTcPrime_spec`, `paretoTcDoublePrime_spec`, `paretoTcDoublePrime_lt_paretoTcPrime`, `paretoTcPrime_lt_paretoTc`, `paretoK_neg_iff`, `deriv_paretoK_neg_iff`, `deriv_deriv_paretoK_neg_iff` |
| Sec. 2–3 | `(e15)`–`(e19)`, `(e34)`–`(e36)` | [`Defs.lean`](Papers/arxiv_2508_21409/Defs.lean), [`ParetoSetup.lean`](Papers/arxiv_2508_21409/ParetoSetup.lean) | `paretoWeightMeasure`, `paretoD`, `hasDerivAt_paretoD`, `paretoF0_eq`, `paretoK_eq`, `hasDerivAt_paretoK`, `hasDerivAt_deriv_paretoK` |
| Sec. 4 | `(e20)`, `(e38)`–`(e59)` | [`Bounds.lean`](Papers/arxiv_2508_21409/Bounds.lean) | `paretoD_convexity_lower_bound`, `paretoTc_lt_two_log`, `paretoTcPrime_lt_three_halves_log`, `paretoTcDoublePrime_lt_log` |
| Sec. 5 & App. A | `(e22)`–`(e28)`, `(e60)`–`(e78)`, `(a1)`–`(a6)` | [`Bounds.lean`](Papers/arxiv_2508_21409/Bounds.lean), [`ParetoCriticality.lean`](Papers/arxiv_2508_21409/ParetoCriticality.lean), [`HomogeneousLemmas.lean`](Papers/arxiv_2508_21409/HomogeneousLemmas.lean) | `paretoTc_lt_newton_step`, `annealedK_two_log_eq_newton_ratio`, `paretoTc_lt_sharpened`, `homogTcPrime`, `homogTcPrime_spec`, `deriv_paretoK_newton_ratio_at_homogTcPrime`, `paretoTcPrime_lt_homogTcPrime`, `newton_iterand_paretoTcPrime_not_upper_bound` |
| Sec. 6 & App. B | `(e29)`, `(e79)`–`(e109)`, `(b1)`–`(b25)` | [`LargeQAsymptotics.lean`](Papers/arxiv_2508_21409/LargeQAsymptotics.lean), [`HomogeneousLemmas.lean`](Papers/arxiv_2508_21409/HomogeneousLemmas.lean) | `paretoD_mul_bounds`, `tendsto_paretoTc_div_log`, `paretoTc_div_log_isBigO`, `paretoTc_gt_conjectured_lower_eventually`, `paretoGammac_eq_elem`, `paretoGammac_bounds`, `paretoGammac_eventually_lt_alpha`, `paretoGammac_div_paretoTc_tendsto`, `paretoGammac_div_paretoTc_isBigO`, `paretoTcPrime_gt_log_eventually`, `paretoTcPrime_four_lt_log`, `tendsto_paretoTcPrime_div_log`, `tendsto_paretoTcDoublePrime_div_log`, `paretoK_neg_of_appB_criterion`, `paretoTc_div_log_of_conjectured_lower` |
| Sec. 7 | `(e31)`–`(e33)`, `(e110)`–`(e134)` | [`ParetoRoots.lean`](Papers/arxiv_2508_21409/ParetoRoots.lean), [`SmallQIntegrals.lean`](Papers/arxiv_2508_21409/SmallQIntegrals.lean), [`SmallQAsymptotics.lean`](Papers/arxiv_2508_21409/SmallQAsymptotics.lean) | `hasDerivAt_deriv_paretoK_eq_paretoPhi`, `smallQConst`, `tendsto_paretoTcDoublePrime_tau_four`, `tendsto_paretoTcDoublePrime_tau_between_four_five`, `tendsto_paretoTcDoublePrime_tau_five`, `tendsto_paretoTcDoublePrime_tau_gt_five` |
| Sec. 8 | `(e135)`–`(e139)` | [`Homogeneous.lean`](Papers/arxiv_2508_21409/Homogeneous.lean), [`HomogeneousLemmas.lean`](Papers/arxiv_2508_21409/HomogeneousLemmas.lean) | `homogF0`, `homogK`, `annealedF0_dirac_one`, `annealedK_dirac_one`, `homogK_unique_pos_zero`, `deriv_deriv_homogK_unique_pos_zero`, `paretoK_homogK_identity`, `deriv_paretoK_homogK_identity`, `tendsto_paretoTc_atTop`, `tendsto_paretoTcPrime_atTop`, `tendsto_paretoTcDoublePrime_atTop` |
| Sec. 9 | Lemmas 9.1–9.3, `(e140)`–`(e195)` | [`Homogeneous.lean`](Papers/arxiv_2508_21409/Homogeneous.lean), [`HomogeneousLemmas.lean`](Papers/arxiv_2508_21409/HomogeneousLemmas.lean), [`HomogeneousAsymptotics.lean`](Papers/arxiv_2508_21409/HomogeneousAsymptotics.lean) | `homogV`, `homogP`, `lemma_9_1`, `lemma_9_2`, `homogVZero`, `homogVZero_spec`, `lemma_9_3`, `homogVZero_strictAntiOn`, `homogCriticalTempPrime_strictMonoOn`, `homogCriticalTempPrime_div_log_strictAntiOn`, `homogCriticalTempPrime_small_q`, `homogCriticalTempPrime_large_q` |
| Formalization notes (`(e88)`, `(e139)`, `(b3)`) | Counterexamples & repairs | [`ErrataCounterexamples.lean`](Papers/arxiv_2508_21409/ErrataCounterexamples.lean) | `erratum_e139_counterexample`, `pareto_k_kprime_homogeneous_relation`, `erratum_e88_boundary_counterexample`, `paretoF0_bounds_pos`, `erratum_b3_counterexample` |

## 1. Spurious Remainder Term in the First Differential Identity (`(e139)`, Section 8)

- **Source location**: `2026juliArxiv.tex`, Section 8, Equation `(e139)`, line 797 (`arXiv:2508.21409v3`).
- **Note**: The first identity in `(e139)` is written as
  $$\frac{\tau - 1}{\tau - 2}\mathcal{K}(t) - \frac{t}{\tau - 2}\mathcal{K}'(t) = \mathcal{K}_H(t) + \frac{t}{(\tau - 2)^2},$$
  whereas substituting `(e16)`, `(e17)`, and `(e136)` cancels all $D(t)$ and $t/(\tau - 2)$ terms identically, leaving zero remainder:
  $$\frac{\tau - 1}{\tau - 2}\mathcal{K}(t) - \frac{t}{\tau - 2}\mathcal{K}'(t) = \mathcal{K}_H(t).$$
- **Counterexample**: At the standing Pareto parameters $\tau = 4$, $q = 3$, and $t = 1$, the left-hand side equals $\mathcal{K}_H(1) \ne \mathcal{K}_H(1) + \frac{1}{4}$. Formalized in `Papers.arxiv_2508_21409.erratum_e139_counterexample` (`ErrataCounterexamples.lean`).
- **Formalized statement**: Formalized in `Papers.arxiv_2508_21409.pareto_k_kprime_homogeneous_relation` (`ErrataCounterexamples.lean`) and `Papers.arxiv_2508_21409.paretoK_homogK_identity` (`Homogeneous.lean`).

## 2. Boundary Case $t = 0$ in the Strict Lower Bound for $\mathcal{F}_0(t)$ (`(e88)`, Section 6)

- **Source location**: `2026juliArxiv.tex`, Section 6, Equation `(e88)`, line 506 (`arXiv:2508.21409v3`).
- **Note**: Equation `(e88)` states the strict inequality
  $$1 - \frac{q}{e^t + q - 1} < \mathcal{F}_0(t) < 1, \qquad t \ge 0.$$
  At the boundary $t = 0$, both $1 - \frac{q}{e^0 + q - 1}$ and $\mathcal{F}_0(0)$ equal $0$, so strict inequality holds for $t > 0$ (in particular at $t = t_c > 0$, where `(e88)` is applied to obtain `(e89)`), while non-strict inequality holds at $t = 0$.
- **Counterexample**: At $\tau = 4$, $q = 3$, and $t = 0$, $1 - \frac{3}{e^0 + 3 - 1} = 0 = \mathcal{F}_0(0)$. Formalized in `Papers.arxiv_2508_21409.erratum_e88_boundary_counterexample` (`ErrataCounterexamples.lean`).
- **Formalized statement**: Formalized for $t > 0$ in `Papers.arxiv_2508_21409.paretoF0_bounds_pos` (`ErrataCounterexamples.lean`) and `Papers.arxiv_2508_21409.paretoF0_bounds` (`LargeQAsymptotics.lean`), and with $\le$ for $t \ge 0$ in `Papers.arxiv_2508_21409.paretoF0_bounds_nonneg` (`ErrataCounterexamples.lean`).

## 3. Misprinted Coefficient in the Appendix B Restatement of $\mathcal{K}(t)$ (`(b3)`, Appendix B)

- **Source location**: `2026juliArxiv.tex`, Appendix B, Equation `(b3)`, line 1163 (and lines 1179, 1181 in `(b7)`, `arXiv:2508.21409v3`).
- **Note**: Equation `(b3)` restates `(e16)` with linear-term coefficient $\left(\frac{1}{\tau - 2} - \frac{q + 1}{2q}\right) t$ instead of $\left(\frac{1}{\tau - 1} - \frac{q + 1}{2q}\right) t$, differing from the true $\mathcal{K}(t)$ in `(e16)` by $\frac{t}{(\tau - 1)(\tau - 2)} \ne 0$ for all $\tau \ge 4$, $q > 2$, and $t > 0$. The downstream simplification in line 1183 of `(b7)` and the fixed-point equation `(b8)` use the correct $\frac{1}{\tau - 1}$ coefficient from `(e16)`.
- **Counterexample**: At the standing Pareto parameters $\tau = 4$, $q = 3$, and $t = 1$, $\mathcal{K}(1)$ differs from the right-hand side of `(b3)` by $\frac{1}{6}$. Formalized in `Papers.arxiv_2508_21409.erratum_b3_counterexample` (`ErrataCounterexamples.lean`).
- **Formalized statement**: The correct formula `(e16)` is formalized in `Papers.arxiv_2508_21409.paretoK_eq` (`ParetoSetup.lean`) and its $t = x \ln p$ form `(b15)` in `Papers.arxiv_2508_21409.paretoK_at_mul_log` (`LargeQAsymptotics.lean`).
