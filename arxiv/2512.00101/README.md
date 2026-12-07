# The Bottleneck Birthday Problem (`arXiv:2512.00101`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **The Bottleneck Birthday Problem** by Chijul B. Tripathy
([arXiv:2512.00101](https://arxiv.org/abs/2512.00101), `v2`), built over `Mathlib`, `TauCeti`,
and `PaperLib` under the standard Lean axioms only (`0` `sorry` placeholders, `0` custom
axioms, `0` megatheorems).

## Mathematical Overview

Given $n$ people and a year of $m$ days under independent uniform birthday assignments, the
**bottleneck birthday problem** asks for the exact probability $P(m, n, r)$ that no single day
accumulates more than $r$ birthdays ($X_j \le r$ for every day $j \in \{1, \dots, m\}$), together
with the largest group size
$$n_{\max}(m, r, \gamma) = \max\{n \in \mathbb{N} \mid P(m, n, r) \ge \gamma\}$$
meeting a target probability threshold $\gamma \in (0, 1]$. At $r = 1$, $1 - P(m, n, 1)$ recovers
the classic birthday collision probability.

All mathematical definitions, closed-form summations, combinatorial identities, recurrence
relations, worked restricted-Stirling examples, and dynamic-programming algorithm equivalences from
Sections 1–4 of the `v2` paper are formalized and proved in full generality, together with
pure-kernel verifications of the Section 1 classic birthday thresholds and certified cells of Table 1
(full row $r = 1$, full column $m = 10$, and multi-collision cells $(25, 2), (50, 2), (25, 3)$,
backed by the universal DP threshold bridge `nMax_half_eq_of_dp`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2512_00101.Defs` | Uniform configuration space `BirthdayConfig m n`, uniform probability measure `birthdayMeasure m n`, marginal probability `birthdayMeasure_personDay`, mutual coordinate independence `iIndepFun_eval_birthdayMeasure`, day occupancies `dayOccupancy`, bottleneck event `RespectsBottleneck`, valid count `configCount`, probability `bbpProb`, classic birthday complementarity, single-day binomial law (`dayOccupancy_prob_eq_binomial`, `birthdayMeasure_dayOccupancy_eq_binomial`), multinomial sum formula (Eq. 2) over canonical `PaperLib` composition carriers `boundedCompositions` and `weakCompositions`, stars-and-bars bound, monotonicity in $n$ and $r$, and threshold `nMax` (Eq. 1) with `nMax_one_eq`, `r_le_nMax`, and `not_bddAbove_feasiblePeople_zero`. |
| `Papers.arxiv_2512_00101.StirlingRestricted` | Unlabeled set partitions `setPartitions` and $r$-restricted set partitions `restrictedSetPartitions` over canonical `Mathlib` `Finpartition`, $r$-restricted Stirling numbers of the second kind `restrictedStirling2` ($\left\{{n \atop k}\right\}_{\le r}$), agreement with `Nat.stirlingSecond`, three-term recurrence (Eqs. 9–10), Section 3.3 examples, exact-$k$-day count `countingWays` ($T(m, n, k, r)$), and restricted-Stirling BBP sum. |
| `Papers.arxiv_2512_00101.Recurrences` | One-day-at-a-time recurrence with base cases (`bbpProb_one_day`, `bbpProb_zero_people`, `bbpProb_zero_days_of_pos`), exact-$k$-day counting recurrence, conditional step survival probability `stepSurvivalProb` ($Q(m, n, r)$), conditional full-day expectation `expectedFullDaysGivenValid`, direct probability recurrence, and memoization coefficient recurrence. |
| `Papers.arxiv_2512_00101.Witnesses` | Executable rational evaluators for all four Section 3 recurrence families with formal equivalence `all_four_recurrence_algorithms_agree` and Table 2 benchmark instance `table2_case_four_algorithms_agree`, verified linear-step row DP `dpConfigCount`, classic birthday thresholds ($m = 365$, $n = 22, 23, 366$), certified Table 1 thresholds, and unconditional joint witnesses `bottleneck_birthday_joint_witness` and `birthdayMeasure_joint_witness`. |
| `Papers.arxiv_2512_00101` | Root umbrella module re-exporting all submodules via `public import`. |

## Paper-to-Lean Correspondence

| Source Reference | Mathematical Content | Lean Declaration(s) |
| :--- | :--- | :--- |
| Section 1 (lines 145–146) | Classic birthday problem ($m = 365$): collision probability $< 1/2$ at $n = 22$, $> 1/2$ at $n = 23$, and $= 1$ at $n = 366$ | `classicBirthdayCollisionProb_365_22_lt_half`, `classicBirthdayCollisionProb_365_23_gt_half`, `classicBirthdayCollisionProb_365_366_eq_one` |
| Section 2, Model (lines 153–160) | Uniform space $\Omega = \mathrm{Fin}\,n \to \mathrm{Fin}\,m$, uniform probability measure, marginal day probability $1/m$, mutual coordinate independence, occupancies $X_j$, $\sum_j X_j = n$, single-day $\mathrm{Binomial}(n, 1/m)$ law | `BirthdayConfig`, `birthdayMeasure`, `isProbabilityMeasure_birthdayMeasure`, `birthdayMeasure_singleton`, `birthdayMeasure_respectsBottleneck`, `birthdayMeasure_personDay`, `personDayProb_eq_one_div`, `iIndepFun_eval_birthdayMeasure`, `dayOccupancy`, `sum_dayOccupancy_eq`, `dayOccupancy_prob_eq_binomial`, `birthdayMeasure_dayOccupancy_eq_binomial` |
| Section 2, Classic $r = 1$ (line 169) | Injectivity at $r = 1$, $T(m, n, 1) = m^{\underline{n}}$, $P_{\mathrm{classic}}(m, n) = 1 - P(m, n, 1)$ | `respectsBottleneck_one_iff_injective`, `configCount_cap_one`, `birthdayMeasure_classicCollision`, `classicBirthdayCollisionProb_eq_one_sub` |
| Section 2, Eq. (1) (lines 157–158) | Monotonicity of $P(m, n, r)$ in $n$ and $r$; $n_{\max}(m, r, \gamma) = \max\{n \mid P(m, n, r) \ge \gamma\}$; binary-search equivalence $k \le n_{\max} \iff \gamma \le P(m, k, r)$; $\gamma = 1$ and $\gamma = 0$ boundary behavior | `bbpProb_antitone_people`, `bbpProb_monotone_cap`, `nMax`, `isGreatest_nMax`, `le_nMax_iff`, `nMax_eq_iff`, `nMax_le_mul`, `nMax_one_eq`, `r_le_nMax`, `not_bddAbove_feasiblePeople_zero` |
| Section 2, Eq. (2) (lines 163–167) | Multinomial representation $P(m, n, r) = m^{-n} \sum_{n_1 + \dots + n_m = n,\, n_j \le r} \binom{n}{n_1, \dots, n_m}$ and weak-composition stars-and-bars count $\binom{n + m - 1}{m - 1}$ | `boundedCompositions`, `weakCompositions`, `configCount_eq_sum_multinomial`, `bbpProb_eq_multinomial_sum`, `card_weakCompositions`, `card_boundedCompositions_le` |
| Section 3.1, Eq. (3) (`\label{eqn:odtrecurrence}`, lines 179–187) | One-day-at-a-time recurrence $P(m, n, r) = \sum_{k=0}^{\min(n, r)} \binom{n}{k} \frac{(m-1)^{n-k}}{m^n} P(m-1, n-k, r)$ and base cases ($P(1, n, r)$, $P(m, 0, r) = 1$, $P(0, n, r) = 0$ for $n \ge 1$) | `configCount_succ_days`, `bbpProb_one_day_recurrence`, `bbpProb_zero_people`, `bbpProb_zero_days_of_pos`, `bbpProb_one_day`, `bbpProb_eq_one_of_le`, `bbpProb_eq_zero_of_gt_mul` |
| Section 3.2, Eqs. (4)–(7) (`\label{eqn:countingrecurrence}`, lines 204–230) | Exact-$k$-day count $T(m, n, k, r)$, three-term recurrence $T(m, n, k, r) = (m - k + 1)T(m, n-1, k-1, r) + k T(m, n-1, k, r) - m \binom{n-1}{r} T(m-1, n-1-r, k-1, r)$, and $P(m, n, r) = m^{-n} \sum_{k=\lceil n/r \rceil}^{\min(m, n)} T(m, n, k, r)$ | `countingWays`, `countingWays_succ_people_add`, `countingWays_recurrence_int`, `countingWaysInt_recurrence`, `configCount_eq_sum_countingWays`, `bbpProb_eq_sum_countingWays` |
| Section 3.3, Eqs. (8)–(10) (lines 243–282) | Standard Stirling numbers $\left\{{n \atop k}\right\}$, $r$-restricted Stirling numbers $\left\{{n \atop k}\right\}_{\le r}$, recurrence $\left\{{n \atop k}\right\}_{\le r} = \left\{{n-1 \atop k-1}\right\}_{\le r} + k\left\{{n-1 \atop k}\right\}_{\le r} - \binom{n-1}{r}\left\{{n-1-r \atop k-1}\right\}_{\le r}$, and worked examples $\left\{{4 \atop 2}\right\} = 7$, $\left\{{4 \atop 2}\right\}_{\le 3} = 7$, $\left\{{5 \atop 2}\right\}_{\le 3} = 10$, $\left\{{5 \atop 3}\right\}_{\le 3} = 25$ | `setPartitions`, `card_setPartitions_eq_stirlingSecond`, `stirlingSecond_piecewise_recurrence`, `restrictedSetPartitions`, `restrictedStirling2`, `restrictedStirling2_succ_succ_add`, `restrictedStirling2_recurrence_int`, `stirlingSecond_four_two`, `restrictedStirling2_four_two_three`, `restrictedStirling2_five_two_three`, `restrictedStirling2_five_three_three` |
| Section 3.4, Eqs. (11)–(12) (`\label{eqn:strbbprecurrence}`, lines 291–297) | Decomposition $T(m, n, k, r) = \binom{m}{k} k! \left\{{n \atop k}\right\}_{\le r}$ and $P(m, n, r) = m^{-n} \sum_{k=\lceil n/r \rceil}^{\min(m, n)} \binom{m}{k} k! \left\{{n \atop k}\right\}_{\le r}$ | `card_surjectiveBoundedConfigs`, `countingWays_eq_choose_mul_factorial_mul_restrictedStirling2`, `configCount_eq_sum_restrictedStirling2`, `bbpProb_eq_sum_restrictedStirling2` |
| Section 3.5, Eqs. (13)–(18) (`\label{eqn:PQrelation}`, lines 306–360) | Probability ratio $P(m, n, r) = T(m, n, r) / m^n$, conditional survival $P(m, n, r) = P(m, n-1, r) Q(m, n, r)$, full-day conditional expectation $Q = 1 - \frac{1}{m}\mathbb{E}[\text{full days} \mid \mathcal{E}_{n-1}]$, direct recurrence $P(m, n, r) = P(m, n-1, r) - \binom{n-1}{r}\frac{(m-1)^{n-1-r}}{m^{n-1}}P(m-1, n-1-r, r)$, and $c_{m,n,r}$ update | `bbpProb_eq_div`, `pow_mul_bbpProb`, `stepSurvivalProb`, `bbpProb_eq_mul_stepSurvivalProb`, `condProbDayFull_eq`, `expectedFullDaysGivenValid_eq`, `stepSurvivalProb_eq_one_sub_expectedFullDays`, `stepSurvivalProb_eq_one_sub_count`, `stepSurvivalProb_eq_one_sub_prob`, `bbpProb_direct_recurrence`, `correctionCoeff`, `correctionCoeff_recurrence` |
| Section 4, Table 1, & Table 2 (`\label{tab:all_approaches}`, lines 367–412) | Agreement of all four Section 3 algorithms (including $(m, n, r) = (365, 1384, 10)$), exact Table 1 $n_{\max}(m, r, 1/2)$ evaluations (row $r = 1$, column $m = 10$, and $(25, 2), (50, 2), (25, 3)$), and unconditional joint non-vacuity witnesses | `all_four_recurrence_algorithms_agree`, `table2_case_four_algorithms_agree`, `dpConfigCount_eq_configCount`, `nMax_half_eq_of_dp`, `table1_row_r1`, `table1_col_m10`, `table1_higher_caps`, `concreteSurjectiveConfig_mem`, `fiberPartition_concreteSurjectiveConfig_mem`, `bottleneck_birthday_joint_witness`, `birthdayMeasure_joint_witness` |

## Formalization Notes

### Probability Space, Independence, and Canonical Carriers

We model the finite sample space of birthday assignments of $n$ people across $m$ days as
`BirthdayConfig m n := Fin n → Fin m`, equipped with Mathlib's uniform probability measure
`MeasureTheory.Measure.uniformOfFinset Finset.univ` (`birthdayMeasure m n`, verified via
`TauCeti.Probability.isProbabilityMeasure_uniformOfFinset_univ` in
`isProbabilityMeasure_birthdayMeasure` whenever $m \ge 1$). Marginal uniformity (`1 / m`) and
mutual independence of individual birthday coordinates are proved in `birthdayMeasure_personDay` and
`iIndepFun_eval_birthdayMeasure`. Bounded and weak compositions in Equation (2) reuse the canonical
`PaperLib` carrier `Combinatorics.boundedWeakCompositions` (with stars-and-bars cardinality
`card_weakCompositions` derived from `Combinatorics.card_boundedWeakCompositions_const_self_of_card_pos`),
and unlabeled set partitions in Section 3.3–3.4 use Mathlib's canonical `Finpartition` type.

### Boundary Conventions in Section 2 (`BottleneckBirthdayProblem.tex`, `arXiv:2512.00101v2`)

1. **Threshold $\gamma = 0$ (`BottleneckBirthdayProblem.tex:153,157`):** The `v2` problem definition
   allows $\gamma \in [0, 1]$ and defines $n_{\max}$ as $\max\{n \mid \dots \land P(\max_i X_i \le r) \ge \gamma\}$.
   At $\gamma = 0$, every $n \in \mathbb{N}$ satisfies $P(m, n, r) \ge 0$, so the feasible set is
   unbounded above (`not_bddAbove_feasiblePeople_zero`) and no maximum exists; `isGreatest_nMax`
   and `le_nMax_iff` accordingly hold for $\gamma \in (0, 1]$ (including $\gamma = 1$, where
   `nMax_one_eq` gives $n_{\max}(m, r, 1) = r$), while `nMax m r 0` evaluates via Lean's `Nat.sSup`
   convention (`0`). Moreover, `r_le_nMax` proves $r \le n_{\max}(m, r, \gamma)$ whenever $m \ge 1$
   and $\gamma \in (0, 1]$, so for $r \ge 1$ the maximum over $n \ge 1$ agrees with the maximum over
   $n \in \mathbb{N}$.
2. **Equation (2) LHS notation (`BottleneckBirthdayProblem.tex:163`):** The left-hand side of
   Equation (2) prints $\max\{X_1, \dots, X_m\} \le \gamma$ as a typographical slip for
   $\max\{X_1, \dots, X_m\} \le r$ (the right-hand side and surrounding prose use $r$);
   `bbpProb_eq_multinomial_sum` formalizes the intended threshold $r$.

### Recurrence Domains and Integer Cast Formulations

In Lean, subtraction on `ℕ` truncates at zero. For each recurrence whose combinatorial derivation
subtracts an overcounted term (Sections 3.2, 3.3, and 3.5), we provide both an exact additive
identity in `ℕ` (such as `countingWays_succ_people_add`, `restrictedStirling2_succ_succ_add`, and
`configCount_succ_people_add`) and the corresponding signed subtraction identity over `ℤ` or `ℝ`
(`countingWays_recurrence_int`, `countingWaysInt_recurrence`, `restrictedStirling2_recurrence_int`,
and `bbpProb_direct_recurrence`). In particular, `countingWaysInt` extends $T(m, n, k, r)$ to all
integer indices $m, n, k \in \mathbb{Z}$ by zero on negative arguments so that Equation (5) holds
uniformly for all $m, n, k \ge 0$ including boundary indices $n - 1 - r < 0$.

### Pure-Kernel Verification Scope for Section 4 Tables

To verify numerical thresholds inside Lean's kernel without `native_decide`,
`Papers.arxiv_2512_00101.Witnesses` defines a structurally recursive row-by-row dynamic
programming evaluator `dpConfigCount` and proves `dpConfigCount_eq_configCount` from the
Section 3.5 recurrence `configCount_succ_people_add`. Combined with `nMax_eq_iff`, each threshold
`nMax m r (1 / 2) = n₀` reduces via `nMax_half_eq_of_dp` to two integer inequalities verified by
`decide`. `table1_row_r1`, `table1_col_m10`, and `table1_higher_caps` certify the full row
$r = 1$ ($m \in \{10, 25, 50, 100, 200, 365, 500, 1000\}$), full column $m = 10$
($r \in \{1, \dots, 10\}$), and $(m, r) \in \{(25, 2), (50, 2), (25, 3)\}$ inside the kernel; the
remaining interior cells of Table 1 and the empirical wall-clock timings and informal asymptotic
complexity columns of Table 2 are not individually evaluated in the
kernel, though `table2_case_four_algorithms_agree` proves exact agreement of all four algorithms
at $(365, 1384, 10)$.

## Source & Attribution

Adapted (AI-generated Lean 4 formalization) from:

- **Title**: *The Bottleneck Birthday Problem*
- **Author**: Chijul B. Tripathy
- **Source**: arXiv:2512.00101 (v2), <https://arxiv.org/abs/2512.00101>
- **Copyright**: Copyright (c) 2026 Chijul B. Tripathy
- **Source License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties.
- **Modifications**: Mathematical definitions, recurrence relations, combinatorial identities, and
  proofs from the source paper were translated, structured, and machine-checked in Lean 4 over
  `Mathlib`, `TauCeti`, and `PaperLib`; no endorsement by the original author is implied.
- **Formalization License**: Apache-2.0 (`Google DeepMind`).
