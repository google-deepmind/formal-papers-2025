# Indirect Coflow Scheduling (`arXiv:2511.12854`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Indirect Coflow Scheduling** by Alexander Lindermayr,
Kirk Pruhs, Andréa W. Richa, and Tegan Wilson (`arXiv:2511.12854`).

## Source & Attribution

- **Title**: *Indirect Coflow Scheduling*
- **Author(s)**: Alexander Lindermayr, Kirk Pruhs, Andréa W. Richa, Tegan Wilson
- **Copyright**: Copyright © 2025 Alexander Lindermayr, Kirk Pruhs, Andréa W. Richa, Tegan Wilson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.12854 (`arXiv:2511.12854`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all definitions, both main theorems, all seven lemmas of Sections 3 and 4,
and the makespan half of the Corollary of `arXiv:2511.12854` under standard Lean axioms with zero
`sorry`s. The average-completion-time half of the Corollary (`main.tex:494-497`) and its
supporting `⌈B⌉` lower-bound premise (`main.tex:492`) are false as stated and are formally
refuted via an explicit counterexample family (`CorollaryRefutation.lean`). The formalization
proves the mathematical approximation guarantees for the explicitly defined routing algorithms
`greedyRouting` and `indirectIntegralRouting`; polynomial-time Turing-machine runtime bounds
(`main.tex:395, 459`) are outside the formal model.

## Formalization Notes

1. **Average-completion-time half of Corollary 1 (`main.tex:492-497`, `arXiv:2511.12854`)**:
   At `main.tex:492-497`, the preprint asserts that `⌈B⌉` is a lower bound on both optimal makespan
   and optimal average completion time, and deduces from Theorem 2 that the VLB algorithm attains
   an `O(log n)`-approximation for both objectives. While the makespan half holds unconditionally
   for zero-diagonal nonzero nonnegative demand matrices (`corollary_makespan_approx`), the
   average-completion-time half does not hold. On `n = 2 * q^2 + 2` nodes (`q ≥ 2`), setting
   `D(0, 1) = q` and `D(2j, 2j + 1) = 1` for `1 ≤ j ≤ q^2` (`counterexampleDemand q`) gives a
   zero-diagonal integer matrix with `maxRowColSum D = q` and `totalDemand D = q^2 + q`. A direct
   integral matching schedule (`counterexampleOptRouting`) finishes all `q^2` unit pairs at step `1`
   and `(0, 1)` over steps `1, …, q`, achieving `avgCompletionTime < 3/2 < 2` regardless of `q`
   (refuting `⌈B⌉ ≤ OPT_avg` via `Papers.arxiv_2511_12854.refute_ceil_B_avg_lower_bound`, with
   concrete non-vacuity witness `Papers.arxiv_2511_12854.witness_refutation_instance` having
   `n = 34`, `B = 4`, `totalDemand = 20`, `avgCompletionTime < 2`). By contrast, every
   uniform integral schedule for `uniformDemand n q` requires makespan `T = Ω(q)`
   (`uniform_mid_B_lower`), so every feasible Valiant Load Balancing uniform schedule
   `(T, M, f_unif)` for `uniformDemand n (maxRowColSum D)` has average completion time
   `≥ T + 1 = Ω(√n)` (`vlb_reduction`), exceeding `C * log₂ n * OPT_avg` for every constant `C`
   (`Papers.arxiv_2511_12854.refute_corollary_avg_completion_vlb`). For the concrete unified
   Theorem-2 VLB algorithm `indirectIntegralRouting`, the Phase-1 paths for the `q^2 - 1` folded
   unit pairs never visit their destination `2j + 1` whenever the intermediate node `w` satisfies
   `foldIdx w ≠ 2j + 1` (`mrPath_not_visit`), so even the early-arrival objective
   `avgEarlyCompletionTime` is `≥ q / 2 = Ω(√n)`
   (`Papers.arxiv_2511_12854.refute_corollary_avg_completion_alg`, under both `avgCompletionTime`
   and `avgEarlyCompletionTime`). No downstream results depend on this part of Corollary 1.

2. **Piecewise bound vs. maximum expression in Theorem 2 (`main.tex:465-475`, `arXiv:2511.12854`)**:
   Theorem 2 displays the three-regime piecewise bound (`main.tex:465-469`) and summarizes the
   lower bound as `Ω(max{log n, B log n / log B, B})` (`main.tex:474`). Because `B log₂ n / log₂ B`
   diverges as `B → 1⁺`, the formalization defines the exact three-regime function
   `worstCaseBound n B` (`log₂ n` for `B < 2`, `B * log₂ n / log₂ B` for `2 ≤ B ≤ n`, and `B` for
   `n < B`) and proves `worstCaseBound_eq_max_of_two_le` showing that `worstCaseBound n B` equals
   `max (log₂ n) (max (B * log₂ n / log₂ B) B)` identically for all `2 ≤ n` and `2 ≤ B`.

3. **Removal of divisibility and integrality simplifications**:
   - In Section 3, the informal proof rescales rational demands to integers (`main.tex:793`). In
     `DualFitting.lean`, we prove both the literal integer-demand bound
     `dual_obj_sum_ge_half_of_int` and a shifted bound `dual_obj_sum_ge_half_shifted` for
     arbitrary nonnegative real demands, combined with the exact `- (3/2) * ∑ D_off` slack in
     `sender_bound_le_four_mul_opt` / `receiver_bound_le_four_mul_opt` to yield Theorem 1
     (`thm_main1`) for all nonnegative real demand matrices (including nonzero diagonal entries).
   - In Section 4, the informal upper bounds assume `n` is a power of `2` or `B`-th power
     (`main.tex:997, 1054`). `MixedRadixConfig.lean` and `MixedRadixRouting.lean` remove these
     restrictions for all `2 ≤ n` and `0 < B` using involutive node folding onto `M = r * b^k`
     (`M ≤ n < 2 * M`) and a top mixed-radix digit of radix `r = n / b^k`.

## Module & Theorem Map

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2511_12854.*`) | Module |
|---|---|---|
| Section 2 model (lines 654–729) | `TimePath`, `StepMatching`, `ConnectionSchedule`, `IsFeasibleRouting`, `IsDirect`, `IsIntegral`, `avgCompletionTime`, `avgEarlyCompletionTime` | `Defs.lean` |
| Section 3 LPs & Eq. (1) (lines 750–873) | `IsSenderPrimalFeasible`, `IsSenderDualFeasible`, `weak_duality_sender`, `weak_duality_receiver`, `sender_bound_le_four_mul_opt`, `receiver_bound_le_four_mul_opt` | `DualFitting.lean` |
| Lemma `lemma:dual-obj` (lines 887–889) | `dual_obj_sum_ge_half_shifted`, `dual_obj_sum_ge_half_of_int` | `DualFitting.lean` |
| Lemma `lem:dual-feasible` (lines 933–937) | `dual_feasible_sender`, `dual_feasible_receiver` | `DualFitting.lean` |
| **Theorem 1** `thm:main1` (lines 395–399) | `greedyRouting`, `maximal_direct_schedule_sixteen_approx`, `thm_main1` | `GreedyAlg.lean` |
| Lemma S4.1 (lines 973–976, `B > n`) | `uniform_large_B_lower`, `uniform_large_B_upper` | `IntegralLower.lean`, `VlbAndRoundRobin.lean` |
| Lemma S4.2 `lem:indirect-small-B` (lines 991–994, `B < 2`) | `uniform_small_B_lower`, `uniform_small_B_upper` | `IntegralLower.lean`, `MixedRadixRouting.lean` |
| Lemma S4.3 (lines 1048–1050, `2 ≤ B ≤ n` upper) | `uniform_mid_B_upper` | `MixedRadixRouting.lean` |
| Lemma S4.4 (lines 1103–1107, `2 ≤ B ≤ n` lower) | `uniform_mid_B_lower` | `IntegralLower.lean` |
| Lemma S4.5 (lines 1243–1247, VLB reduction) | `vlbRouting`, `vlb_reduction` | `VlbAndRoundRobin.lean` |
| **Theorem 2** `thm:main2` (lines 458–475) | `worstCaseBound`, `indirectIntegralRouting`, `thm_main2_upper`, `thm_main2_lower`, `thm_main2` | `MainResults.lean` |
| **Corollary** — makespan (lines 494–497) | `corollary_makespan_approx` | `MainResults.lean` |
| **Corollary** — avg completion time (lines 492–497, refuted) | `refute_ceil_B_avg_lower_bound`, `refute_corollary_avg_completion_vlb`, `refute_corollary_avg_completion_alg` | `CorollaryRefutation.lean` |
| Non-vacuity witnesses | `witness_thm_main1`, `witness_thm_main2`, `witness_corollary_makespan_approx`, `witness_refutation_instance` | `CorollaryRefutation.lean` |
