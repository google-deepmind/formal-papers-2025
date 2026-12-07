# Linear Search with Probabilistic Detection and Variable Speeds (`arXiv:2505.09429`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Linear Search with Probabilistic Detection and Variable Speeds* by Jared
Coleman and Oscar Morales-Ponce (`arXiv:2505.09429`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Linear Search with Probabilistic Detection and Variable Speeds*
- **Author(s)**: Jared Coleman, Oscar Morales-Ponce
- **Copyright**: Copyright © 2025 Jared Coleman, Oscar Morales-Ponce (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.09429 (`arXiv:2505.09429v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

All four theorems, all three algorithms, and the Section 5.1 fast-versus-slow comparison from
`main.tex` are formalized under standard Lean axioms (the empirical
numerical optimization plots in Figures 2–4 of Section 5.2 are outside the scope of formal proof):

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2505_09429.*`) | Summary |
| :--- | :--- | :--- |
| Algorithm 1 (`\label{alg:fast}`, L89–99) | `fastScheduleGen`, `fastSchedule`, `fastExpansionRatio` | Fast-only alternating geometric search at speed `1` with expansion ratio `2 / (2 - p)` |
| Theorem 1 (L102–155) | `fastSchedule_expectedCompetitiveRatio_le`, `fastSchedule_competitiveRatio_sSup`, `fastScheduleGen_competitiveRatio_sSup`, `fastScheduleGen_not_summable_of_ge`, `fastCR_le_fastGenCR`, `fastCR_one` | Expected competitive ratio `8 / p + p / (2 - p)` over all targets `1 ≤ |y|`, optimality of `a = 2 / (2 - p)`, divergence for `a * (1 - p) ≥ 1`, and specialization `fastCR 1 = 9` |
| Algorithm 2 (`\label{alg:slow}`, L163–175) | `slowScheduleGen`, `slowSchedule`, `slowExpansionRatio`, `slowAlgorithmTrajectory` | Slow-only search moving at speed `1` over explored intervals and speed `v` over new territory |
| Theorem 2 (L177–226) | `slowSchedule_expectedCompetitiveRatio_le`, `slowSchedule_competitiveRatio_sSup`, `slowAlgorithmTrajectory_hasCompetitiveRatio`, `slowCR_le_slowGenCR`, `slowCR_one` | Competitive ratio `3 + 2 * √(2 + 2 / v) + 2 / v` over all targets `1 ≤ |y|`, optimality of `a = 1 + √(2v^2 / (v(1 + v)))`, and specialization `slowCR 1 = 9` |
| Theorem 3 (L228–303) | `slow_lower_bound`, `slow_optimal_competitiveRatio`, `slow_lower_bound_schedule` | Matching lower bound `3 + 2 * √(2 + 2 / v) + 2 / v` for every continuous-time `VariableSpeedTrajectory v` (`0 < v ≤ 1`) and every unbounded `SearchSchedule`, establishing `IsLeast` optimality of Algorithm 2 |
| Section 5.1 (`\label{eq:fast_slow}`, L312–324) | `fast_slow_paper_threshold_counterexample`, `fastCR_lt_slowCR_iff`, `fastOrSlowSchedule_competitiveRatio_sSup` | Counterexample to the printed threshold (`main.tex:320`), exact repaired threshold `fastSlowThreshold p`, and combined fast-or-slow algorithm achieving `min (fastCR p) (slowCR v)` |
| Algorithm 3 (`\label{alg:hybrid}`, L332–349) | `hybridSchedule`, `hybridSchedule_zero_eq_slow`, `hybridCR_at_zero` | Hybrid slow-exploration with fast scout-ahead ratio `b`, reducing identically to Algorithm 2 at `b = 0` |
| Theorem 4 (L352–436) | `hybridSchedule_expectedCompetitiveRatio_le`, `hybridSchedule_competitiveRatio_sSup`, `hybrid_round1_exceeds_asymptotic_cr` | Exact expected competitive ratio `max (hybridCR1 a b v) (hybridCR2 a b v p)` over all targets `a < |y|` (all rounds `i + 2` with `i ≥ 0`), plus a concrete round-1 boundary witness on `1 ≤ |y|` |

## Formalization Notes

1. **Fast-versus-slow comparison (`main.tex:317-323`, `arXiv:2505.09429`)**:
   In Section 5.1, line 319 reverses the inequality relative to `CR_Fast < CR_Slow` (line 318),
   line 320 prints the threshold `2p / (8 - p(1 - p)^2 - 2√(p(8 + p^2(2 - p))))` (which solves
   `3 + 2√(2 + 2/v) + 2/v = 8/p + p(2 - p)` rather than `8/p + p / (2 - p)`), and line 323 writes
   `max {CR_Fast, CR_Slow}` where `min {CR_Fast, CR_Slow}` is intended.
   - `Papers.arxiv_2505_09429.fast_slow_paper_threshold_counterexample` proves that at `p = 1/2`
     and `v = 27/100`, `fastCR (1/2) < slowCR (27/100)` holds while
     `¬ (27/100 < paperFastSlowThreshold (1/2))`.
   - `Papers.arxiv_2505_09429.fastCR_lt_slowCR_iff` proves the sharp repaired equivalence
     `fastCR p < slowCR v ↔ v < p * (2 - p) / (8 - 5 * p + p^2 - (4 - p) * √(p * (2 - p)))` for
     all `p ∈ (0, 1)` and `v > 0`, and `Papers.arxiv_2505_09429.fastOrSlowSchedule_competitiveRatio_sSup`
     proves that selecting Algorithm 1 under this threshold and Algorithm 2 otherwise achieves
     expected competitive ratio `min (fastCR p) (slowCR v)`.

2. **Target-distance domain in Theorem 4 (`main.tex:352-436`, `arXiv:2505.09429`)**:
   The proof of Theorem 4 (`main.tex:367`) analyzes targets `d ∈ (a^i, a^(i+2)]` for rounds
   `i ≥ 0`, which covers every target satisfying `a < |y|` (as well as all negative targets
   `y < -1` and the asymptotic regime `|y| → ∞`). Over `a < |y|`,
   `Papers.arxiv_2505_09429.hybridSchedule_competitiveRatio_sSup` proves that the supremum of the
   expected competitive ratio of Algorithm 3 equals `max (hybridCR1 a b v) (hybridCR2 a b v p)`
   for all `a > 1`, `b ∈ [0, 1]`, `v ∈ (0, 1]`, and `p ∈ [0, 1]`. On the unrestricted unit-distance
   domain `1 ≤ |y|`, however, a positive target `y ∈ [1, a]` is detected in round `1` without any
   preceding positive scout-ahead round and can exceed `max (hybridCR1 a b v) (hybridCR2 a b v p)`:
   `Papers.arxiv_2505_09429.hybrid_round1_exceeds_asymptotic_cr` proves that at `a = 3`,
   `b = 1/2`, `v = 1/2`, `p = 4/5`, and `y = 1`, the expected competitive ratio equals `113 / 9`,
   strictly greater than `max (hybridCR1 3 (1/2) (1/2)) (hybridCR2 3 (1/2) (1/2) (4/5)) = 58 / 5`.

3. **Model generality for Theorem 3 (`main.tex:228-303`)**:
   In `Papers.arxiv_2505_09429.Defs`, `Papers.arxiv_2505_09429.TrajectoryCost`, and
   `Papers.arxiv_2505_09429.SlowLowerBound`, an arbitrary deterministic search strategy for `p = 0`
   is modeled by `VariableSpeedTrajectory v`, consisting of any measurable velocity `vel : ℝ → ℝ`
   with `|vel t| ≤ 1` everywhere and `|vel t| ≤ v` on any measurable detecting time set
   `slowTimes ⊆ [0, ∞)` (with no assumptions on turning structure, monotonicity, or contiguity of
   the explored set). The proof establishes the physical time-cost law via Lebesgue differentiation
   (`LocallyIntegrable.ae_hasDerivAt_integral`), the 1D Jacobian bound
   (`MeasureTheory.addHaar_image_le_lintegral_abs_det_fderiv`), and 1D Hausdorff measure
   (`MeasureTheory.hausdorffMeasure_real`), then extracts alternating zero-crossing phases on the
   left/right frontiers and closes the lower bound via a prefix-maximum sum lemma and quadratic
   ratio descent.

## Modules

- [Papers/arxiv_2505_09429.lean](Papers/arxiv_2505_09429/): umbrella module re-exporting the
  formalization.
- [Defs.lean](Papers/arxiv_2505_09429/Defs.lean): `SearchLeg`, `SearchSchedule`, probabilistic detection semantics, and
  `VariableSpeedTrajectory`.
- [FastOnly.lean](Papers/arxiv_2505_09429/FastOnly.lean): Algorithm 1 and Theorem 1.
- [SlowOnly.lean](Papers/arxiv_2505_09429/SlowOnly.lean): Algorithm 2, Theorem 2, and `scheduleToTrajectory`.
- [TrajectoryCost.lean](Papers/arxiv_2505_09429/TrajectoryCost.lean): physical time-cost law and exploration frontiers for
  continuous-time trajectories.
- [SlowLowerBound.lean](Papers/arxiv_2505_09429/SlowLowerBound.lean): alternating phase extraction, prefix-maximum sum
  lemma, quadratic ratio descent, and Theorem 3.
- [FastOrSlow.lean](Papers/arxiv_2505_09429/FastOrSlow.lean): Section 5.1 fast-versus-slow comparison, counterexample,
  repaired threshold, and combined fast-or-slow schedule.
- [Hybrid.lean](Papers/arxiv_2505_09429/Hybrid.lean): Section 5.2 Algorithm 3 (Hybrid Approach), Theorem 4, and round-1
  boundary witness.
