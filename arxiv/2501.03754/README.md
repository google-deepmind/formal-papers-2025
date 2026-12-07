# Do Perfect Powers Repel Partition Numbers? (`arXiv:2501.03754v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Mircea Merca, Ken Ono, and Wei-Lun Tsai,
*Do perfect powers repel partition numbers?* (`arXiv:2501.03754v2`).

## Source & Attribution

- **Title**: Do perfect powers repel partition numbers?
- **Authors**: Mircea Merca, Ken Ono, and Wei-Lun Tsai
- **Copyright**: Copyright © 2025 Mircea Merca, Ken Ono, and Wei-Lun Tsai (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2501.03754v2> (`arXiv:2501.03754v2`, `math.CO`, `math.NT`,
  `2025-01-07`, updated `2025-01-08`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is,
  without warranties or representations of any kind (see Section 5 of CC BY 4.0,
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This directory (`Papers/arxiv_2501_03754/` and
  `README.md`) is an AI-generated Lean 4 formalization adapted from the source preprint,
  translating its definitions, theorems, examples, remarks, generating series identities, and open
  conjectures into Lean 4. No endorsement by or affiliation with the original authors or copyright
  holders is implied.

## Scope & Conditional Hypotheses

- **Upstream megatheorem dependency**: Theorem 1(1)–(2) and the worked example on $3 \le n \le 15$
  in `SunTheorem.lean` rely on the `PaperLib` megatheorem
  `PaperLib.Nat.bennett_siksek_prime_power_gap` (Bennett and Siksek, *Differences between perfect
  powers: prime power gaps*, Algebra & Number Theory **17**(10), 2023, Theorem 1) via
  `PaperLib.Int.exists_mem_bennettSiksekPowerValues_of_sq_add_prime_pow_eq_pow`. All other modules
  and declarations use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Open conjectures modeled as `Prop` predicates**: Zhi-Wei Sun's 2013 partition perfect-power and
  square conjectures (`Nat.Partition.SunPowerConjecture`, `Nat.Partition.SunSquareConjecture`,
  `Nat.Partition.SunPowerConjectureAt` in `PaperLib.Combinatorics.Partition.SunConjecture`) and
  Conjectures 1–4 of Merca, Ono, and Tsai are formalized as `Prop` predicates, with Theorem 1(2)
  taking `Nat.Partition.SunSquareConjecture` as an explicit hypothesis.
- **Historical background & empirical numerics**: In the Introduction (`main.tex` lines 267–293),
  Euler's pentagonal recurrence in the `(3k^2 + k)/2` convention is proved in `PartitionValues.lean`,
  while the classical survey formulas of Hardy–Ramanujan, Rademacher, and Ramanujan's congruences
  modulo `5`, `7`, and `11` are introductory context not re-proved in the paper. In the second
  section, the conjectured values of $M_k(d)$ and $N_d$ in Tables 2–4, the plots in Figures 1–2,
  the empirical least-squares fits $f_{50}(N; d)$, and the unnumbered open Problem are heuristic
  numerical observations or open-ended prompts conditional on open Conjecture 1 rather than proved
  theorems.

## Module Structure & Source Mapping

| Module | Compiled `main.tex` scope | Key Lean declarations (`namespace Papers.arxiv_2501_03754`) |
|:--- |:--- |:--- |
| [`PartitionValues.lean`](Papers/arxiv_2501_03754/PartitionValues.lean) | Introduction (`lines 269–272`), Proof of Theorem 1 finite check (`line 329`), partition values (`lines 368–380`) | `secondPentagonal`, `card_partition_eq_sum_secondPentagonal`, `smallPartitionArray`, `smallPartitionVal`, `smallPartitionVal_eq_card_partition`, `card_partition_small_table`, `lt_card_partition_of_mem_bennettSiksekPowerValues`, `card_partition_notMem_bennettSiksekPowerValues` |
| [`SunTheorem.lean`](Papers/arxiv_2501_03754/SunTheorem.lean) | Section *Sun's Conjecture*: set $S$, Theorem 1(1)–(2), Example, Remark (`lines 294–357`) | `IsSqAddSmallPrimePow`, `primePowerGapSet`, `three_le_of_mem_primePowerGapSet`, `card_partition_ne_pow_of_mem_primePowerGapSet`, `card_partition_ne_pow_of_sunSquareConjecture`, `primePowerGapSet_not_pow_and_sunSquareConjecture`, `missed_isSqAddSmallPrimePow_Icc_176`, `mem_primePowerGapSet_of_mem_Icc_three_fifteen`, `card_partition_ne_pow_of_mem_Icc_three_fifteen`, `filter_notMem_primePowerGapSet_Icc_two_twenty`, `not_exists_sq_add_prime_pow_mem_two_231_490` |
| [`PowerRepulsion.lean`](Papers/arxiv_2501_03754/PowerRepulsion.lean) | Section *Further Conjectures*: $\Delta_k(n)$, Table 1, Conjecture 1, $M_k(d)$, Conjecture 2 & Remark, Conjecture 3, $p_1(n)$, $\psi(n)$, $\Psi(q)$, $L(d)$ & multiplicities, Conjecture 4 (`lines 358–775`) | `nearestPowerDist`, `nearestPowerDist_le_card_partition_sub_one`, `nearestPowerDist_eq_card_partition_sub_one_of_two_mul_le_two_pow`, `nearestPowerDist_two_thirteen`, `nearestPowerDist_table_one`, `PowerRepulsionFinitenessConjecture`, `lastNearPowerIndex`, `lastNearPowerIndex_zero_eq_one_iff`, `PowerRepulsionGrowthConjecture`, `forall_lastNearPowerIndex_zero_eq_one_iff_sunPowerConjecture`, `isLittleO_lastNearPowerIndex_iff_tendsto`, `PowerRepulsionStabilizationConjecture`, `cumulativeUnitlessCount`, `cumulativeUnitlessCount_eq_card_partition_sub_one`, `cumulativeUnitlessSeries`, `hasSum_cumulativeUnitlessSeries`, `unitlessThresholdIndex`, `unitlessThresholdIndex_eq_sSup_card_partition_sub_one`, `setOf_unitlessThresholdIndex_eq`, `ncard_setOf_unitlessThresholdIndex_eq`, `unitlessThresholdIndex_small_table`, `unitlessThresholdIndex_le_lastNearPowerIndex`, `PowerRepulsionStabilizationToLConjecture` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --root Papers
```
