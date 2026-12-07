# Experimenting with Permutation Wordle

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Aurora Hiveley, *"Experimenting with Permutation Wordle"* (`main.tex`, `arXiv:2506.23452` v1).

## Formalization Notes

The following statements in the compiled source `main.tex` (`arXiv:2506.23452` v1) require correction under the standing hypotheses of the paper. None of the paper's proved theorems depend on these items.

1. **Conjecture 4.2 (`main.tex:231–233`, `arXiv:2506.23452` v1)** — *Strict inequality fails for the all-leftward cyclic shift strategy.*
   - **Source statement**: For all strategy lengths `n ≥ 4` and all deranged strategies `S ≠ CS`, `[x³] f_{CS}(x) > [x³] f_S(x)`.
   - **Disproof (`Papers.arxiv_2506_23452.not_bestCubicConjecture`)**: Let `allCyclicShiftLeft n` be the all-leftward cyclic shifting strategy (whose `k`-th component is `(finRotate k)⁻¹` for every `1 ≤ k ≤ n`, introduced in Section 2 at `main.tex:121`). It is cyclic (hence deranged), differs from `cyclicShift n` for every `n ≥ 3`, and satisfies `(allCyclicShiftLeft n).genPoly = (cyclicShift n).genPoly` for all `n` by index-reversal conjugation (`Papers.arxiv_2506_23452.genPoly_allCyclicShiftLeft`). In particular, at `n = 4` both strategies have cubic coefficient `11`.
   - **Formalization**: Excluding both `cyclicShift n` and `allCyclicShiftLeft n` yields the symmetry-corrected conjecture `Papers.arxiv_2506_23452.BestCubicConjectureUpToReversal`. Because `allCyclicShiftLeft n` is not inductive for `n ≥ 4`, Theorems 4.3, 4.8, 4.9, and 4.11 are unaffected.

2. **Section 3.1 prose before Proposition 3.1 (`main.tex:144`, `arXiv:2506.23452` v1)** — *Inverted fraction `(n - 1) / n`.*
   - **Source text**: States that the average number of correct indices after one guess for a strategy component of length `n` is `(n - 1) / n`.
   - **Disproof and true value (`Papers.arxiv_2506_23452.avg_card_correctSet_two_ne_sub_one_div`, `Papers.arxiv_2506_23452.avg_card_correctSet_two_eq_of_top`)**: Proposition 3.1 (`main.tex:147`) and Equation (1) (`main.tex:154`) immediately state and prove the correct average `n / (n - 1)`, which is never equal to `(n - 1) / n` for `n ≥ 2`.

3. **Section 3.1 prose and Table 1 caption (`main.tex:175, 182`, `arXiv:2506.23452` v1)** — *Non-cyclic derangement `[2, 1, 4, 3]` described as a cycle.*
   - **Source text**: Refers to `S[4] = [2, 1, 4, 3]` as "the cycle `[2,1,4,3]`" and captions Table 1 as "two cyclic `S[n]`".
   - **Witness (`Papers.arxiv_2506_23452.doubleSwap_not_isCycle`)**: The permutation `[2, 1, 4, 3] = (1 2)(3 4)` is a derangement (`Papers.arxiv_2506_23452.isDeranged_ofTop_doubleSwap`) consisting of two disjoint 2-cycles and is not a single cycle.

## Source & Attribution

- **Title**: *Experimenting with Permutation Wordle*
- **Author(s)**: Aurora Hiveley
- **Copyright**: Copyright © 2025 Aurora Hiveley (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.23452 (`arXiv:2506.23452v2` v1); *Journal of Integer Sequences*, Vol. 29 (2026), Article 26.1.7
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Source Notes

- **Formalized content**: All mathematical definitions, propositions, lemmas, and theorems in `main.tex` are proved unconditionally inside `namespace Papers.arxiv_2506_23452`, together with the Section 2 cyclic-termination theorem (`Strategy.IsCyclic.exists_winsIn`) and double-swap infinite-loop counterexample (`not_exists_winsIn_doubleSwap`), the Section 3.1 OEIS A284843 sequence (`1 ≤ n ≤ 8`) and Table 1 (`n = 4`) distributions, the Section 4.1 inductive round-2 remarks, Equations (1) and (2), the `3 ≤ n ≤ 8` cubic coefficients `1, 7, 51, 263, 1100, 4093`, and Table 2 (`n = 4, 5`) evaluations for `CS` and `CSL`.
- **Conjecture 4.2 and formalization notes**: Conjecture 4.2 (`main.tex:231–233`), as literally stated with strict inequality `[x³] f_{CS}(x) > [x³] f_S(x)` over all deranged strategies `S ≠ CS`, is disproved unconditionally in `Papers.arxiv_2506_23452.not_bestCubicConjecture` using the all-leftward cyclic shift `allCyclicShiftLeft n` (whose generating polynomial equals `f_{CS}(x)` by index reversal, `genPoly_allCyclicShiftLeft`); the symmetry-corrected conjecture excluding both `CS` and `allCyclicShiftLeft` is stated as `BestCubicConjectureUpToReversal`. Two minor Section 3.1 slips (`main.tex:144` and `main.tex:175, 182`) are also witnessed and logged in `## Formalization Notes`. None of the paper's proved theorems depend on these items.
- **Unformalized empirical computations**: Exhaustive Maple searches reported in Sections 3 and 4.2 over all cyclic strategies up to `n = 7`, deranged strategies up to `n = 5`, and inductive strategies up to `n = 8` are experimental remarks rather than proved theorems and are not formalized.

## Module & Theorem Map

| Source section / label | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2, Section 3.1 | `Papers.arxiv_2506_23452.Defs` | `correctPositions`, `incorrectPositions`, `Strategy`, `Strategy.IsDeranged`, `Strategy.IsCyclic`, `Strategy.IsInductive`, `cyclicShift`, `cyclicShiftLeft`, `Strategy.ofTop`, `Strategy.step`, `Strategy.guess` |
| Section 2, Section 3.1 Proposition 3.1, Equation (1), OEIS A284843, Table 1 | `Papers.arxiv_2506_23452.Basic` | `Strategy.IsCyclic.exists_winsIn`, `not_exists_winsIn_doubleSwap`, `card_derangements_apply_eq`, `sum_card_correctSet_two_eq_mul_numDerangements_of_top`, `sum_card_correctSet_two_rat_eq_of_top`, `avg_card_correctSet_two_eq_of_top`, `avg_card_correctSet_two_ne_sub_one_div`, `sum_card_correctSet_two_range`, `doubleSwap_not_isCycle`, `table1_cyclicShift_fin4`, `table1_doubleSwap_fin4` |
| Section 4, Section 4.1 Theorem 4.1 | `Papers.arxiv_2506_23452.Defs`, `Papers.arxiv_2506_23452.Basic` | `Strategy.WinsIn`, `Strategy.winningCount`, `Strategy.genPoly`, `eulerianNumber_one_eq_sum_choose`, `coeff_one_genPoly`, `coeff_two_genPoly`, `winsIn_two_iff_cyclicShift_of_not_mem_derangements`, `winsIn_two_inv_top` |
| Section 4.2 `n = 3` case, Theorem 4.6, `ρ = 2` subset characterization | `Papers.arxiv_2506_23452.Defs`, `Papers.arxiv_2506_23452.Basic` | `Strategy.FirstHitAt`, `Strategy.firstHitWinCount`, `cyclePred`, `firstHitWinCount_two_eq_card_legal`, `isCyclic_fin_three_iff`, `coeff_three_genPoly_fin_three`, `firstHitWinCount_three_eq_one`, `exists_inductive_ne_cyclicShift_and_cyclicShiftLeft` |
| Section 4.2 Theorem 4.7, Lemma 4.5, Theorem 4.4 | `Papers.arxiv_2506_23452.RhoOne` | `firstHitWinCount_two_cyclicShift_of_three_le`, `firstHitWinCount_two_cyclicShift`, `card_derangements_winsIn_three_cyclicShift`, `firstHitWinCount_one_eq_sum`, `firstHitWinCount_one_eq`, `firstHitWinCount_one_rat_eq` |
| Section 4.2 Conjecture 4.2, Theorem 4.3, Theorem 4.8 | `Papers.arxiv_2506_23452.CubicBest` | `firstHitWinCount_two_lt_cyclicShift`, `firstHitWinCount_two_lt_two_pow_sub`, `allCyclicShiftLeft`, `genPoly_allCyclicShiftLeft`, `BestCubicConjecture`, `not_bestCubicConjecture`, `BestCubicConjectureUpToReversal`, `coeff_three_genPoly_lt_cyclicShift`, `exists_inductive_ne_cyclicShift` |
| Section 4.3 Theorem 4.10, Theorem 4.11, Theorem 4.9, Equation (2), Table 2 | `Papers.arxiv_2506_23452.CubicWorst` | `firstHitWinCount_two_cyclicShiftLeft_of_three_le`, `firstHitWinCount_two_cyclicShiftLeft`, `firstHitWinCount_two_cyclicShiftLeft_lt`, `coeff_three_genPoly_cyclicShiftLeft_lt`, `coeff_three_genPoly_cyclicShiftLeft_eq`, `coeff_three_genPoly_cyclicShiftLeft_rat_eq`, `coeff_three_genPoly_cyclicShiftLeft_range`, `exists_inductive_ne_cyclicShiftLeft`, `table2_cs_csl_fin4_fin5` |

Reusable enumerations of independent sets of finite path and cycle graphs in terms of Fibonacci (`Nat.fib`) and Lucas (`Nat.lucas`) numbers are provided in `PaperLib.Combinatorics.SimpleGraph.CycleIndep`.
