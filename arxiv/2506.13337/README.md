# Anti-Recurrence Sequences (`arXiv:2506.13337`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Robbert Fokkink and Gandhar Joshi, *Anti-recurrence sequences* (`arXiv:2506.13337v1`, submitted 2025-06-16; compiled TeX source `antirecurrence.tex` through `\end{document}` at line 1092).

## Source & Attribution

- **Title**: *Anti-recurrence sequences*
- **Author(s)**: Robbert Fokkink, Gandhar Joshi
- **Copyright**: Copyright © 2025 Robbert Fokkink, Gandhar Joshi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.13337 (`arXiv:2506.13337v1`); arXiv math.NT
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, lemmas, propositions, theorems, and figure-based DFAO characterizations in `antirecurrence.tex` are formalized inside `namespace Papers.arxiv_2506_13337` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatic pillars.

- **Open conjecture**: The general meta-conjecture (Conjectures 1 and 4) is represented as the `Prop` predicate `Papers.arxiv_2506_13337.ClergymansConjecture` and remains open in full generality, as in the paper. Its settled cases—anti-Fibonacci `![1, 1]`, anti-Pell `![1, 2]`, anti-Jacobsthal `![2, 1]`, 3-rusty `![1, 3]`, all anti-$k$-bonacci vectors (`k ≥ 2`), and all $A_1$-bounded linear forms (including anti-Horadam forms with `a₂ ≤ 2`)—are proved in full.
- **Discrepancies & repairs**: One strictness clause in Lemma 10 (`antirecurrence.tex:982–990`) does not hold in the stated generality (the non-strict inequality $\tau + t_{k-1} \le A_1$ holds and is all that Lemma 11 uses; we formalize counterexamples, a refutation, and the exact necessary-and-sufficient strictness condition). In Figure 5a (`A111.png`), two state output labels are swapped relative to the caption and anti-Tribonacci sequence; both the depicted and corrected DFAOs are formalized. See [Formalization Notes](#formalization-notes).
- **Indexing convention**: Following the paper's convention for automatic sequences, Lean sequence indices start at `0 : ℕ`: `antiRecSeq a n` denotes $A_{n+1}$, `nonAntiRecSeq a i` denotes $B_{i+1}$, and `BSubseq k B j n` denotes $B_{n+1}^{j+1}$ for `j : Fin k`.

## Module Map & Source Correspondence

- [Papers/arxiv_2506_13337.lean](Papers/arxiv_2506_13337/): Top-level umbrella re-exporting all five modules.
- [Defs.lean](Papers/arxiv_2506_13337/Defs.lean) (Equation (3), Lemma 2, Section 1 `mex`):
  - `trace`, `kappa`, `initTerm`, `AreComplementary`, `IsAntiRecurrence`, `BSubseq`.
  - `antiRecurrence_step_ge`, `antiRecurrence_step_eq_iff`, `antiRecurrence_step_eq_iff_union_interval`, `antiRecurrence_step_gt_of_not_consecutive`.
  - `mexPos`, `takeMexList` and their ordering/completeness API.
- [Construction.lean](Papers/arxiv_2506_13337/Construction.lean) (Lemma 3, Conjectures 1 and 4, Section 4 Definition 9 `IsA1Bounded`, Lemma 10):
  - `antiRecSeq`, `nonAntiRecSeq`, `isAntiRecurrence_antiRecSeq`, `antiRecSeq_unique`, `nonAntiRecSeq_of_lt`, `antiRecSeq_zero_eq`.
  - `ClergymansConjecture`, `IsA1Bounded`, `isA1Bounded_iff_initTerm`, `isA1Bounded_two_iff`.
  - `trace_add_choose_le_antiRecSeq_zero`, `trace_add_choose_lt_antiRecSeq_zero_iff`, `antiTribonacci_trace_add_choose_eq`, `antiJacobsthal_trace_add_choose_eq`, `not_trace_add_choose_lt_antiRecSeq_zero_of_ne_antiFibonacci`.
- [SmallForms.lean](Papers/arxiv_2506_13337/SmallForms.lean) (Equations (1), (2), (4), (5), Theorem 5, Theorem 6, Section 4 Figure 7):
  - Anti-Fibonacci `![1, 1]`: `antiFibonacci_eq`, `zaslavsky_antiFibonacci`, `antiFibonacci_bSubseq_zero_eq`, `antiFibonacci_bSubseq_one_eq`, `antiFibonacci_two_mul`, `antiFibonacci_two_mul_add_one`, `antiFibonacci_diff_pair`, `isAutomatic_antiFibonacci`.
  - Anti-Pell `![1, 2]`: `antiPellDFAO`, `antiPellB1DFAO`, `antiPellB2DFAO`, `antiPell_eq_dfao`, `antiPell_three_mul`, `antiPell_bSubseq_zero_eq`, `antiPell_bSubseq_one_eq`, `antiPell_bSubseq_zero_eq_dfao`, `antiPell_bSubseq_one_eq_dfao`, `antiPell_kimberling_bounds`, `isAutomatic_antiPell`, `isAutomatic_antiPell_bSubseq_zero`, `isAutomatic_antiPell_bSubseq_one`.
  - Anti-Jacobsthal `![2, 1]`: `antiJacobsthalDFAO`, `antiJacobsthal_eq_dfao`, `antiJacobsthal_three_mul`, `antiJacobsthal_not_three_dvd`, `antiJacobsthal_bSubseq_zero_eq`, `antiJacobsthal_bSubseq_one_eq`, `antiJacobsthal_kimberling_bounds`, `isAutomatic_antiJacobsthal`, `isAutomatic_antiJacobsthal_bSubseq_zero`, `isAutomatic_antiJacobsthal_bSubseq_one`.
  - 3-rusty `![1, 3]`: `rustyThreeDFAO`, `rustyThree_eq_dfao`, `rustyThree_four_mul`, `rustyThree_bSubseq_zero_eq`, `rustyThree_bSubseq_one_eq`, `isAutomatic_rustyThree`.
- [Antibonacci.lean](Papers/arxiv_2506_13337/Antibonacci.lean) (Section 3, Lemma 7, Equations (7), (9), (10), Theorem 8, Figures 5a, 5b, 6):
  - `antiBonacciVec`, `triNum`, `AntibonacciAlphabet`, `antibonacciInit`, `antibonacciMorphism`, `isProlongable_antibonacciMorphism`, `antibonacciSeq_unique_fixedPoint`, `antibonacci_eq_fixedPoint`, `nonAntiRecSeq_antiBonacciVec_eq`.
  - `antibonacci_mem_interval`, `antibonacciRem`, `antibonacci_rem_even`, `antibonacci_rem_odd`, `antibonacci_rem_rec_even`, `antibonacci_rem_rec_odd_le`, `antibonacci_rem_rec_odd_gt`, `antibonacci_mul_add_one_progression`, `isAutomatic_antibonacci`, `isAutomatic_antibonacci_clergyman`, `isAutomatic_antibonacci_diff_sub`.
  - Concrete figure DFAOs and verifications: `antiTribonacciDepictedDFAO`, `antiTribonacciCorrectedDFAO`, `antiTribonacciCorrectedDFAO_eq_diff`, `antiTribonacciDepictedDFAO_ne_at_two`, `antiTribonacciDepictedDFAO_ne_at_fourteen`, `antiTetrabonacciDFAO`, `antiTetrabonacciDFAO_eq_diff`, `antiPentabonacciDFAO`, `antiPentabonacciDFAO_eq_diff`.
- [A1Bounded.lean](Papers/arxiv_2506_13337/A1Bounded.lean) (Section 4, Lemma 11, Theorem 12, anti-Horadam corollary):
  - `A1BoundedAlphabet`, `card_a1BoundedAlphabet`, `a1BoundedInit`, `a1BoundedStep`, `a1BoundedMorphism`, `isProlongable_a1BoundedMorphism`, `le_fixedPoint_a1BoundedMorphism`, `a1Bounded_eq_fixedPoint`, `nonAntiRecSeq_eq_a1Bounded`.
  - `a1Bounded_mem_interval`, `a1Bounded_initial_block`, `a1Bounded_arithmetic_progression`, `a1Bounded_residue_range`.
  - `exists_dfao_card_le_of_isA1Bounded`, `isAutomatic_of_isA1Bounded`, `isAutomatic_shiftRightPad_of_isA1Bounded`, `isA1Bounded_antiHoradam_of_le_two`, `isAutomatic_antiHoradam_of_le_two`.

## Canonical Shared Carriers Used

The formalization builds directly on `TauCeti.DFAO` (`TauCeti.Computability.DFAO`), `TauCeti.IsAutomatic` (`TauCeti.Computability.AutomaticSequence`), MSD/LSD equivalence (`TauCeti.Computability.AutomaticSequence.ReadingDirection`), prolongable uniform morphisms `TauCeti.UniformMorphism` (`PaperLib.Computability.AutomaticSequence.UniformMorphism`), `TauCeti.periodDoubling` (`PaperLib.Computability.AutomaticSequence.PeriodDoubling`), and decimation/padding APIs (`PaperLib.Computability.AutomaticSequence.Decimation`).

## Formalization Notes

Statement discrepancies and formalization notes relative to Robbert Fokkink and Gandhar Joshi, *Anti-recurrence sequences* (`arXiv:2506.13337v1`, submitted 2025-06-16; compiled TeX source `antirecurrence.tex` ending at `\end{document}`, line 1092).

### 1. Strictness Condition in Lemma 10 (`antirecurrence.tex:982–990`)

- **Compiled statement**: Lemma 10 states $\tau + t_{k-1} \le A_1$, and asserts strict inequality whenever $A_1$ is not anti-Fibonacci (with the proof at line 989 stating strictness holds if $k > 2$ or some $a_j > 1$).
- **Discrepancy**: Subtracting yields
  $$A_1 - (\tau + t_{k-1}) = \sum_{j=1}^k (j - 1)(a_j - 1).$$
  Because the coefficient $j - 1$ vanishes at $j = 1$ (0-indexed `j.1 = 0`), equality $\tau + t_{k-1} = A_1$ holds whenever $a_2 = \dots = a_k = 1$, regardless of $k$ and $a_1$. In particular, equality holds for every anti-$k$-bonacci vector $(1, \dots, 1)$ with $k \ge 3$ (e.g., anti-Tribonacci `![1, 1, 1]`, where $3 + \binom{3}{2} = 6 = A_1$) and for `![2, 1]` (anti-Jacobsthal, where $3 + \binom{2}{2} = 4 = A_1$), both satisfying all standing hypotheses (`2 ≤ k`, `∀ j, 0 < a j`).
- **Sharp repair and downstream impact**: Strictness $\tau + t_{k-1} < A_1$ holds if and only if $a_j > 1$ for some index $j \ge 2$ (0-indexed `0 < j.1`). Only the non-strict inequality $\tau + t_{k-1} \le A_1$ is used in the proof of Lemma 11 (`antirecurrence.tex:1003, 1027`), so all downstream results (Lemma 11, Theorem 12) remain unaffected.
- **Lean declarations (`Construction.lean`, under standard Lean axioms)**:
  - Non-strict inequality: `Papers.arxiv_2506_13337.trace_add_choose_le_antiRecSeq_zero`
  - Sharp characterization: `Papers.arxiv_2506_13337.trace_add_choose_lt_antiRecSeq_zero_iff`
  - Counterexamples and refutation: `Papers.arxiv_2506_13337.antiTribonacci_trace_add_choose_eq`, `Papers.arxiv_2506_13337.antiJacobsthal_trace_add_choose_eq`, `Papers.arxiv_2506_13337.not_trace_add_choose_lt_antiRecSeq_zero_of_ne_antiFibonacci`

### 2. Swapped State Outputs in Figure 5a (`A111.png`, `antirecurrence.tex:718–731`)

- **Compiled diagram & caption**: Figure 5a (`A111.png`) depicts a 3-state 3-DFAO for $A_{n+1} - 10n - 5$ of the anti-Tribonacci sequence `![1, 1, 1]`, with caption noting that input $n = 14$ (`112` in base 3, corresponding to $A_{15} = 147$) produces output `2`.
- **Discrepancy**: In `A111.png`, the output labels on states `b` and `c` are swapped (`b/0` and `c/2` instead of `b/2` and `c/0`). Under the depicted transitions, `112` reaches state `b` and returns `0` rather than $147 - 10 \cdot 14 - 5 = 2$, and input `2` reaches state `b` and returns `0` rather than $27 - 10 \cdot 2 - 5 = 2$. Swapping the two output labels to `b/2, c/0` matches both the caption and `antibonacciMorphism 3` for all `n : ℕ`.
- **Lean declarations (`Antibonacci.lean`, under standard Lean axioms)**:
  - Depicted vs. actual mismatch: `Papers.arxiv_2506_13337.antiTribonacciDepictedDFAO`, `Papers.arxiv_2506_13337.antiTribonacciDepictedDFAO_ne_at_two`, `Papers.arxiv_2506_13337.antiTribonacciDepictedDFAO_ne_at_fourteen`
  - Corrected DFAO equivalence: `Papers.arxiv_2506_13337.antiTribonacciCorrectedDFAO`, `Papers.arxiv_2506_13337.antiTribonacciCorrectedDFAO_eq_diff`

### 3. Minor Notation and Indexing Notes

- **Missing factor $\tau$ in proof of Lemma 11 (`antirecurrence.tex:1009`)**: The text writes $A_{(j-1)\tau+1} = A_1 + (j-1)\kappa$, omitting the factor $\tau$ in the linear increment. The actual progression is $A_{(j-1)\tau+1} = A_1 + (j-1)\tau\kappa$ (as used in $A_{j\tau+1} \equiv A_1 \pmod{\kappa}$ on line 1025 and stated on line 1033), proved as `Papers.arxiv_2506_13337.a1Bounded_arithmetic_progression` in `A1Bounded.lean`.
- **Caption subscript in Figure 7 (`antirecurrence.tex:968`)**: The caption writes $A_n - 9n - 4$ instead of $A_{n+1} - 9n - 4$ (or $A_n - 9n + 5$); under the 0-indexed DFAO convention of `S13new.png`, input $n = 0$ outputs $3 = A_1 - 4$, corresponding to `Papers.arxiv_2506_13337.rustyThree_eq_dfao` in `SmallForms.lean`.
- **Expository index/coefficient typos**: Lines 206, 266, and 276 write $m$ for dimension $k$; line 526 writes $A_n = B_n^1 + B_n^2$ instead of $A_n = B_n^1 + 2 B_n^2$ (while the accompanying `Walnut` command at line 531 uses `s+2*t`); and line 931 prints $+i$ instead of $-i$ in the intermediate substitution rewrite before using $-i$ in line 935.
