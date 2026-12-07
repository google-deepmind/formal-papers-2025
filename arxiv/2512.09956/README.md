# The Two-Step Property and the Mathematics of Musical Scale Size

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Two-Step Property and the Mathematics of Musical Scale Size*
- **Author(s)**: Emily Clader, Vanessa Jelmyer
- **Copyright**: Copyright © 2025 Emily Clader, Vanessa Jelmyer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.09956 (`arXiv:2512.09956v2`); arXiv math.HO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization establishes in Lean 4 (under standard Lean axioms: `propext`, `Classical.choice`, and `Quot.sound`, with zero `sorry`s and zero external axioms) the complete characterization of Pythagorean musical scales with the $2$-step property proved in `arXiv:2512.09956v2`:

> **Main Theorem (`Papers.arxiv_2512_09956.twoStepProperty_iff_isSemiconvergentDen`)**: For every integer $n \ge 2$, the $n$-note Pythagorean scale $P_n$ has the $2$-step property if and only if $n$ is the denominator of a semi-convergent of $\log_2(3)$.

All mathematical definitions, intermediate propositions, block decompositions, remarks, and concrete musical scale examples in `2StepProperty.tex` are formalized:

- **Pythagorean scales and the $k$-step property** (Sections 1 & 2.2): the rational pitch ratios $3^b / 2^a$, unique octave-normalizing exponents $\lfloor b \log_2(3) \rfloor$ for $b \ge 1$, the $n$-note scale $P_n \subset [1, 2]$, ascending sorted scales, consecutive step ratios, the $k$-step and $2$-step properties, evenly-spaced scales $2^{j/n}$, and failure of the $1$-step property for $n \ge 2$.
- **Continued fraction of $\log_2(3)$** (Section 2.1): irrationality of $\log_2(3)$, certified initial partial quotients $[1; 1, 1, 2, 2, 3, \dots]$, convergents $a_i / b_i$, semi-convergents $(a_{i-1} + k a_i)/(b_{i-1} + k b_i)$, and convergent step sizes $I_i = 3^{b_{i-1}}/2^{a_{i-1}}$ and $J_i = 3^{b_{i-1}-b_i}/2^{a_{i-1}-a_i}$.
- **Convergent block decomposition** (Section 2.2, Theorem 4): proof that for every $i \ge 2$, $P_{b_i}$ has the $2$-step property and decomposes into $b_{i-1}$ blocks—Type A ($k_i$ or $k_i - 1$ steps of $I_i$ followed by $J_i$) for odd $i$, and Type B ($J_i^{-1}$ followed by $k_i$ or $k_i - 1$ steps of $I_i^{-1}$) for even $i$—separated by the notes of $P_{b_{i-1}}$ (`clader_convergent_theorem`).
- **Note deletion and complete classification** (Sections 3 & 4, Proposition 6 & Theorem 1): proof that deleting $k b_{i-1}$ notes from $P_{b_i}$ ($i \ge 2$, $0 \le k \le k_i - 1$) merges runs of $k$ deleted notes into $I_i^k J_i$ (Type A) or $J_i^{-1} I_i^{-k}$ (Type B), whereas partial deletion for $b_i - k b_{i-1} < n < b_i - (k - 1) b_{i-1}$ produces three distinct step ratios, completing the equivalence with semi-convergent denominators.

## Module Guide

- `Papers/arxiv_2512_09956.lean`: top-level module re-exporting all formalization components.
- `Papers/arxiv_2512_09956/Scale.lean`: irrationality of $\log_2(3)$, Pythagorean notes, unique octave exponents, sorted scales $P_n$, successive step ratios, `HasKStepProperty` / `HasTwoStepProperty`, evenly-spaced scales (`evenlySpacedScale_eq_rpow`), and the $1$-step analysis (`hasOneStepProperty_one`, `not_hasOneStepProperty_of_two_le`).
- `Papers/arxiv_2512_09956/LogTwoThree.lean`: continued fraction partial quotients, convergents (`initial_convergents`), semi-convergent denominators (via `Real.IsSemiconvergentDen` in `PaperLib.NumberTheory.DiophantineApproximation.BestApproximation.Semiconvergents`), step sizes $I_i, J_i$, logarithmic span identity, and the $i = 1$ boundary witness.
- `Papers/arxiv_2512_09956/ConvergentBlocks.lean`: step-sequence reconstruction of $P_{b_i}$, next-note bounds for Remark 5 (`convergent_nextNote_bounds`), exact step-ratio characterization, $2$-step property for $i \ge 2$, and scale filtering under note deletion.
- `Papers/arxiv_2512_09956/BlockDecomposition.lean`: explicit $b_{i-1}$-block decomposition (`convergent_block_decomposition`, `convergent_block_decomposition_one`, `clader_convergent_theorem`) into Type A and Type B blocks bounded by the notes of $P_{b_{i-1}}$.
- `Papers/arxiv_2512_09956/DeletionAndMain.lean`: step ratios and $2$-step property under full block-prefix deletion (`deletion_step_values`, `deletion_hasTwoStepProperty`), three-step obstruction for intermediate scale sizes (`intermediate_not_hasTwoStepProperty`), and the main equivalence (`twoStepProperty_iff_isSemiconvergentDen`).
- `Papers/arxiv_2512_09956/Examples.lean`: concrete musical scale examples ($P_5, P_6, P_7, P_{12}, P_{17}, P_{29}, P_{41}$) and explicit step-ratio formulas from Section 1 (Remark 3) and Section 2.2.

## Key Declarations

| Declaration | Module | Mathematical Role |
| :--- | :--- | :--- |
| `pythagoreanNote`, `pythagoreanScaleFinset`, `pythagoreanScale` | `Scale` | Pitch ratios $3^b / 2^a$, set $P_n$, and ascending scale |
| `HasKStepProperty`, `HasTwoStepProperty` | `Scale` | $k$-step and $2$-step properties of $P_n$ |
| `evenlySpacedScale_eq_rpow`, `not_hasOneStepProperty_of_two_le` | `Scale` | Evenly-spaced $2^{j/n}$ scales and failure of $1$-step for $n \ge 2$ |
| `log2Three`, `convNum`, `convDen`, `cfDigit`, `stepI`, `stepJ` | `LogTwoThree` | Continued fraction invariants and step ratios $I_i, J_i$ |
| `not_hasTwoStepProperty_one`, `hasOneStepProperty_one` | `LogTwoThree` / `Scale` | Boundary witness: $P_1 = \{1, 2\}$ has $1$ step ratio, not $2$ |
| `convergent_step_values`, `convergent_hasTwoStepProperty`, `convergent_nextNote_bounds` | `ConvergentBlocks` | Step sizes, $2$-step property of $P_{b_i}$ ($i \ge 2$), and Remark 5 bounds |
| `convergent_block_decomposition`, `clader_convergent_theorem` | `BlockDecomposition` | Type A/B decomposition of $P_{b_i}$ into $b_{i-1}$ blocks bounded by $P_{b_{i-1}}$ |
| `deletion_step_values`, `deletion_hasTwoStepProperty` | `DeletionAndMain` | Step sizes and $2$-step property of $P_{b_i - k b_{i-1}}$ |
| `intermediate_not_hasTwoStepProperty` | `DeletionAndMain` | Three distinct step ratios for intermediate scale sizes |
| `twoStepProperty_iff_isSemiconvergentDen` | `DeletionAndMain` | Main theorem characterizing $2$-step Pythagorean scales for $n \ge 2$ |
| `hasTwoStepProperty_small_examples`, `pythagoreanScale_five_six_stepRatios`, `stepRatios_twelve_and_seven` | `Examples` | Concrete musical scale examples ($P_5, P_6, P_7, P_{12}, P_{17}, P_{29}, P_{41}$) |

## Formalization Notes

The following minor boundary-index and typographical discrepancies in `arXiv:2512.09956v2` (`2StepProperty.tex`) are resolved directly in the Lean formalization:

1. **Boundary case $i = 1$ in Theorem 4 (`2StepProperty.tex:186`) and Proposition 6 (`2StepProperty.tex:427`), and $n = 1$ for the $1$-step property (`2StepProperty.tex:60,178`)**: Both Theorem 4 and Proposition 6 are stated for all integers $i \ge 1$ (with $0 \le k \le k_i - 1$), and Sections 1 and 2.2 state that no Pythagorean scale has the $1$-step property. Since $\log_2(3) = [1; 1, 1, 2, 2, 3, \dots]$, at $i = 1$ we have $k_1 = 1$, $b_1 = 1$, and $k = 0$, giving $P_1 = \{1, 2\}$, which has a single step ratio $2 / 1 = 2$: it satisfies `HasKStepProperty 1 1` (`Papers.arxiv_2512_09956.hasOneStepProperty_one`) and fails `HasTwoStepProperty 1` (`Papers.arxiv_2512_09956.not_hasTwoStepProperty_one`). For all $n \ge 2$, the $1$-step property fails (`Papers.arxiv_2512_09956.not_hasOneStepProperty_of_two_le`), and for all $i \ge 2$, both convergent and deletion results hold (`convergent_hasTwoStepProperty`, `clader_convergent_theorem`, `deletion_hasTwoStepProperty`; see also `convergent_block_decomposition_one` and `convergent_block_decomposition_of_one_le` for the single-block decomposition at $i = 1$).
2. **Third semi-convergent at $i = 2$ (`2StepProperty.tex:151`)**: When listing the semi-convergents for $i = 2$ ($0 \le k \le k_3 = 2$), line 151 prints $\frac{a_1 + 2 a_2}{b_1 + 2 b_2} = \frac{3}{2}$, whereas $a_1 = 2, b_1 = 1, a_2 = 3, b_2 = 2$ give $\frac{8}{5} = \frac{a_3}{b_3}$ (as printed on line 153), verified by `initial_convNum_convDen`, `initial_convergents`, and `Real.semiconvergent_partialQuotient`.
3. **First step ratio of $P_6$ (`2StepProperty.tex:175`)**: Line 175 prints the first distinct consecutive ratio of $P_6$ as $\frac{3^2}{2^0}$ ($= 9$) instead of $\frac{3^2}{2^3}$ ($= 9/8$); `Papers.arxiv_2512_09956.pythagoreanScale_five_six_stepRatios` verifies the exact sorted list $P_6$ and its step ratios $[3^2/2^3, 3^2/2^3, 3^{-3}/2^{-5}, 3^2/2^3, 3^2/2^3, 3^{-5}/2^{-8}]$.
4. **Expository slips in proof text (`2StepProperty.tex:100, 454, 579`)**: Line 100 writes $k_0, \dots, k_i$ positive for general finite continued fractions (which holds for $\log_2(3) > 1$, `initial_cfDigits`); line 454 refers to $k b_{i-1}$ steps of size $J_i$ where there are $b_{i-1}$ steps of size $J_i$ (or $J_i^{-1}$) and $k b_{i-1}$ deleted notes; and line 579 writes subscripts $I_n, J_n$ in place of $I_i, J_i$ (`intermediate_not_hasTwoStepProperty`).
