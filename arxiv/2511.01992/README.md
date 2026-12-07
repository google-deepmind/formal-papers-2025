# An Elementary Characterization of the Gauss--Kuzmin Measure in the Theory of Continued Fractions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Shreyas Singh, Zhuo Zhang, and AJ Hildebrand**, *"An Elementary Characterization of the Gauss--Kuzmin Measure in the Theory of Continued Fractions"*, `arXiv:2511.01992v1` (*Integers* 25 (2025), Paper No. A89, 32 pp.).

## Scope

- **Proved results**: Every mathematical definition, lemma, proposition, theorem, remark, analytical example, and proved asymptotic/combinatorial bound across Sections 1–7 of `arXiv:2511.01992v1` is formalized inside `namespace Papers.arxiv_2511_01992` on canonical `Mathlib` and `PaperLib` continued-fraction, measure-theoretic, and ergodic-theory carriers (`GenContFract.gaussMeasure`, `GenContFract.gaussMap`, `GenContFract.gaussKuzminProb`, `GenContFract.cfDigit`, `GenContFract.finEvalList`, `GenContFract.infEval`, `MeasureTheory.Measure`, `birkhoffAverage`).
- **Open conjectures and empirical tables**:
  - Open Conjectures 4, 5, and 6 are formalized as `Prop` definitions (`NontrivialSymmetryConjecture`, `ExceptionalDensityFourConjecture`, `ExceptionalLogGrowthFourConjecture`, `ExceptionalFourConjecture`, and `ExceptionalDensityConjecture`), together with unconditional proofs of `ExceptionalDensityConjecture ↔ NontrivialSymmetryConjecture`, polynomial decay $N^c \delta(N, 4) \to 0$ ($c < 3$) assuming Conjecture 5(ii), and the unconditional lower bounds $f(N, 4) \ge N - 3$ ($N \ge 4$), $\liminf_{N \to \infty} \log f(N, 4) / \log N \ge 1$, $f(N, n) \ge \binom{\lfloor N / 303 \rfloor}{\lfloor (n - 2) / 2 \rfloor}$, $f(N, n) \ge C N^{\lfloor (n - 2) / 2 \rfloor}$, $\liminf_{N \to \infty} \log f(N, n) / \log N \ge \lfloor (n - 2) / 2 \rfloor$, and $\alpha_n \ge \lfloor (n - 2) / 2 \rfloor$.
  - The empirical *Mathematica* counts in Tables 4–6 for $N \le 120$ are not exhaustively recomputed in the kernel beyond the exact boundary evaluations $f(N, n) = 0$ ($n \le 3$) and $f(4, 4) = 1$.
- **Formalization notes**: One minor off-by-one denominator slip in Equation (1.7) and Table 1 ($-\log_2(1 - 1/551)$ vs. $-\log_2(1 - 1/552)$ when rewriting $\log_2(1 + 1/551)$, and similarly $608$ vs. $609$ and $629$ vs. $630$) is documented with compiling disproofs for all six rows and repaired evaluations in `## Formalization Notes` and `GaussKuzmin.lean`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|---|---|---|
| Sections 1 & 2.1: Permutations, Finite Continued Fractions, Convergent Matrices | `Papers/arxiv_2511_01992/Defs.lean` | `permuteString`, `cfListVal`, `irrational_iff_existsUnique_infEvalInt`, `cfDigitMatrix`, `convergentMatrix`, `convergentMatrix_det_sub`, `convergentMatrix_reverse`, `isCoprime_convergentMatrix_col_one`, `cfListVal_eq_convergentMatrix_div` |
| Sections 1 & 2.2–2.3: Cylinder Sets, Gauss--Kuzmin Formula, Reversal Symmetry, Table 1 | `Papers/arxiv_2511_01992/GaussKuzmin.lean` | `cfCylinder`, `fundamentalInterval`, `gaussKuzminDigitProb`, `gaussKuzminProb`, `gaussKuzminProb_eq_abs_logb`, `gaussMeasure_cfCylinder_reverse`, `gaussKuzminProb_three_one_four_eq_neg_logb`, `gaussKuzminProb_three_one_four_ne_prod` |
| Section 1 (Propositions 1.1 & 1.2): Ergodic Asymptotic Block Frequencies | `Papers/arxiv_2511_01992/ErgodicFrequency.lean` | `cfBlockCount`, `ae_tendsto_cfBlockCount_div_gaussKuzminProb`, `ae_restrict_Ico_tendsto_cfDigit_block_freq`, `hasSum_gaussKuzminProb_of_length` |
| Section 1 (Theorem 1) & Section 3: Reversal Characterization of `gaussMeasure` | `Papers/arxiv_2511_01992/Characterization.lean` | `density_cfListVal_eq_div_one_add`, `subset_closure_cfListVal_of_infinite`, `eq_gaussMeasure_of_cfCylinder_reverse`, `eq_gaussMeasure_of_fundamentalInterval_reverse`, `eq_gaussMeasure_of_setIntegral` |
| Section 3 (Remark 3.2): Countable Test-String Refinement | `Papers/arxiv_2511_01992/TestStrings.lean` | `exists_test_strings_eq_gaussMeasure_of_infinite`, `exists_test_strings_eq_gaussMeasure_fundamentalInterval` |
| Section 1 (Theorem 2) & Section 4: Optimality for Bounded Lengths | `Papers/arxiv_2511_01992/Optimality.lean` | `cfCylinder_reverse_of_eq_gaussMeasure_length`, `fundamentalInterval_reverse_of_eq_gaussMeasure_length`, `exists_ne_gaussMeasure_with_reverse_symmetry` |
| Section 1 (Definition 1.4, Theorem 3(i)) & Sections 5.1–5.2: Characteristic Numbers & Length-3 Rigidity | `Papers/arxiv_2511_01992/NontrivialSymmetries.lean` | `HasNontrivialSymmetry`, `charNumber`, `gaussKuzminProb_eq_iff_charNumber_eq`, `charNumber_triple_ne_swap`, `not_hasNontrivialSymmetry_of_length_three` |
| Section 1 (Theorem 3(ii)) & Sections 5.3–5.4: Stable Strings & Symmetry Families | `Papers/arxiv_2511_01992/StableStrings.lean` | `IsStableString`, `stableFamily`, `exists_stableString_family`, `stableFamily_two_mul_getElem`, `augmentString`, `hasNontrivialSymmetry_augmentString`, `nontrivialSymmetryFamily`, `exists_nontrivialSymmetry_family` |
| Section 5.4 (Remark 5.8): Generalized $s$-Stable Strings & Duplicate-Free Families | `Papers/arxiv_2511_01992/GenStableStrings.lean` | `nodup_nontrivialSymmetryFamily_even`, `not_nodup_nontrivialSymmetryFamily_odd`, `nodup_erase_one_nontrivialSymmetryFamily_odd`, `IsGenStableString`, `genStableFamily`, `exists_genStableString_family`, `genAugmentString`, `hasNontrivialSymmetry_genAugmentString`, `exists_nodup_nontrivialSymmetry_family` |
| Sections 6 & 7: Distinct Permutation Counts $\nu(\mathbf{a})$, Densities $\delta(N, n)$, Sporadic Quadruples | `Papers/arxiv_2511_01992/PermutationCounts.lean` | `distinctPermProbCount`, `two_mul_distinctPermProbCount_le_factorial`, `two_mul_distinctPermProbCount_eq_factorial_iff`, `exceptionalPermRatio`, `exceptionalTupleCount`, `exceptionalTupleDensity`, `cubeNontrivialSymmetryCount`, `hasNontrivialSymmetry_sporadic_quadruple`, `sporadic_quadruple_not_mem_stable_families`, `exceptionalTupleCount_four_four` |
| Sections 1 & 6 (Conjectures 4, 5, 6): Asymptotic Conjectures, Equivalences, and Polynomial Decay | `Papers/arxiv_2511_01992/AsymptoticConjectures.lean` | `NontrivialSymmetryConjecture`, `ExceptionalDensityFourConjecture`, `ExceptionalLogGrowthFourConjecture`, `ExceptionalFourConjecture`, `ExceptionalDensityConjecture`, `tendsto_nodup_cube_proportion`, `exceptionalDensityConjecture_iff_nontrivialSymmetryConjecture`, `tendsto_rpow_mul_exceptionalTupleDensity_four_of_logGrowth` |
| Section 6: Unconditional Linear & Polynomial Growth Lower Bounds | `Papers/arxiv_2511_01992/GrowthBounds.lean` | `sub_three_le_exceptionalTupleCount_four`, `one_le_liminf_log_exceptionalTupleCount_four`, `choose_div_le_exceptionalTupleCount`, `exists_pow_le_exceptionalTupleCount`, `le_liminf_log_exceptionalTupleCount`, `le_exponent_of_tendsto_log_exceptionalTupleCount`, `le_exponent_of_tendsto_div_rpow_exceptionalTupleCount` |
| Paper Umbrella | `Papers/arxiv_2511_01992.lean` | Public re-export of all twelve modules |

## Formalization Notes

Source examined: Shreyas Singh, Zhuo Zhang, and AJ Hildebrand, *"An Elementary Characterization of the Gauss--Kuzmin Measure in the Theory of Continued Fractions"*, `arXiv:2511.01992v1` (`cf-uniqueness-final-revised2.tex`, published in *Integers* 25 (2025), Paper No. A89).

### 1. Off-by-one denominator in Equation (1.7) and Table 1 (`arXiv:2511.01992v1`, Section 1)

- **Source location**: `cf-uniqueness-final-revised2.tex`, Equation `\eqref{eq:example-P314}` (lines 368–371), the subsequent numerical reference at line 420, and all six rows of Table 1 (`\label{tab:table1}`, lines 508–520) in `arXiv:2511.01992v1`.
- **Note**: In Equation `\eqref{eq:example-P314}`, for $\mathbf{a} = (3, 1, 4)$ with fundamental interval $I(3, 1, 4) = (6/23, 5/19]$, the integral evaluation writes
  $$\log_2\!\left(\frac{1 + 5/19}{1 + 6/23}\right) = -\log_2\!\left(1 - \frac{1}{551}\right).$$
  Simplifying the argument gives
  $$\frac{24/19}{29/23} = \frac{552}{551} = 1 + \frac{1}{551} = \left(\frac{551}{552}\right)^{-1} = \left(1 - \frac{1}{552}\right)^{-1},$$
  so the negative base-$2$ logarithm form has denominator $552 = (5 + 19)(4 + 19)$ rather than $551$:
  $$P_{GK}((3, 1, 4)) = \log_2\!\left(1 + \frac{1}{551}\right) = -\log_2\!\left(1 - \frac{1}{552}\right).$$
  This matches the paper's own general formula in Lemma 2.5 (`\label{lem:gk-formulas}`, Equation `\eqref{eq:gk-formula}`), which for odd length $n = 3$ gives $|\log_2(1 - 1/((p + q)(q' + q)))| = -\log_2(1 - 1/552)$. The same inversion shift $1 + 1/m \mapsto (1 - 1/(m + 1))^{-1}$ affects the six entries of Table 1:
  - For $(1, 3, 4)$ and $(4, 3, 1)$: $(p + q)(q' + q) = 630$, so $P_{GK} = \log_2(1 + 1/629) = -\log_2(1 - 1/630)$ rather than $-\log_2(1 - 1/629)$.
  - For $(1, 4, 3)$ and $(3, 4, 1)$: $(p + q)(q' + q) = 609$, so $P_{GK} = \log_2(1 + 1/608) = -\log_2(1 - 1/609)$ rather than $-\log_2(1 - 1/608)$.
  - For $(3, 1, 4)$ and $(4, 1, 3)$: $(p + q)(q' + q) = 552$, so $P_{GK} = \log_2(1 + 1/551) = -\log_2(1 - 1/552)$ rather than $-\log_2(1 - 1/551)$.
  None of the paper's qualitative conclusions (order-dependence across permutations, reversal symmetry on the three pairs, or non-independence $P_{GK}((3, 1, 4)) \neq P_{GK}(3) P_{GK}(1) P_{GK}(4)$) are affected.
- **Lean counterexamples and amended theorems** (`Papers/arxiv_2511_01992/GaussKuzmin.lean`):
  - Disproofs of the printed $-\log_2(1 - 1/m)$ expressions:
    `Papers.arxiv_2511_01992.gaussKuzminProb_three_one_four_ne_paper_formula`,
    `Papers.arxiv_2511_01992.gaussKuzminProb_four_one_three_ne_paper_formula`,
    `Papers.arxiv_2511_01992.gaussKuzminProb_three_four_one_ne_paper_formula`,
    `Papers.arxiv_2511_01992.gaussKuzminProb_one_four_three_ne_paper_formula`,
    `Papers.arxiv_2511_01992.gaussKuzminProb_one_three_four_ne_paper_formula`,
    `Papers.arxiv_2511_01992.gaussKuzminProb_four_three_one_ne_paper_formula`.
  - Exact repaired evaluations:
    `Papers.arxiv_2511_01992.gaussKuzminProb_three_one_four`,
    `Papers.arxiv_2511_01992.gaussKuzminProb_three_one_four_eq_neg_logb`,
    `Papers.arxiv_2511_01992.gaussKuzminProb_four_one_three`,
    `Papers.arxiv_2511_01992.gaussKuzminProb_three_four_one`,
    `Papers.arxiv_2511_01992.gaussKuzminProb_one_four_three`,
    `Papers.arxiv_2511_01992.gaussKuzminProb_one_three_four`,
    `Papers.arxiv_2511_01992.gaussKuzminProb_four_three_one`.

## Source & Attribution

This Lean 4 formalization is an adapted work based on:

- **Authors**: Shreyas Singh, Zhuo Zhang, and AJ Hildebrand
- **Title**: *An Elementary Characterization of the Gauss--Kuzmin Measure in the Theory of Continued Fractions*
- **Source**: `arXiv:2511.01992v1` (<https://arxiv.org/abs/2511.01992>), published in *Integers* 25 (2025), Paper No. A89, 32 pp.
- **Copyright & License**: Copyright (c) 2025 the author(s), distributed under the Creative Commons Attribution 4.0 International License ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties (Section 5 of the CC BY 4.0 legal code).
- **Modifications**: Mathematical definitions, statements, examples, and proofs from `arXiv:2511.01992v1` have been translated and formalized in Lean 4; no endorsement by the original authors is implied.
