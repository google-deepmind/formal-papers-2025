# Complete Weight Distribution of a Family of Irreducible Cyclic Codes of Dimension Two

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Complete Weight Distribution of a Family of Irreducible Cyclic Codes of Dimension Two*
- **Author(s)**: Gerardo Vega, Félix Hernández
- **Copyright**: Copyright © 2026 Gerardo Vega, Félix Hernández (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.11349 (`arXiv:2506.11349v1`); DOI: https://doi.org/10.1109/tit.2025.3639204; IEEE Transactions on Information Theory (Rank #113)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This directory formalizes every compiled definition, proposition, theorem, remark, and worked example of Gerardo Vega and Félix Hernández, *"The Complete Weight Distribution of a Family of Irreducible Cyclic Codes of Dimension Two"* (`arXiv:2506.11349`, `GVegaIEEE25.tex`), **completely under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms and no `sorry`s.

General coding-theoretic infrastructure for symbol multiplicities, homogeneous and indexed complete weight enumerators, and linear-code systematic authentication codes is factored into the shared library module `PaperLib.InformationTheory.Coding.CompleteWeight`. All paper-specific results live inside `namespace Papers.arxiv_2506_11349` across ten leaf modules re-exported by `Papers.arxiv_2506_11349`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `PaperLib.InformationTheory.Coding.CompleteWeight` | Symbol counts (`CodingTheory.wordSymbolCount`), homogeneous and indexed complete weight enumerators (`Set.completeWeightEnumerator`, `Set.indexedCompleteWeightEnumerator`), mutual recovery, and systematic Cartesian authentication codes (`CodingTheory.linearCodeAuthRule`, `impersonationProb`, `substitutionProb`, Simmons' bound, Ding–Helleseth–Kløve–Wang Theorem 5). |
| `Papers.arxiv_2506_11349.IrreducibleCyclicCode` | Quadratic extension setup (`finrank_eq_two`, `isPrimitiveRoot_alpha`), cyclotomic classes (`cyclotomicClass`), trace codes (`traceCodeword`, `irreducibleCyclicCode`, `isCyclicCode_irreducibleCyclicCode`), and divisors of $x^{q+1}-c$ (Definition 2, Proposition 1). |
| `Papers.arxiv_2506_11349.CyclicCodeWeightAndMultiplicity` | Hamming weight distributions of all dimension-$\le 2$ irreducible cyclic codes $\mathcal{C}_N$ (Theorem 1) and symbol-multiplicity bounds $\mathrm{Occ}(h, \mathbf{c}_{q-1}(a)) \in \{0, 1, 2\}$ (Remark 2). |
| `Papers.arxiv_2506_11349.NormFactorization` | Index sets $R, I, R_0, I_0, R_1, I_1$, quadratic irreducibility criteria, auxiliary polynomials `deltaOdd`, `etaPoly`, `muPoly`, and complete factorization of $x^{q+1} - c$ into monic irreducibles (Theorem 2). |
| `Papers.arxiv_2506_11349.ExampleOne` | Explicit factorizations of $x^{q+1} - c$ for all $c \in \mathbb{F}_q^*$ over $\mathbb{F}_8$, $\mathbb{F}_9$, and $\mathbb{F}_{11}$ (Example 1). |
| `Papers.arxiv_2506_11349.ShiftFolding` | Right circular shift powers `(TauCeti.cyclicShiftEquiv R k ^ j)`, concatenation (`vecConcat`, `vecSelfConcat`), folding (`vecFold`), repetition (`vecRepeat`), orbit-sum folding (Remark 3), divisor shift-folding (Proposition 3), and numeric verifications (Example 3). |
| `Papers.arxiv_2506_11349.CodewordCompleteWeight` | Primitive-element ordering (`alphaOrderIdx`), vectors $W, W_0, W_1$ (`weightVecEven`, `weightVecOddZero`, `weightVecOddOne`), shift index `twoTraceShiftIdx`, and codeword complete weights in $\mathcal{C}_{q-1}$ (Proposition 2). |
| `Papers.arxiv_2506_11349.CompleteWeightDistribution` | Indexed and homogeneous complete weight enumerators for $\mathcal{C}_{q-1}$ (Theorem 3) and for $\mathcal{C}_N$ when $N \mid (q - 1)$ (Theorem 4). |
| `Papers.arxiv_2506_11349.Authentication` | Systematic authentication codes built from $\mathcal{C}_N$ and $\mathcal{C}_{q-1}$ (`irreducibleCyclicAuthRule`), proving $P_I = 1/q$, $P_S = 2/(q + 1)$, optimality for odd $q$, and almost-optimality for even $q$ (Theorem 6). |
| `Papers.arxiv_2506_11349.ConcreteFieldsAndVectors` | Explicit $\mathbb{F}_{16}$ construction, quadratic extensions $E_8/\mathbb{F}_8$, $E_9/\mathbb{F}_9$, $E_{11}/\mathbb{F}_{11}$, $E_{16}/\mathbb{F}_{16}$, Example 2 codeword weights, and Example 3(A) shift-folding over $\mathbb{F}_{16}$. |
| `Papers.arxiv_2506_11349.ExampleEnumerators` | Explicit complete weight enumerators for Examples 4 and 5, Section VII optimality for $\mathcal{C}_4/\mathbb{F}_9$ ($P_S = 2/10$), and joint non-vacuous domain witnesses (`joint_domain_witnesses`). |

## Source Correspondence

| Paper Item (`GVegaIEEE25.tex`) | Primary Lean Declaration(s) |
|:--- |:--- |
| Section II (`\label{secdos}`, L84–95) | `cyclotomicClass`, `CodingTheory.wordSymbolCount`, `TauCeti.cyclicShiftEquiv`, `cyclicShift_inline_examples` |
| Definition 1 (`\label{defcero}`, L102–126) | `alphaOrderIdx`, `CodingTheory.indexedCompleteWeight`, `CodingTheory.completeWeightMonomial`, `Set.nonzeroCompleteWeights`, `Set.indexedCompleteWeightDist`, `Set.indexedCompleteWeightEnumerator` |
| Remark 1 (`\label{remuno}`, L128–140) | `CodingTheory.wordSymbolCount_zero_eq_card_sub_hammingNorm`, `Set.completeWeightEnumerator`, `Set.aeval_evalToIndexedVar_completeWeightEnumerator`, `Set.homogenizeAt_indexedCompleteWeightEnumerator` |
| Definition 2 (`\label{defuno}`, L144–156) | `traceCodeword`, `irreducibleCyclicCode`, `isCyclicCode_irreducibleCyclicCode` |
| Theorem 1 (`\label{teoseis}`, L162–175) | `weightDistribution_irreducibleCyclicCode_of_gcd_eq_one`, `weightDistribution_irreducibleCyclicCode_of_two_le_gcd`, `weightDistribution_irreducibleCyclicCode_of_gcd_eq_succ` |
| Proposition 1 (`\label{prouno}`, L181–199) | `X_pow_succ_sub_C_eq_prod_cyclotomicClass`, `quadratic_sub_dvd_X_pow_succ_sub_C_iff`, `quadratic_add_dvd_X_pow_succ_sub_C_iff`, `linear_sub_dvd_X_pow_succ_sub_C_iff`, `linear_add_dvd_X_pow_succ_sub_C_iff`, `monic_irreducible_dvd_X_pow_succ_sub_C_dichotomy` |
| Remark 2 (`\label{remtres}`, L201–227) | `ncard_units_mem_cyclotomicClass`, `wordSymbolCount_traceCodeword_eq`, `wordSymbolCount_traceCodeword_le_two`, `exists_wordSymbolCount_traceCodeword_eq_two` |
| Section IV-A (`R, I, R_0, I_0, R_1, I_1`, L235–255) | `evenRedSet`, `evenIrredSet`, `oddRedSetZero`, `oddIrredSetZero`, `oddRedSetOne`, `oddIrredSetOne`, `irreducible_quad_even_iff`, `irreducible_quad_odd_zero_iff`, `irreducible_quad_odd_one_iff` |
| Theorem 2 (`\label{MiClas1}`, L276–315) | `deltaOdd`, `etaPoly`, `muPoly`, `factorization_X_pow_card_add_one_add_alpha_pow_even`, `irreducible_factors_even`, `factorization_X_pow_card_add_one_sub_alpha_pow_odd`, `irreducible_factors_odd` |
| Example 1 (`\label{ejuno}`, L317–387) | `example1A_factorization_*`, `example1A_factors_irreducible`, `example1B_*`, `example1C_*` |
| Section V-A (`W, W_0, W_1, s`, L395–425) | `weightVecEven`, `twoTraceShiftIdx`, `weightVecOddZero`, `weightVecOddOne`, `indexedCompleteWeight_traceCodeword_one_even`, `indexedCompleteWeight_traceCodeword_zero_odd`, `indexedCompleteWeight_traceCodeword_one_odd` |
| Example 2 (`\label{ejdos}`, L426–447) | `weightVecEven_F8`, `twoTraceShiftIdx_F9`, `weightVecOddZero_F9`, `weightVecOddOne_F9`, `twoTraceShiftIdx_F11`, `weightVecOddZero_F11`, `weightVecOddOne_F11`, `example2A_codeword_weight`, `example2B_codeword_weight`, `example2C_codeword_weight` |
| Proposition 2 (`\label{prodos}`, `\label{pr2eq1}`–`\label{pr2eq3}`, L453–491) | `indexedCompleteWeight_traceCodeword_even_of_mem_cyclotomicClass`, `indexedCompleteWeight_traceCodeword_odd_even_of_mem_cyclotomicClass`, `indexedCompleteWeight_traceCodeword_odd_odd_of_mem_cyclotomicClass` |
| Section V-C & Remark 3 (`\label{remrel}`, L494–521) | `vecConcat`, `vecSelfConcat`, `vecFold`, `vecRepeat`, `sum_cyclicShiftEquiv_pow_mul_eq_vecRepeat_vecFold`, `vecRepeat_trans`, `vecFold_vecRepeat_example_q13` |
| Proposition 3 (`\label{prorel}`, `\label{rm3eq1}`–`\label{rm3eq3}`, L525–570) | `sum_cyclicShiftEquiv_pow_add_mul_eq_vecRepeat_vecFold`, `sum_cyclicShiftEquiv_pow_div_two_vecRepeat_eq`, `sum_cyclicShiftEquiv_pow_odd_vecRepeat_add_eq` |
| Example 3 (`\label{ejtres}`, L572–628) | `shift_fold_example_q16`, `example3A_F16_shift_fold`, `shift_fold_example_q9`, `shift_fold_example_q11` |
| Theorem 3 (`\label{teodos}`, L634–649) | `weightDistribution_irreducibleCyclicCode_sub_one`, `indexedCompleteWeightEnumerator_irreducibleCyclicCode_sub_one_even`, `indexedCompleteWeightEnumerator_irreducibleCyclicCode_sub_one_odd`, `completeWeightEnumerator_irreducibleCyclicCode_sub_one_even`, `completeWeightEnumerator_irreducibleCyclicCode_sub_one_odd` |
| Example 4 (`\label{ejcuatro}`, L651–680) | `example4A_F8_completeWeightEnumerator`, `example4B_F9_completeWeightEnumerator`, `example4C_F11_completeWeightEnumerator` |
| Theorem 4 (`\label{teotres}`, `\label{teo3eq1}`–`\label{teo3eq3}`, L686–794) | `irreducibleCyclicCode_dvd_params`, `indexedCompleteWeightEnumerator_irreducibleCyclicCode_even`, `indexedCompleteWeightEnumerator_irreducibleCyclicCode_odd_even`, `indexedCompleteWeightEnumerator_irreducibleCyclicCode_odd_odd`, `theorem_four_completeWeightDistribution`, `completeWeightEnumerator_irreducibleCyclicCode_{even,odd_even,odd_odd}` |
| Example 5 (`\label{ejcinco}`, L796–859) | `example5A_F16_completeWeightEnumerator`, `example5B_F9_completeWeightEnumerator`, `example5C_F11_completeWeightEnumerator` |
| Definition 3 & Theorem 5 (`\label{defultima}`, L865–883) | `CodingTheory.linearCodeAuthRule`, `irreducibleCyclicAuthRule`, `impersonationProb_irreducibleCyclicCode`, `substitutionProb_irreducibleCyclicCode_eq_max`, `one_sub_hammingMinDist_div_le_substitutionProb_irreducibleCyclicCode` |
| Theorem 6 (`\label{teoocho}`, L887–903) | `substitutionProb_irreducibleCyclicCode_sub_one`, `isOptimalLinearAuthCode_irreducibleCyclicCode_sub_one_of_odd`, `isAlmostOptimalLinearAuthCode_irreducibleCyclicCode_sub_one_of_even`, `auth_code_irreducibleCyclicCode_sub_one` |
| Section VII (`\label{conclusiones}`, L912) | `section7_F9_N4_auth_optimal`, `joint_domain_witnesses` |

### Source Presentation Notes

- All mathematical theorems, formulas, and numerical examples in `GVegaIEEE25.tex` hold exactly as verified in Lean.
- Two benign typesetting typos appear in the surrounding prose of `GVegaIEEE25.tex`:
  1. The Section V-A heading (line 395) and Section VII prose (line 908) refer to the three weight vectors as `$W, W_1, W_2$`, whereas their definitions and all theorem statements denote them `$W, W_0, W_1$`.
  2. In Examples 5(A) (line 803) and 5(C) (line 844), the fourth shifted vector label is printed as `\sigma^3(...)` instead of `\sigma^4(...)`, although the explicit 5-tuples `(4, 4, 0, 4, 4)` and `(3, 0, 2, 4, 2)` and the resulting complete weight enumerators are exact.

## Verification

From a clean repository state, check the formalization and dependency hygiene with:

```bash
lake build PaperLib.InformationTheory.Coding.CompleteWeight
lake exe runLinter --no-build PaperLib.InformationTheory.Coding.CompleteWeight
lake exe module-system 'Papers.arxiv_2506_11349' PaperLib.InformationTheory.Coding.CompleteWeight
lake exe axioms --module 'Papers.arxiv_2506_11349'
lake exe axioms --module PaperLib.InformationTheory.Coding.CompleteWeight
```
