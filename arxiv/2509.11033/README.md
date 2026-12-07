# Choquet Integration with Submodular Function on Measurable Space with Sigma-Algebra Generating Chain

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Tetsuya Hattori, *Choquet integration with submodular function on measurable space with sigma-algebra generating chain* (`arXiv:2509.11033`).

## Source & Attribution

- **Title**: *Choquet integration with submodular function on measurable space with sigma-algebra generating chain*
- **Author(s)**: Tetsuya Hattori
- **Copyright**: Copyright © 2025 Tetsuya Hattori (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.11033 (`arXiv:2509.11033v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, proposition, theorem, corollary, remark, and explicit counterexample in `cmod24TMJt.tex` (`arXiv:2509.11033`) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.

All formalization declarations reside inside `namespace Papers.arxiv_2509_11033`, built on canonical shared carriers including `MeasureTheory.IsMonotoneCapacity`, `MeasureTheory.IsSubmodularCapacity`, `MeasureTheory.choquetIntegral`, `ProbabilityTheory.IsCoherentRiskMeasure`, `MeasureTheory.generateSetAlgebra`, `MeasureTheory.AddContent`, `MeasureTheory.Measure.rnDeriv`, and `StieltjesFunction`.

## Module Map

| Module | Paper Coverage | Main Declarations |
| --- | --- | --- |
| `Papers/arxiv_2509_11033/ChainAlgebra.lean` | Sections 1–2 (Eqs. `(sgcn)`–`(extremept)`, Def. 2.1, Lemma 2.5) | `IsGeneratingChain`, `generatingChains`, `insertSet`, `insertIncSeq`, `insertDecSeq`, `insertIncSeq_mem_generatingChains`, `insertDecSeq_mem_generatingChains`, `chainAlgebraRep_eq_generateSetAlgebra`, `chainAddContent`, `IsContinuousCapacity`, `extremalMeasure`, `localLowerCore`, `localUpperCore`, `monotoneClass_of_isSetAlgebra` |
| `Papers/arxiv_2509_11033/Representation.lean` | Section 2 (Lemma 2.4, Props. 2.2–2.3, Remark 2.6, Thm. 2.7, Cor. 2.8) | `chainPreMeasureReal_le_of_submodular`, `isUpperContinuous_and_isLowerContinuous_of_continuous`, `isContinuousCapacity_iff_upper_and_lower_of_submodular`, `isUpperContinuous_of_isLowerContinuous_of_submodular`, `exists_upperContinuous_not_lowerContinuous_submodular`, `submodular_tfae`, `supermodular_tfae` |
| `Papers/arxiv_2509_11033/Choquet.lean` | Section 3 (Thm. 3.1, Thm. 3.2, Cor. 3.3) | `tendsto_choquetIntegral_of_isChoquetIntegrable`, `choquetIntegral_eq_of_le`, `choquetIntegral_sum_indicator_of_chain`, `IsCapNull`, `TendstoCapAE`, `tendsto_choquetIntegral_of_monotone`, `dyadicSimpleApprox`, `choquetIntegral_eq_sSup_extremalMeasure`, `choquetRisk_coherent`, `isCoherentRiskMeasure_choquetRisk` |
| `Papers/arxiv_2509_11033/LawInvariant.lean` | Section 4 (Prop. 4.1, Thm. 4.2, Thm. 4.3, Prop. 4.4, Lemma 4.5, Prop. 4.6) | `min_measureReal_submodular`, `rnDerivReal`, `distFunc`, `rnDistFunc`, `uniformCapacity`, `uniformCapacity_properties`, `uniformCapacity_superlevel_rnDeriv`, `uniformCapacity_choquetIntegral_ge_sSup`, `AreComonotone`, `comonotone_choquetIntegral_eq`, `rightContInv`, `rightContInv_integral_add_eq`, `rightContInv_integral_sub_eq`, `uniformCapacity_eq_integral_rightContInv`, `uniformCapacity_choquetIntegral_eq_integral_mul` |
| `Papers/arxiv_2509_11033/LawInvariantKusuoka.lean` | Section 4 (Stieltjes measure `m`, Lemma 4.7, Prop. 4.8) | `kusuokaStieltjes`, `kusuokaMeasure`, `isProbabilityMeasure_kusuokaMeasure`, `kusuokaMeasure_real_Ioc`, `kusuokaMeasure_real_Ioo`, `kusuokaSpectralFunc`, `kusuoka_inv_integral_eq`, `kusuokaTailRisk`, `uniformCapacity_choquetIntegral_eq_kusuoka_integral` |
| `Papers/arxiv_2509_11033/Recursion.lean` | Section 5 (Prop. 5.1, Prop. 5.2, Cor. 5.3, Prop. 5.4, `m = 4` table example) | `extremalSup`, `recursion_converges`, `isContinuousCapacity_of_fintype`, `permChain`, `exists_permChain_eq`, `finiteRec`, `modular_of_trivial_pair`, `finiteRec_submodular_cases`, `finiteRec_card_three`, `finiteRec_card_invariant`, `ex4Cap₀`, `exists_fin4_finiteRec_one_ne_two` |
| `Papers/arxiv_2509_11033.lean` | Umbrella export | Re-exports all six modules above |

## Formalization Notes

Source: Tetsuya Hattori, *Choquet integration with submodular function on measurable space with sigma-algebra generating chain* (`arXiv:2509.11033`).
