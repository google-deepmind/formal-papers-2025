# Markov Kernels in Mathlib's Probability Library (`arXiv:2510.04070v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, characterizations, examples,
counterexamples, and theorems presented in Rémy Degenne, *"Markov kernels in Mathlib's
probability library"* (`arXiv:2510.04070v2`).

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *Markov kernels in Mathlib's probability library*
- **Author(s)**: Rémy Degenne
- **Copyright**: Copyright © 2026 Rémy Degenne (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.04070 (`arXiv:2510.04070v2`); arXiv cs.DL (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable mathematical definition, proposition, theorem, corollary, example, and
counterexample in `kernel.tex` (`arXiv:2510.04070v2`) is formalized
inside `namespace Papers.arxiv_2510_04070` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

All declarations are stated directly on canonical shared carriers (`ProbabilityTheory.Kernel`,
`MeasureTheory.Measure`, `ProbabilityTheory.condDistrib`, `ProbabilityTheory.condExpKernel`,
`ProbabilityTheory.posterior`, `ProbabilityTheory.Kernel.IndepFun`,
`ProbabilityTheory.Kernel.HasSubgaussianMGF`, `InformationTheory.klDiv`,
`InformationTheory.shannonEntropyReal`, `InformationTheory.csiszarFDiv`, and
`InformationTheory.renyiDiv`). In addition to surfacing the upstream `Mathlib` kernel theorems
discussed in the paper, the modules prove self-contained constructions and counterexamples
including:

- the Giry `σ`-algebra measurability equivalence (`measurable_toMeasure_iff`), the supremum
  characterization of finite kernels (`isFiniteKernel_iff_iSup_lt_top`), and a pointwise-finite
  composition counterexample (`exists_pointwise_finite_comp_not_finite`),
- the two-state weather Markov kernel (`weatherKernel`) and invariance of its stationary
  distribution `(2/3, 1/3)` (`weatherKernel_comp_weatherStationary`),
- the composition-product decomposition formula (`compProd_decomposition`) and the positive-index
  tail formulation `X 0 ⇝ Π i : Set.Ioi 0, X i` of the Ionescu–Tulcea theorem
  (`ionescu_tulcea_tail_exists_unique`),
- characterizations of countably generated and standard Borel spaces (`countablyGenerated_iff`,
  `standardBorelSpace_iff`), general-space Markov upgrading (`exists_markov_isCondKernel_ae_eq`)
  and a.e. uniqueness (`isCondKernel_ae_eq_of_isCondKernel`), reduction of kernel disintegration to
  `ℝ` via `embeddingReal` (`isCondKernel_of_map_embeddingReal`), conditional kernel CDFs
  (`isCondKernelCDF_iff`, `condKernelCDF_disintegrates_real`), existence of finite disintegrations
  without codomain nonemptiness (`kernel_isCondKernel_exists`, `finite_measure_isCondKernel_exists`),
  and the dominated kernel density corollary (`kernel_density_of_le`),
- point-mass Bayes' formula for countable parameter spaces (`posterior_singleton_of_countable`),
- the `{0, 1}`-valued property of Markov kernels commuting with `Kernel.copy`
  (`measure_mem_zero_or_one_of_parallelComp_copy`), the standard Borel converse
  (`exists_deterministic_of_parallelComp_copy`, `parallelComp_copy_iff_exists_deterministic`), and
  the fair-coin counterexample (`fairCoinKernel_parallelComp_copy_ne`,
  `fairCoinKernel_not_deterministic`),
- strict separation between weak `μ`-a.e. integrability and strong `(κ ∘ₘ μ)`-integrability
  (`exists_ae_integrable_not_integrable_comp`),
- conditional kernel Shannon entropy (`condKernelEntropyReal`), its coincidence with random-variable
  conditional entropy (`condEntropyRVReal_eq_condKernelEntropyReal`), and its chain rule
  (`condKernelEntropyReal_compProd`),
- integral conditional KL divergence (`condKernelKLDiv`), measurability of kernel KL divergence
  (`measurable_klDiv_kernel`), and equality with `klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η)` in the countable /
  countably generated setting (`klDiv_compProd_right_eq_condKernelKLDiv`),
- the general `IsDataProcessingDivergence` principle (`IsDataProcessingDivergence.comp_le_compProd`)
  and specializations to KL, Csiszár `f`-divergences (`csiszarFDiv_mul_log_eq_klDiv`,
  `isDataProcessingDivergence_csiszarFDiv`, `csiszarFDiv_compProd_right_eq_lintegral`,
  `csiszarFDiv_comp_le_lintegral`), and Rényi divergences, and
- an explicit `Bool` witness (`exists_renyiDiv_compProd_ne_lintegral`) showing that
  `renyiDiv (1 / 2) (μ ⊗ₘ κ) (μ ⊗ₘ η) ≠ ∫⁻ x, renyiDiv (1 / 2) (κ x) (η x) ∂μ`.

## Module Inventory

| Source section | Lean module | Contents |
|:--- |:--- |:--- |
| Section 2 (`sec:kernels`, `sub:composition`, `thm:ionescu-tulcea`) | [Kernels.lean](Papers/arxiv_2510_04070/Kernels.lean) | Kernel definition & Giry equivalence, weather Markov chain, kernel classes & pointwise-finite counterexample, compositions (`∘ₖ`, `∥ₖ`, `×ₖ`, `⊗ₖ`, `∘ₘ`, `⊗ₘ`), copy-discard & Markov categories, Ionescu–Tulcea theorem |
| Section 3 (`sec:disintegration`, `def:standardBorel`, `thm:disintegration`, `thm:radon-nikodym`, `thm:density`, `cor:density_rn`) | [Disintegration.lean](Papers/arxiv_2510_04070/Disintegration.lean) | Countably generated & standard Borel spaces, `IsCondKernel` (including general-space Markov upgrade & uniqueness), disintegration, kernel Radon–Nikodym and density theorems, `condDistrib`, `condExpKernel`, `posterior` and Bayes' theorem |
| Sections 4 & 5 (`sec:independence`, `def:independence`, `def:kernel-independence`, `sec:subGaussian`, `def:subGaussian_kernel`) | [IndependenceSubGaussian.lean](Papers/arxiv_2510_04070/IndependenceSubGaussian.lean) | Unconditional, conditional, and kernel independence, copy-commutation characterization (including standard Borel converse & fair-coin counterexample), `condDistrib` characterization, Hoeffding's inequality, kernel sub-Gaussianity, strong vs. weak integrability (with strict separation witness), `add_compProd` |
| Section 6 (`sec:info`) | [InformationTheory.lean](Papers/arxiv_2510_04070/InformationTheory.lean) | Conditional kernel Shannon entropy and chain rules, KL divergence chain rules & kernel measurability, `IsDataProcessingDivergence` (`conditioning increases divergence`), Csiszár `f`-divergence DPI & conditional equality, Rényi divergence formula and non-coincidence witness |
| Umbrella export | [arxiv-2510.04070.lean](Papers/arxiv_2510_04070/) | Re-exports all four paper modules |
