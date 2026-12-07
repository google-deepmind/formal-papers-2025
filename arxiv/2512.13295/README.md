# Reversible and Reversible-Complement Double Cyclic Codes over $\mathbb{F}_4 + v\mathbb{F}_4$ and its Application to DNA Codes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the compiled definitions, propositions, lemmas, theorems, examples, and lookup tables of Divya Acharya, Prasanna Poojary, and Vadiraja Bhatta G. R, *Reversible and Reversible-Complement Double Cyclic Codes over $\mathbb{F}_4 + v\mathbb{F}_4$ and its Application to DNA Codes* (`arXiv:2512.13295v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Reversible and Reversible-Complement Double Cyclic Codes over F4+vF4 and its Application to DNA Codes*
- **Author(s)**: Divya Acharya, Prasanna Poojary, Vadiraja Bhatta G. R
- **Copyright**: Copyright © 2025 Divya Acharya, Prasanna Poojary, Vadiraja Bhatta G. R (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.13295 (`arXiv:2512.13295v1`); arXiv math.RA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Scope

- All definitions, intermediate lemmas, lookup tables, examples, and main theorems across Sections 2–6 of `arXiv:2512.13295v1` are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- General algebraic theory of double cyclic codes over semirings, commutative rings, and characteristic-two fields (simultaneous shifts, polynomial-pair quotient modules, generator-pair bases and dimensions, coordinate reversal, and the characteristic-two reversibility criterion) is reused from `PaperLib/InformationTheory/Coding/DoubleCyclic.lean`, DNA nucleotide/word symmetries and GC content from `PaperLib/InformationTheory/Coding/DNACode/Basic.lean`, semilocal and Frobenius ring characterizations from `PaperLib/RingTheory/Semilocal/Basic.lean` and `PaperLib/RingTheory/QuasiFrobenius/GeneratingCharacter.lean`, and weight polynomials from `TauCeti/InformationTheory/Coding/Weight/Enumerator.lean`, instantiated to $\mathbb{F}_4$ and $\mathbb{F}_4 + v\mathbb{F}_4$ inside `Papers.arxiv_2512_13295`.

## Section-to-Module Mapping

| Paper Section | Compiled Source Items | Lean Module | Key Declarations |
| :--- | :--- | :--- | :--- |
| Section 2 | $\mathbb{F}_4$, $\mathcal{R} = \mathbb{F}_4 + v\mathbb{F}_4$ ($v^2 = v$), units/non-units, non-chain semilocal Frobenius structure, cyclic codes, Hamming distance, Gray map, reciprocal polynomial | [`Papers/arxiv_2512_13295/Preliminaries.lean`](Papers/arxiv_2512_13295/Preliminaries.lean) | `F4`, `F4v`, `vElem`, `grayEquiv`, `isUnit_iff_mem_f4vUnitSet`, `not_isChain_ideal_f4v`, `isSemilocalRing_f4v`, `isFrobeniusRing_f4v`, `isMaximal_iff_eq_span_vElem_or_add_one`, `isSymmetricFrobeniusFunctional_f4vFrobeniusForm`, `isCyclicCode_f4v_iff_exists_ideal` |
| Section 3 | $\mathbb{F}_4$-double cyclic codes, polynomial-pair quotient $\mathcal{A}_{m,n}$, generator-pair structure, minimal generating set, reversal, reversibility criterion | [`Papers/arxiv_2512_13295/F4DoubleCyclic.lean`](Papers/arxiv_2512_13295/F4DoubleCyclic.lean) | `F4DoubleLinearCode`, `IsF4DoubleCyclicCode`, `f4DoubleCodewordPolyEquiv`, `exists_generators_of_isF4DoubleCyclicCode`, `f4DoubleCyclicCodeOfPolys_span_and_card`, `minimal_generating_set_f4DoubleCyclic`, `isF4DoubleCyclicCode_f4ReverseDoubleCode`, `isReversibleF4DoubleCode_iff`, `isReversibleF4DoubleCode_zero_iff` |
| Section 4 | $\mathcal{R}$-double cyclic codes, six-polynomial generator presentation, orthogonal idempotent decomposition $\mathfrak{C} = (1+v)\mathcal{C}_1 \oplus v\mathcal{C}_2$ | [`Papers/arxiv_2512_13295/RDoubleCyclic.lean`](Papers/arxiv_2512_13295/RDoubleCyclic.lean) | `RDoubleLinearCode`, `IsRDoubleCyclicCode`, `idempotentCombine`, `idempotentCombine_decompose`, `existsUnique_idempotentCombine`, `isRDoubleCyclicCode_idempotentCombine_iff`, `idempotentCombine_ofPolys`, `exists_generators_of_isRDoubleCyclicCode` |
| Section 5 | DNA alphabet $S_{D_4}$ (`Nucleotide`), double pairs $S_{D_{16}}$ and bijection $\psi$ (Table 1), encoding $\theta$, ring complement (Table 2), single/double DNA constraints, componentwise reversibility, length-`(2, 2)` example, complement identities, reversible-complement criterion | [`Papers/arxiv_2512_13295/DNACodes.lean`](Papers/arxiv_2512_13295/DNACodes.lean) | `DNABase`, `wccBase`, `psiEquiv`, `psiEquiv_table`, `thetaMap`, `rComplement`, `rComplement_table`, `isReversibleComplementRCode_iff`, `isReversibleRDoubleCode_idempotentCombine_iff`, `example_reversible_rDoubleCyclic_two_two`, `isReversibleComplementRDoubleCode_iff`, `isReversibleDNADoubleCode_idempotentCombine_self`, `isDNADoubleCode_idempotentCombine_self`, `example_reversibleComplement_rDoubleCyclic_two_two` |
| Section 6 | Hamming weight enumerator $W_{\mathfrak{C}}(x)$, extended Gray map $\Phi$, GC weight formula, GC weight enumerator theorem | [`Papers/arxiv_2512_13295/GCWeight.lean`](Papers/arxiv_2512_13295/GCWeight.lean) | `hammingWeightEnumerator`, `hammingWeightEnumerator_eq_weightPolynomial`, `extendedGrayVecEquiv`, `gcWeight_eq_sub_count_zero_one`, `gcWeight_eq_hammingNorm_add_sub`, `gcWeightEnumerator_eq_sum_extendedGray`, `example_gcWeight_nondegenerate` |
| Root Export | Umbrella export of all paper modules | [`Papers/arxiv_2512_13295.lean`](Papers/arxiv_2512_13295/) | Exports `Preliminaries`, `F4DoubleCyclic`, `RDoubleCyclic`, `DNACodes`, and `GCWeight` |
