# Semisimple Algebras Related to Immaculate Tableaux (`arXiv:2507.02539v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of John M. Campbell's paper *Semisimple algebras related to immaculate tableaux* (`arXiv:2507.02539v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) under `namespace Papers.arxiv_2507_02539`.

## Source & Attribution

- **Title**: *Semisimple algebras related to immaculate tableaux*
- **Author(s)**: John M. Campbell
- **Copyright**: Copyright © 2025 John M. Campbell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.02539 (`arXiv:2507.02539v1`, preprint dated 2025-07-03; compiled source `ImmaculateV617.tex`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every formalizable definition, theorem, bijection, matrix-unit decomposition, algebraic embedding, semigroup/monoid algebra characterization, linear ordering, and worked example in the compiled TeX source (`ImmaculateV617.tex`, ending at `\end{document}`), with zero `sorry`s. Section 4 (*Conclusion*) contains only informal remarks on partition algebras and no formal statements.

The constructions use genuine canonical types directly—Mathlib's `Composition n`, `Nat.Partition`, `YoungDiagram`, `Matrix`, and `MonoidAlgebra`, together with standard Young tableaux, Specht modules, Wedderburn presentations, and `StandardImmaculateTableau`—connecting every headline algebraic theorem directly to the concrete combinatorial bijections constructed in earlier sections.

## Module & Section Mapping

| Module | Paper Section / Content | Key Declarations |
| :--- | :--- | :--- |
| [`Papers/arxiv_2507_02539.lean`](Papers/arxiv_2507_02539/) | Top-level export module | Re-exports all six submodules |
| [`Defs.lean`](Papers/arxiv_2507_02539/Defs.lean) | §§1, 2.2, 2.3 (Def 1), 3: $\mathbb{C}\mathcal{I}_n$, matrix units, $a(n)$, $b(n)$ | `ImmaculateTableau`, `kostkaImmaculate`, `immaculateCount`, `SITPair`, `ImmaculateAlgebra`, `SatisfiesMatrixUnitRules`, `algEquivOfMatrixUnitBasis`, `immaculateMatrixUnitBasis`, `aSeq`, `aSeq_values`, `bSeq`, `bSeq_eq_factorial` |
| [`ImmaculateCount.lean`](Papers/arxiv_2507_02539/ImmaculateCount.lean) | §3 (Thm 1, Exs 2–3): bijection $\varphi_n$ & $\dim \mathbb{C}\mathcal{I}_n = a(n)$ | `sitSuccEquiv`, `DomainA`, `varphiEquiv`, `card_sitPair_eq_aSeq`, `sum_sq_immaculateCount`, `finrank_immaculateAlgebra_eq_aSeq`, `finrank_immaculateAlgebra_values`, `immaculateCount_compTwoOneTwo`, `aSeq_four_binomial_sum`, `varphiEquiv_three_*` |
| [`SymAlgebraEmbedding.lean`](Papers/arxiv_2507_02539/SymAlgebraEmbedding.lean) | §§1, 2.1, 3.1 (Thm 4, Ex 1): $\mathbb{C}S_n \hookrightarrow \mathbb{C}\mathcal{I}_n$ | `compositionOfPartition`, `sytToSit`, `standardCount_le_immaculateCount`, `frobenius_young_identity`, `wedderburn_symGroupAlgebra`, `exists_nonUnitalSubalgebra_algEquiv_symGroupAlgebra`, `exists_subalgebra_algEquiv_symGroupAlgebra` |
| [`HewittZuckerman.lean`](Papers/arxiv_2507_02539/HewittZuckerman.lean) | §3.1 (Thm 5): Hewitt--Zuckerman criterion & semigroup algebra | `semigroupAugmentation`, `augmentationAlgHom`, `hewittZuckerman_forward`, `HZSemigroup`, `piMatrixEquivMonoidAlgebra`, `hewittZuckerman_converse`, `hewittZuckerman_iff`, `immaculateAlgebra_is_semigroupAlgebra` |
| [`Immacutations.lean`](Papers/arxiv_2507_02539/Immacutations.lean) | §3 (Defs 2–3, Thms 2–3, Exs 4–6): immacutations & bijection $f$ | `IsImmacutationClass`, `IsImmacutationEntries`, `Immacutation`, `immacutationStepEquiv`, `card_immacutation`, `tableauPairToImmacutation`, `tableauPairEquivImmacutation`, `card_immacutation_eq_sum_sq_immaculateCount`, `card_immacutation_four`, `tableauPairToImmacutation_example6` |
| [`MonoidAlgebraStructure.lean`](Papers/arxiv_2507_02539/MonoidAlgebraStructure.lean) | §3.1 (Thm 6, Ex 7): monoid algebra $\mathbb{C}\mathcal{I}_n \cong \mathbb{C}[\mathcal{C}_n]$ & $n=3$ table | `hBasisElt`, `immaculateId`, `immaculateQid`, `hBasis`, `instMonoidSITPair`, `instMonoidImmacutation`, `immaculateAlgebraEquivMonoidAlgebra`, `immaculateAlgebra_is_monoidAlgebra_pos`, `compTriangleLinearOrder`, `instLinearOrderImmacutation`, `immacThree_chain`, `immacThree_classification`, `immacThree_mul_table` |

## Formalization Notes

None.
