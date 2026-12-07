# Tensor Product in the Category of Effect Algebras (`arXiv:2503.01365v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Dominik Lachman, *"Tensor Product in the Category of Effect Algebras"* (`arXiv:2503.01365v1`).

## Source & Attribution

- **Title**: *Tensor Product in the Category of Effect Algebras*
- **Author(s)**: Dominik Lachman
- **Copyright**: Copyright © 2025 Dominik Lachman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.01365 (`arXiv:2503.01365v1`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, and proofs compiled in `main.tex` (`arXiv:2503.01365v1`) are formalized without `sorry` strictly inside `namespace Papers.arxiv_2503_01365` on canonical `Mathlib` and `PaperLib` carriers, using **only standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). A minor sign/nonnegativity typo in the positive cones of Example `ex:Werung` is documented and sharply repaired in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Section | Summary |
| :--- | :--- | :--- |
| [`Papers/arxiv_2503_01365.lean`](Papers/arxiv_2503_01365/) | All | Root umbrella importing every paper module |
| [`Preliminaries.lean`](Papers/arxiv_2503_01365/Preliminaries.lean) | Section 2 | Effect algebras, `lem:vol`, `EATensor` universal property and orthosum decomposition, semi-cocartesian `ι` (`def:iota`), monoidal functors, and coslice finality (`lem:final`) |
| [`ConnectedColimits.lean`](Papers/arxiv_2503_01365/ConnectedColimits.lean) | Section 3 | Pointwise `[E, F]`, internal hom intervals (`lem:intIsEA`), coslice adjunction (`thm:adj`), binary coproduct counterexample (`ex:cop`), and connected colimit preservation (`thm:conCol`) |
| [`UnitalPOGroups.lean`](Papers/arxiv_2503_01365/UnitalPOGroups.lean) | Section 4 | `Gr ⊣ Γ` adjunction (`lem:univ`), Ravindran's equivalence (`thm:RDP`), tensor product in `POGUnitCat` (`thm:tensorPOG`), connected colimits, pointed PO-group adjunction (`eq:adjPOGp`), and internal hom isomorphism (`eq:internalAdj`) |
| [`AdjunctionSquare.lean`](Papers/arxiv_2503_01365/AdjunctionSquare.lean) | Section 5 (Part 1) | Coslice `Gr ⊣ Γ` (`diag:underAdj`), square of adjunctions (`diag:com1`), right-adjoint natural isomorphism `β` (`eq:iso`, `eq:adjNat`), and `Gr(E ⊗ F) ≅ Gr(E) ⊗ Gr(F)` (`eq:isoGr`, `thm:thereIsIso`) |
| [`RieszCounterexample.lean`](Papers/arxiv_2503_01365/RieszCounterexample.lean) | Section 5 (Part 2) | Literal `ex:Werung` pointedness disproofs, sharp `2ℕ` repair (`wehrungA`, `wehrungB`), interpolation of factors, failure in `POGTensor wehrungA wehrungB`, and `eaTensor_not_preserve_rieszDecomposition` |
| [`StrongMonoidal.lean`](Papers/arxiv_2503_01365/StrongMonoidal.lean) | Section 6 | Canonical comparison `γ_{E,F}` (`prop:greatDeal`), Mac Lane's conjugation criterion (`thm:conjugation`, `thm:criOfCon`), conjugacy & invertibility (`prop:isConv`), and strong monoidal structure `grMonoidal` on `Gr` (`def:grIsMonoidal`) |

## Key Formalized Results

- **Connected colimit preservation in `EffectCat` (`ConnectedColimits.lean`)**: `eaTensorUnderAdjunction` (`E ⊗ - ⊣ [E, -]_-`), `eaTensorLeft_not_isIso_coprodComparison_of_proper` and `eaTensor_threeChain_not_iso_coprod`, `eaTensorLeft_preservesColimitsOfShape_of_isConnected`, `eaTensorLeft_preservesColimitsOfShape_iff`, `eaTensorLeft_preservesCoequalizers`, and `eaTensor_coprod_iso_pushout`.
- **Unital and pointed PO-groups (`UnitalPOGroups.lean`)**: `gr_unit_epi`, `gr_mundici_rieszEquivalence`, `upogTensor_universal`, `upogTensorUnderAdjunction`, `upogTensorLeft_preservesColimitsOfShape_of_isConnected`, `grPointedAdjunction`, and `geaHom_iso_unitalPOGHomGEA`.
- **Adjunction square and non-preservation of (RDP) (`AdjunctionSquare.lean`, `RieszCounterexample.lean`)**: `betaNatIso`, `leftAdjointSquareIso`, `grTensorIso`, `thm_thereIsIso`, `wehrungA_hasRieszInterpolation`, `wehrungB_hasRieszInterpolation`, `not_hasRieszInterpolation_upogTensor_wehrung`, and `eaTensor_not_preserve_rieszDecomposition`.
- **Strong monoidality of `Gr` (`StrongMonoidal.lean`)**: `gammaComparison`, `gammaComparison_ofGr_tmul`, `gammaComparison_natural`, `gammaComparison_left_unitality`, `gammaComparison_right_unitality`, `conjugate_natTrans_iso`, `conjugate_criterion_iff`, `gammaComparisonNatTrans_conjugate_betaNatIso`, `isIso_gammaComparison`, `grMonoidal`, `grMonoidal_μ_ofGr_tmul`, and `gr_isStrongMonoidal`.

## Supporting `PaperLib` Modules

Reusable, paper-independent carriers and foundational results introduced for this formalization live in `PaperLib/Algebra/EffectAlgebra/{Defs,Refinement,Category,Colimits,TensorProduct}.lean` and `PaperLib/Algebra/Order/UnitalPOGroup/{Defs,Colimits,TensorProduct,Mundici,RieszEquivalence}.lean`.

## Formalization Notes

This file records mathematical discrepancies found while formalizing Dominik Lachman, *"Tensor Product in the Category of Effect Algebras"* (`arXiv:2503.01365v1`).

### 1. Positive cones in Example `ex:Werung` (`main.tex:509`)

### Source statement (`arXiv:2503.01365v1`)

In `main.tex:509` (Example `\label{ex:Werung}`), the paper defines:
- $G = \{(x, y, z) \in \mathbb{Z}^3 \mid x + y + z \equiv 0 \pmod 2\}$ with positive cone $G^+ = \{0\} \times 2\mathbb{Z} \times 2\mathbb{Z}$, and
- $H = \mathbb{Z}$ with positive cone $H^+ = 2\mathbb{Z}$.

### Issue

Because $2\mathbb{Z}$ contains negative even integers, both $G^+$ and $H^+$ fail the pointedness (antisymmetry) requirement $C \cap (-C) = \{0\}$ for a partially ordered abelian group: $(0, 2, 0) \in G^+ \cap (-G^+)$ and $2 \in H^+ \cap (-H^+)$. In Wehrung's original Example 1.5 (cited as `\cite{W}`), the positive cones are $\{0\} \times 2\mathbb{N} \times 2\mathbb{N}$ and $2\mathbb{N}$ rather than $\{0\} \times 2\mathbb{Z} \times 2\mathbb{Z}$ and $2\mathbb{Z}$.

### Formalized disproof witnesses

In [`RieszCounterexample.lean`](Papers/arxiv_2503_01365/RieszCounterexample.lean), the literal cones `wehrungLiteralGCone` and `wehrungLiteralHCone` are proved non-pointed under standard Lean axioms:

- `Papers.arxiv_2503_01365.not_isPointed_wehrungLiteralGCone : ¬ wehrungLiteralGCone.IsPointed`
- `Papers.arxiv_2503_01365.not_isPointed_wehrungLiteralHCone : ¬ wehrungLiteralHCone.IsPointed`

### Sharp repair and downstream preservation

Replacing $2\mathbb{Z}$ with $2\mathbb{N}$ in [`RieszCounterexample.lean`](Papers/arxiv_2503_01365/RieszCounterexample.lean) (`wehrungGCone` and `wehrungHCone`) yields pointed positive cones (`wehrungGCone_isPointed`, `wehrungHCone_isPointed`) and unital partially ordered abelian groups `wehrungA` and `wehrungB` satisfying Riesz interpolation (`wehrungA_hasRieszInterpolation`, `wehrungB_hasRieszInterpolation`), while their tensor product in `POGUnitCat` fails Riesz interpolation (`not_hasRieszInterpolation_upogTensor_wehrung`), yielding the paper's intended corollary `eaTensor_not_preserve_rieszDecomposition`.
