# Formalization of `arXiv:2501.16163`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: A. Nourou Issa, *A note on representations of Lie-Yamaguti algebras induced by left Leibniz algebras*, `arXiv:2501.16163`.

None.

## Source & Attribution

- **Title**: *A note on representations of Lie-Yamaguti algebras induced by left Leibniz algebras*
- **Author(s)**: A. Nourou Issa
- **Copyright**: Copyright © 2025 A. Nourou Issa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.16163 (`arXiv:2501.16163v1`); arXiv math.RA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, theorems, and examples of A. Nourou Issa, *A note on representations of Lie-Yamaguti algebras induced by left Leibniz algebras* (`arXiv:2501.16163`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms.

All algebraic results are proved over an arbitrary commutative ring `R`, strictly generalizing the paper's standing characteristic-zero field hypothesis (and without requiring finite-dimensionality for the irreducible dichotomy in Example 3.3). Concrete non-vacuity witnesses over arbitrary characteristic-zero fields `K` are included for the adjoint, dual, and irreducible symmetric/antisymmetric constructions on a 3-dimensional non-Lie left Leibniz algebra.

## Module Map

- `Papers/arxiv_2501_16163.lean`: top-level umbrella module exporting the formalization.
- `Papers/arxiv_2501_16163/InducedRep.lean`: Section 2 (Definitions 2.1–2.5, Equations (2.1)–(2.4), Lemma 2.3, the Kinyon–Weinstein associated Lie-Yamaguti algebra, and Theorem 2.6 `inducedRepresentation`).
- `Papers/arxiv_2501_16163/EquivalenceAndExamples.lean`: Definitions 2.7–2.8, Theorem 2.9 (`inducedHom`, `inducedEquiv`, `nonempty_inducedEquiv`), Examples 3.1–3.3 (`inducedRepresentation_adjoint`, `inducedRepresentation_dual_rho`/`theta`, `inducedRepresentation_of_isIrreducible`), and characteristic-zero non-vacuity witnesses.
- `## Formalization Notes`: statement discrepancies log (`None.`).

## Key Declarations (`namespace Papers.arxiv_2501_16163`)

- `leftOp`, `rightOp`, `leftOp_bracket`, `rightOp_bracket_add`, `rightOp_bracket_comm`, `rightOp_comp_rightOp_add_leftOp`, `mkLeibnizBimoduleOfOps`: operator-level formulation of left representations of left Leibniz algebras (Definition 2.2, Equations (2.1)–(2.4)).
- `dualRepresentation`, `exists_naiveDual_not_representation`: Tang–Sheng dual representation `(V*, l*, -l* - r*)` and counterexample showing the naive dual `(V*, l*, r*)` fails to be a left representation in general (Lemma 2.3).
- `associatedLY`: Kinyon–Weinstein Lie-Yamaguti algebra `(L, [,], {,,})` associated to a left Leibniz algebra `L`.
- `inducedRho`, `inducedTheta`, `inducedDerivOp`, `induced_r1`–`induced_r7`, `inducedRepresentation`: construction and axiom verification of the Lie-Yamaguti representation induced by a left Leibniz representation (Theorem 2.6).
- `leibnizEquiv_iff_operator_intertwining`, `lyRepEquiv_iff_operator_intertwining`, `inducedHom`, `inducedEquiv`, `nonempty_inducedEquiv`: equivalence characterizations and functorial preservation of representation equivalence (Definitions 2.7–2.8, Theorem 2.9).
- `inducedRepresentation_adjoint`: identification of the induced adjoint representation with the adjoint representation of the associated Lie-Yamaguti algebra (Example 3.1).
- `dualAuxRightOp`, `dualAuxRightOpStar`, `inducedRepresentation_dual_rho`, `inducedRepresentation_dual_theta`, `inducedRepresentation_dual_rho_eq_aux`, `inducedRepresentation_dual_theta_eq_aux`: induced representation from the Tang–Sheng dual (Example 3.2).
- `inducedRepresentation_rho_of_isAntisymmetric`, `inducedRepresentation_theta_of_isAntisymmetric`, `inducedRepresentation_rho_of_isSymmetric`, `inducedRepresentation_theta_of_isSymmetric`, `inducedRepresentation_of_isIrreducible`: antisymmetric, symmetric, and irreducible specialization formulas (Example 3.3).
- `exists_nontrivial_induced_adjoint`, `exists_nontrivial_induced_dual`, `exists_nontrivial_induced_irreducible_branches`: characteristic-zero non-vacuity witnesses on the 3-dimensional non-Lie left Leibniz algebra.

## Shared Library Dependencies

Built on canonical shared algebraic structures from `PaperLib`:
- `PaperLib.Algebra.NonAssociative.Leibniz.Basic` (`LeftLeibnizRing`, `LeftLeibnizAlgebra`)
- `PaperLib.Algebra.NonAssociative.Leibniz.Bimodule` (`LeibnizBimodule`, `IsSymmetric`, `IsAntisymmetric`, `adjoint`)
- `PaperLib.Algebra.NonAssociative.Leibniz.Representation` (`Hom`, `Equiv`, `Subbimodule`, `IsIrreducible`, `dual`)
- `PaperLib.Algebra.NonAssociative.LieYamaguti.Basic` (`LieYamaguti.Algebra`, `LeftLeibnizAlgebra.toLieYamaguti`, `LieYamaguti.ThreeDimLeibniz`)
- `PaperLib.Algebra.NonAssociative.LieYamaguti.Representation` (`LieYamaguti.Representation`, `adjoint`, `Hom`, `Equiv`)
