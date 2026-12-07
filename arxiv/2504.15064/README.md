# Matrix Representations of Derivations for Low-Dimensional Mock-Lie Algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Imed Basdouri and Bouzid Mosbahi, *Matrix Representations of Derivations for Low-Dimensional Mock-Lie Algebras* (`arXiv:2504.15064`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Imed Basdouri, Bouzid Mosbahi, *Matrix Representations of Derivations for Low-Dimensional Mock-Lie Algebras*, `arXiv:2504.15064` (`main.tex`).

None.

## Source & Attribution

- **Title**: *Matrix Representations of Derivations for Low-Dimensional Mock-Lie Algebras*
- **Author(s)**: Imed Basdouri, Bouzid Mosbahi
- **Copyright**: Copyright © 2025 Imed Basdouri, Bouzid Mosbahi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.15064 (`arXiv:2504.15064v1`); arXiv math.RA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, propositions, Table 1 normal forms, low-dimensional isomorphism classifications, and derivation matrix theorems of `arXiv:2504.15064` under standard Lean axioms:

- **Standing assumptions**: As in the paper's classification references (Burde–Fialowski 2014, Zusmanovich 2017, Poonen 2008) and explicit scope restriction excluding zero-product abelian algebras (`main.tex:241, 265`), the general classification and derivation-matrix theorems (`theorem_dim2_derivation_matrix`, `theorem_dim3_derivation_matrices`, `theorem_dim4_derivation_matrices`) are stated for finite-dimensional non-abelian Mock-Lie algebras over an algebraically closed field $F$ with $\mathrm{char}(F) \notin \{2, 3\}$ (and specialized directly to $\mathbb{C}$), producing an adapted ordered basis in which the derivation Lie algebra has the normal-form matrix representation.
- **Characteristic-free / commutative-ring results**: The Table 1 normal-form models (`AlgA12`, `AlgA12AddA01`, `AlgA13`, `AlgA12AddA01Sq`, `AlgA13AddA01`, `AlgA12AddA12`, `AlgA14`, `AlgA24`), their two-step nilpotency and Mock-Lie identities, the zero-product abelian derivation algebras (`AbelianMockLie R n`), and the forward inclusions of the derivation matrix templates are established over arbitrary commutative rings $R$.
- **Reusable library foundation**: Coordinate-free Mock-Lie algebra predicates, equivalence transport of annihilator and product-space ranks, the two-step nilpotency theorem in dimension $\le 4$ for $\mathrm{char}(F) \notin \{2, 3\}$, and ordered-basis derivation matrix Lie subalgebras (`NonAssocAlg.derivationMatrixSubalgebra`) are formalized in `PaperLib.Algebra.NonAssoc.MockLie`.

## Module Map

- [`Papers/arxiv_2504_15064.lean`](Papers/arxiv_2504_15064/): Root module importing all paper modules.
- [`Preliminaries.lean`](Papers/arxiv_2504_15064/Preliminaries.lean): Section 2 algebra bilinearity, Mock-Lie characterization, derivations `TauCeti.derivationLieAlgebra`, basis derivation criterion, ordered-basis matrix representations, and equivalence transport.
- [`Models.lean`](Papers/arxiv_2504_15064/Models.lean): All 12 Table 1 Mock-Lie algebras of dimension $\le 4$ on `LinearMap.BilinAlg`, standard bases, and non-abelian witnesses.
- [`ModelInvariants.lean`](Papers/arxiv_2504_15064/ModelInvariants.lean): Annihilator and product-space dimensions and pairwise non-isomorphism of all Table 1 isomorphism types.
- [`ClassificationLowDim.lean`](Papers/arxiv_2504_15064/ClassificationLowDim.lean): Isomorphism classification of Mock-Lie algebras of dimensions $1$, $2$, and $3$ over algebraically closed fields of characteristic $\ne 2, 3$ and over $\mathbb{C}$.
- [`ClassificationDim4.lean`](Papers/arxiv_2504_15064/ClassificationDim4.lean): Isomorphism classification of $4$-dimensional Mock-Lie algebras over algebraically closed fields of characteristic $\ne 2, 3$ and over $\mathbb{C}$.
- [`DerivationsDim23.lean`](Papers/arxiv_2504_15064/DerivationsDim23.lean): Matrix representations and dimensions of derivations in dimensions $2$ and $3$ (`AlgA12`, `AlgA12AddA01`, `AlgA13`).
- [`DerivationsDim4.lean`](Papers/arxiv_2504_15064/DerivationsDim4.lean): Matrix representations and dimensions of derivations in dimension $4$ (`AlgA12AddA01Sq`, `AlgA13AddA01`, `AlgA12AddA12`, `AlgA14`, `AlgA24`).
- [`MainTheorems.lean`](Papers/arxiv_2504_15064/MainTheorems.lean): Main theorems combining low-dimensional classification with adapted-basis derivation matrix characterizations across dimensions $1$–$4$.
- `## Formalization Notes`: Notes on compiled source statements.
