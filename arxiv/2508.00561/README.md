# Multivariate Tutte Polynomials of Semimatroids (`arXiv:2508.00561`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Houshan Fu, *Multivariate Tutte polynomials of semimatroids* (`arXiv:2508.00561`, compiled LaTeX source in `Manuscript.tex`). Every compiled definition, lemma, proposition, theorem, and corollary is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *Multivariate Tutte polynomials of semimatroids*
- **Author(s)**: Houshan Fu
- **Copyright**: Copyright © 2025 Houshan Fu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.00561 (`arXiv:2508.00561v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All results in Sections 1, 2, and 3 of `Manuscript.tex` (up to `\end{document}` at line 867) are proved under standard Lean axioms with no external `megatheorem` axioms and no `sorry`s.
- Paper-independent finite semimatroid foundations (axioms (SR1)–(SR5), rank, bases, circuits, loops, isthmuses, closure, flats, cyclic flats, restriction/deletion/contraction minors, matroid embedding, fundamental circuits/cocircuits, internal/external basis activities, and Ardila's disjoint interval decomposition) live in `PaperLib/Combinatorics/Matroid/Semimatroid.lean` and `PaperLib/Combinatorics/Matroid/SemimatroidActivity.lean`.
- All paper-specific polynomial invariants and theorems live inside `namespace Papers.arxiv_2508_00561` over an arbitrary commutative ring `R`, using units `Rˣ` wherever negative powers or inverses (`λ⁻¹`, `xᵢ⁻¹`, `x⁻¹`) appear and proving all polynomial-exponent identities (`tuttePoly`, `charPoly`, `subsetCorank`, `sizeCorank`, `rankGen`) for unrestricted ring elements.

## Module Structure

- `Papers/arxiv_2508_00561.lean`: top-level export module (`Papers.arxiv_2508_00561`).
- `Papers/arxiv_2508_00561/Defs.lean`: definitions of `mvTutte`, `dichromatic`, `tuttePoly`, `charPoly`, `subsetCorank`, `sizeCorank`, and `rankGen`, empty-ground evaluations, and algebraic transformation identities (`charPoly_eq_tuttePoly`, `tuttePoly_eq_dichromatic`, `dichromatic_neg_one_eq_charPoly`, `subsetCorank_eq_mvTutte`, `sizeCorank_mul_eq_rankGen`, `rankGen_eq_sizeCorank`, `sizeCorank_eq_rankGen`, `sizeCorank_neg_one`, `rankGen_neg_neg_one`, `tuttePoly_eq_rankGen`).
- `Papers/arxiv_2508_00561/MultivariateTutte.lean`:
  - Section 1 (`Manuscript.tex:254-260`): Crapo's formula for finite matroids (`crapo_formula_matroid`).
  - Section 2.1: deletion-contraction recurrences (`\label{Mul-DCF}`: `mvTutte_deleteElem_of_isLoop`, `mvTutte_deleteElem_of_isIsthmus`, `mvTutte_delete_contract`, `mvTutte_deleteElem_of_notMem`), Ardila's disjoint interval decomposition (`\label{Decomposition}`: `central_activity_decomposition`), multivariate basis activities expansion (`\label{Mul-EIA}`: `mvTutte_basis_activities` and division-free `subsetCorank_basis_activities_poly`), dichromatic polynomial deletion-contraction and basis activities, and standard Tutte polynomial deletion-contraction and Crapo's formula (Ardila Proposition 8.2 & Theorem 9.5: `tuttePoly_deleteElem_*`, `tuttePoly_delete_contract`, `tuttePoly_basis_activities`).
  - Section 2.2: convolution formulae for the multivariate Tutte polynomial (`\label{Mul-Convolution-Formula}`: `mvTutte_convolution`, `mvTutte_convolution_one`), dichromatic polynomial (`\label{Mul-Convolution-Formula1}`: `dichromatic_convolution`, `dichromatic_convolution_one`), and characteristic polynomial (`\label{Characteristic-Convolution-Formula}`: `charPoly_convolution`, `charPoly_convolution_flats`).
  - Section 2.3: weighted-sum identities (`\label{Key-Property}`: `mvTutte_restrict_one`; `\label{Weighted-Polynomial}`: `mvTutte_weighted_sum`; `\label{Weighted-Polynomial1}`: `mvTutte_eq_sum_flats_charPoly`, `dichromatic_eq_sum_flats_charPoly`).
- `Papers/arxiv_2508_00561/Applications.lean`:
  - Section 3: Corollary `\label{Pro-Subset-corank-Polynomial}` (1)–(4) (`subsetCorank_delete*`, `subsetCorank_basis_activities`, `subsetCorank_convolution*`, `subsetCorank_weighted_sum`, `subsetCorank_eq_sum_flats_charPoly`), Corollary `\label{Pro-Size-corank-Polynomial}` (1)–(4) (`sizeCorank_delete*`, `sizeCorank_basis_activities`, `sizeCorank_convolution*`, `sizeCorank_eq_sum_flats_charPoly`), Corollary `\label{Prop-Rank-Polynomial}` (1)–(3) including `\label{Semi-RGPCF}` (`rankGen_delete*`, `rankGen_basis_activities`, `rankGen_convolution*`), Corollary `\label{Semi-RGPCF1}` (`rankGen_eq_zero_of_isLoop`, `rankGen_eq_zero_of_isIsthmus`, `rankGen_convolution_flats`, `rankGen_convolution_cyclicFlats`), Tutte polynomial convolution corollaries (`tuttePoly_convolution`, `tuttePoly_convolution_flats`, `tuttePoly_convolution_cyclicFlats`), and concrete evaluations on the non-matroid affine-line semimatroid `Matroid.Semimatroid.affineLineExample`.
