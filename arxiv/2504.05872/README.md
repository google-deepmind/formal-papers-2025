# `arxiv-2504.05872`: On Free Line Arrangements with Double, Triple and Quadruple Points

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Marek Janasz and Izabela Leśniak, *"On free line
arrangements with double, triple and quadruple points"* (`arXiv:2504.05872`), proved entirely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero new megatheorems.

## Formalization Notes

### Source Notes & Errata for `arXiv:2504.05872`

Every compiled theorem, proposition, and corollary statement in
`source.tex` (`arXiv:2504.05872`) holds verbatim and is formalized
faithfully under standard Lean axioms. The following two minor discrepancies appear only inside the
proof text and Appendix enumeration script of Theorem `\label{ThExists}` and do not affect any
theorem statement:

1. **Proof of Theorem `\label{ThExists}` (`source.tex:240`)**: In the displayed inequality chain
   deriving `(d - 3)(d - 19) ≤ 0`, the middle term prints `n₂ + 3n₄ + 6(n₂ - 3)` as a typographical
   slip for `n₂ + 3n₃ + 6(n₂ - 3)`. Using `n₂ + 3n₃ + 6(n₂ - 3) ≤ 7(n₂ + n₃) - 18`, the next step
   and the conclusion `(d - 3)(d - 19) ≤ 0` follow as stated
   (`Papers.arxiv_2504_05872.degree_le_nineteen_of_isComplexFree`).

2. **Appendix enumeration script for Theorem `\label{ThExists}` (`source.tex:247`, `source.tex:457`)**:
   The Appendix Python search loop restricts `i` (`n₂`) to `range(1, 26)` (so `n₂ ≤ 25`) and
   consequently misses the single `d = 19` integer solution `(d; n₂, n₃, n₄) = (19; 27, 0, 24)` to
   the naive count, Proposition `\label{EstimDLine}`, and Melchior's inequality (`27 = 3 + 24`,
   `27 + 0 + 144 = 171 = 19·18/2`, `27 ≤ 27`, `24 ≥ 15`). Theorem `\label{ThExists}` and Theorem A
   (`d ≤ 18`) remain true as stated because `(19; 27, 0, 24)` attains equality in Melchior's
   inequality (`n₂ = 3 + n₄`), which forces simpliciality, while every non-pencil simplicial real
   line arrangement of `d ≥ 6` lines with at most quadruple points has at least `4` triple points
   (`four_le_n3_of_simplicial_quadruple`), ruling out `n₃ = 0` directly in
   `Papers.arxiv_2504_05872.theorem_thExists`.

## Source & Attribution

- **Title**: *On free line arrangements with double, triple and quadruple points*
- **Author(s)**: Marek Janasz, Izabela Leśniak
- **Copyright**: Copyright © 2025 Marek Janasz, Izabela Leśniak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.05872 (`arXiv:2504.05872v2`); arXiv math.AG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers**: Projective line arrangements in `ℙ K (Fin 3 → K)` (`Projectivization.Subspace`,
  `IsProjectiveLineArrangement`, `pointMultiplicity`, `concurrencyCount`, `baseChangeArrangement`,
  `blownUpC1Sq`, `orbifoldEulerNumber`), central hyperplane arrangements (`HyperplaneArrangement.IsFreeCentral`,
  `exponents`, `definingPoly`), graded ternary Jacobian syzygies and irrelevant saturation
  (`MvPolynomial.mdr`, `MvPolynomial.IsIrrelevantSaturated`), and simplicial real projective line
  arrangements (`Projectivization.IsSimplicialLineArrangement`).

## Theorem Correspondence

| Paper Reference | Formalized Declaration(s) | Module |
|:--- |:--- |:--- |
| Section 1, Theorem A | `theorem_A`, `theorem_A_of_isFreeLineArrangement` | `Papers/arxiv_2504_05872/FreeArrangements.lean` |
| Section 1, Theorem B | `theorem_B` | `Papers/arxiv_2504_05872/MArrangements.lean` |
| Section 2, Definitions & Bridges | `isFreeLineArrangement_iff_isIrrelevantSaturated_jacobianIdeal`, `totalTjurinaNumber_eq_mdr_of_isFreeLineArrangement`, `melchior_quadruple`, `isSimplicialLineArrangement_iff_quadruple` | `Papers/arxiv_2504_05872/Defs.lean` |
| Section 3, Proposition `EstimDLine` | `proposition_estimDLine`, `proposition_estimDLine_complex`, `proposition_estimDLine_real` | `Papers/arxiv_2504_05872/FreeArrangements.lean` |
| Section 3, Theorem `ThExists` | `degree_le_nineteen_of_isComplexFree`, `theorem_thExists`, `theorem_thExists_of_isFreeLineArrangement` | `Papers/arxiv_2504_05872/FreeArrangements.lean` |
| Section 4, Proposition `cm2` | `proposition_cm2_odd`, `proposition_cm2_even`, `proposition_cm2`, `proposition_cm2_complex` | `Papers/arxiv_2504_05872/MArrangements.lean` |
| Section 4, Admissible `M`-Line Combinatorics | `proposition_admissible_mLine_odd`, `proposition_admissible_mLine_even`, `proposition_admissible_mLine` | `Papers/arxiv_2504_05872/MArrangements.lean` |
| Section 4, Theorem `classy` | `theorem_classy` (with all 9 cases proved individually) | `Papers/arxiv_2504_05872/MNonRealizability.lean`, `MObstructions.lean`, `MDeletionBounds.lean` |
| Section 4, Simplicial Realizations & Corollary | `nearPencilFive_witness`, `arrangementA9_1_witness`, `arrangementA13_2_witness`, `exists_realization_of_mem_realizableMLineWeakCombinatorics`, `corollary_mLine_simplicial` | `Papers/arxiv_2504_05872/MArrangements.lean` |
| Section 5, Chern Ratio Theorem | `theorem_chern_ratio_mLine_odd`, `theorem_chern_ratio_mLine_even`, `theorem_chern_ratio_mLine`, `theorem_chern_ratio_mLine_complex` | `Papers/arxiv_2504_05872/LogSurfaceChern.lean` |
| Section 5, Klein 21-Line Remark | `kleinArrangementComplex_witness`, `kleinArrangementComplex_sharpness` | `Papers/arxiv_2504_05872/LogSurfaceChern.lean` |

## Supporting `PaperLib` Modules

- `PaperLib/Geometry/HyperplaneArrangement/SimplicialCentral.lean`
- `PaperLib/Geometry/HyperplaneArrangement/Simplicial.lean`
- `PaperLib/Geometry/HyperplaneArrangement/JacobianSyzygy.lean`
- `PaperLib/Geometry/HyperplaneArrangement/PlaneTjurina.lean`

See `## Formalization Notes` for minor proof-text and appendix-script notes in the source preprint.
