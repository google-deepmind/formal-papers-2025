# Geoffrion's Theorem Beyond Finiteness and Rationality (`arXiv:2510.10966`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Santanu S. Dey, Frédéric Meunier, and Diego A. Morán R.,
*Geoffrion's theorem beyond finiteness and rationality* (`arXiv:2510.10966`, 2025).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s and zero external axiom pillars.

## Formalization Notes

A minor omitted nonnegativity condition ($y \ge 0$) in display equation `\label{eq:inters}`
(`main.tex:236`) and `main.tex:241` of Example 1.2 has a counterexample formalized in
`Papers.arxiv_2510_10966.ex2_inters_literal_ne` and repaired in
`Papers.arxiv_2510_10966.ex2_closedGeoffrionFeasible_eq`, leaving all downstream conclusions
intact; see `## Formalization Notes`.

This document records verified discrepancies between the compiled LaTeX source of
Santanu S. Dey, Frédéric Meunier, and Diego A. Morán R.,
*Geoffrion's theorem beyond finiteness and rationality* (`arXiv:2510.10966`, 2025), and
the formal Lean 4 statements.

### Minor Omitted Nonnegativity Constraint in Example 1.2 (`main.tex:236`, `main.tex:241`)

- **Location**: `main.tex:235-237` and
  `main.tex:241` (`arXiv:2510.10966`).
- **Source claim**: In Example 1.2, with
  $P^1 = \{(x, y, z) \in \mathbb{R}^3 \mid \sqrt{2} x - y \ge 0,\; y \ge 0,\; z = 0\}$,
  $P^2 = \{(x, y, z) \in \mathbb{R}^3 \mid \sqrt{2} x - y \ge 0,\; y \ge 0,\; x \ge 1/2,\; z = 1\}$,
  $P = \mathrm{conv}(P^1 \cup P^2)$, and $X = P \cap \mathbb{Z}^3$, display equation
  `\label{eq:inters}` (`main.tex:236`) and the first bullet (`main.tex:241`) state:
  $$\overline{\mathrm{conv}}(X) \cap \{(x, y, z) \mid -\sqrt{2} x + y \ge 0\}
    = \{(x, y, z) \mid \sqrt{2} x - y = 0,\; z = 0\}.$$
- **Note**: Every point of $P^1 \cup P^2$ (and hence of $\overline{\mathrm{conv}}(X)$)
  satisfies $y \ge 0$, so the intersection is the nonnegative ray rather than the full line.
  In particular, $(-1, -\sqrt{2}, 0)$ belongs to the stated right-hand side but not to
  $\overline{\mathrm{conv}}(X) \cap \{(x, y, z) \mid -\sqrt{2} x + y \ge 0\}$.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2510_10966.ex2_inters_literal_ne` in
  `Papers/arxiv_2510_10966/Counterexamples.lean` (proved under standard Lean axioms).
- **Repair and downstream impact**: Restoring the condition $y \ge 0$ (equivalently $x \ge 0$)
  yields the exact equality proved in
  `Papers.arxiv_2510_10966.ex2_closedGeoffrionFeasible_eq`. Since the objective in Example 1.2
  is $-z$, which vanishes identically on the nonempty ray $\{(x, y, 0) \mid \sqrt{2} x - y = 0,\;
  y \ge 0\}$ (containing $(0, 0, 0)$), all downstream conclusions of Example 1.2 ($\bar v^\star = 0$
  and $v^L = -1 < 0 = \bar v^\star$) remain completely valid and are proved in
  `Papers.arxiv_2510_10966.ex2_closedGeoffrionVal_eq` and
  `Papers.arxiv_2510_10966.ex2_lagrangianVal_lt_closedGeoffrionVal`.

## Source & Attribution

- **Title**: *Geoffrion's theorem beyond finiteness and rationality*
- **Author(s)**: Santanu S. Dey, Frédéric Meunier, Diego A. Morán R. (listed in arXiv metadata as Santanu S. Dey, Frédéric Meunier, Diego Moran Ramirez)
- **Copyright**: Copyright © 2025 Santanu S. Dey, Frédéric Meunier, Diego A. Morán R. (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.10966 (`arXiv:2510.10966v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2510_10966` and are re-exported by
`Papers/arxiv_2510_10966.lean`:

- **`Papers/arxiv_2510_10966/Defs.lean`**: Core optimization problems `(1)`–`(3)`, dual function
  $\mathcal{G}(\lambda)$, extended-real values $v^L, \bar v^\star, v^\star$, local polyhedrality
  (via `Convex.IsPolytope`), rational linear systems, affine infimum invariance over
  $\mathrm{conv}(X)$ and $\overline{\mathrm{conv}}(X)$, and Proposition 2.1 (`prop:ineq`).
- **`Papers/arxiv_2510_10966/SlaterAndLocallyPolyhedral.lean`**: Proposition 1.1 (`prop:slater`),
  Theorem 1.2 (`thm:loc-poly`), local polyhedrality of half-space polyhedra, and classical
  Geoffrion's theorem (`main.tex:167-169`) for finite $X$ or integer points of a rational
  polyhedron.
- **`Papers/arxiv_2510_10966/LocallyPolyhedralDimTwo.lean`**: Klee's extreme-point theorem for
  closed sets in $\mathbb{R}^n$, Lemma 2.2 (`lem:local2`), and the parabolic non-polyhedral
  example (`main.tex:278-279`).
- **`Papers/arxiv_2510_10966/Counterexamples.lean`**: Pell approximation of $\sqrt{2}$,
  Example 1.1 (`ex:ex1`, `eq:ex1`, plus the closure remark `main.tex:201`), and Example 1.2
  (`ex:ex2`, `eq:ex2`, `eq:inters` counterexample and repaired characterization, plus all
  intermediate closure and recession-cone claims).
- **`Papers/arxiv_2510_10966/DimTwoAndRationalRow.lean`**: Theorem 1.3 (`thm:dim2`) and
  Theorem 1.4 (`thm:rationa-constr`).
- **`Papers/arxiv_2510_10966/ExampleThree.lean`**: Example 3.1 (`eq:ex3`), showing that a
  multi-row rational system with no rational separating hyperplane can still satisfy
  $v^L = \bar v^\star = v^\star$ via Theorem 1.2.

## Paper-to-Lean Correspondence

| Source Item | Location (`main.tex`) | Lean Declaration (`Papers.arxiv_2510_10966.*`) |
|---|---|---|
| Programs `(1)`–`(3)`, $\mathcal{G}$, $v^L, v^\star, \bar v^\star$ | `110–165` | `masterFeasible`, `masterVal`, `geoffrionFeasible`, `geoffrionVal`, `closedGeoffrionFeasible`, `closedGeoffrionVal`, `IsClosedGeoffrionOptimal`, `dualFun`, `lagrangianVal` |
| Classical Geoffrion's Theorem | `167–169` | `geoffrion_classical`, `geoffrion_classical_of_finite`, `geoffrion_classical_of_rationalPolyhedron` |
| Example 1.1 (`ex:ex1`, `eq:ex1`) & closure remark | `175–201` | `ex1_lagrangianVal_eq_bot`, `ex1_convexHull_eq`, `ex1_geoffrionVal_eq`, `ex1_lagrangianVal_lt_geoffrionVal`, `ex1_closure_convexHull_eq`, `ex1_lagrangianVal_eq_closedGeoffrionVal` |
| Example 1.2 (`ex:ex2`, `eq:ex2`, `eq:inters`) | `208–253` | `ex2P_eq_halfspacePolyhedron`, `ex2_lagrangianVal_eq`, `ex2_closure_convexHull_P1`, `ex2_closure_convexHull_P2_eq_convexHull`, `ex2_recessionCone_P2_eq_P1`, `ex2_inters_literal_ne`, `ex2_closedGeoffrionFeasible_eq`, `ex2_closedGeoffrionVal_eq`, `ex2_lagrangianVal_lt_closedGeoffrionVal` |
| Proposition 1.1 (`prop:slater`) | `264–266, 329–331` | `geoffrion_of_slater` |
| Theorem 1.2 (`thm:loc-poly`) | `275–277, 337–346` | `geoffrion_of_locallyPolyhedral` |
| Parabolic non-polyhedral example | `278–279` | `isLocallyPolyhedral_closure_convexHull_parabolicIntSet`, `parabolicIntSet_ne_polyhedron_inter_intPoints` |
| Theorem 1.3 (`thm:dim2`) | `285–287, 364–366` | `geoffrion_of_dim_le_two` |
| Theorem 1.4 (`thm:rationa-constr`) | `303–305, 372–394` | `geoffrion_of_rational_single_row` |
| Proposition 2.1 (`prop:ineq`) | `315–324` | `lagrangianVal_le_closedGeoffrionVal_and_le_geoffrionVal` |
| Lemma 2.2 (`lem:local2`) & Klee's theorem | `352–360` | `extremePoints_closure_convexHull_subset`, `isLocallyPolyhedral_closure_convexHull_of_dim_two`, `isLocallyPolyhedral_closure_convexHull_of_le_two` |
| Example 3.1 (`eq:ex3`) | `487–502` | `ex3_closure_convexHull_eq`, `ex3_separating_hyperplane_eq_smul`, `ex3_no_rational_separating_hyperplane`, `ex3_lagrangianVal_eq_closedGeoffrionVal_eq_geoffrionVal` |
