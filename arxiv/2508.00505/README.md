# A Variant of Non-uniform Cylindrical Algebraic Decomposition for Real Quantifier Elimination

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Jasper Nalbach and Erika Ábrahám, *"A Variant of Non-uniform Cylindrical Algebraic Decomposition for Real Quantifier Elimination"* (`arXiv:2508.00505`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using `Mathlib` and `TauCeti`'s Collins projection, delineability, and signed-subresultant root-counting infrastructure.

## Source & Attribution

- **Title**: *A Variant of Non-uniform Cylindrical Algebraic Decomposition for Real Quantifier Elimination*
- **Author(s)**: Jasper Nalbach, Erika Ábrahám
- **Copyright**: Copyright © 2025 Jasper Nalbach, Erika Ábrahám
- **Source**: https://arxiv.org/abs/2508.00505 (`arXiv:2508.00505v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse (`Mathlib` & `TauCeti`)

This formalization builds directly on canonical upstream libraries rather than duplicating them:
- `TauCeti.Geometry.RealAlgebraic.Projection.Delineability`: `TauCeti.SignInvariant`, `TauCeti.Delineation`, `Finset.collinsProjection`, `TauCeti.nonempty_delineation_of_signInvariant_collinsProjection`, and `MvPolynomial.finSuccEquiv'`.
- `TauCeti.Geometry.RealAlgebraic.Sturm.Subresultant` & `TauCeti.Geometry.RealAlgebraic.Sturm.RootCounting`: signed subresultant polynomial remainder sequences and real root counting (`Polynomial.card_roots_toFinset_eq_permanencesMinusVariations_signedPsc`, `card_roots_toFinset_comp_C_sub_X_sq`) for proving rational semialgebraicity of indexed-root fibers.
- `Mathlib`: `MvPolynomial`, `Polynomial`, `SignType`, `Set.IsConnected`, `connectedComponentIn`, `OrdConnected`, and `JoinedIn`.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2508_00505` and are re-exported by `Papers/arxiv_2508_00505.lean`:

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Core definitions for Sections 2–4: polynomial evaluation/embedding/specialization, real roots, `maxSignInvariantCell` (`C(P, s)`), `QFFormula`, `PrenexFormula`, `IsImplicant`, CAD/CAlC, `IsLocallyCylindrical`, `IndexedRootExpr`, `SymbolicInterval`, `SymbolicBox`, `IsNuCAD`, `IsNuCADOver`, and `NuCADNode`/`NuCADTree`. |
| `Semialgebraic.lean` | Boolean closure of `IsQSemialgebraic`, rational signed-subresultant root-counting semialgebraicity, and `isQSemialgebraic_extSet` / `isQSemialgebraic_boxSet`. |
| `Implicants.lean` | Algorithm 4 (`chooseEnclosingCell`), implicant truth-invariance, Example 2.1, and Formalization Note #1 (`not_isMinimalCoveringLiteral`). |
| `NuCADStructure.lean` | Structural lemmas and base-cell restriction theorems for `IsNuCAD`, `IsNuCADAbove`, `IsNuCADOver`, and `IsNuCADAboveOver`. |
| `SingleCell.lean` | Algorithms 1–3 (`constructCell`, `constructCellInBox`, `chooseInterval`, `collinsCellProjection`) via `TauCeti` delineability, and Formalization Note #2 (`chooseInterval_literal_spec_false`). |
| `CollinsTower.lean` | Collins-closed finite polynomial towers (`PolyTower`), finite `towerCAD`, rational semialgebraicity of `C(P, s)` (`isQSemialgebraic_maxSignInvariantCell`), and the strictly decreasing termination measure `fiberCellCount`. |
| `Splitting.lean` | Algorithm 5 box-splitting loop (`splitInterval`, `splitBox`, `splitBox_spec`) with semantic root-value comparison (Formalization Note #5). |
| `NuCAD.lean` | Algorithm 5 Version B (`nucadFullOver`) and Version A (`nucadFullQF`) with unconditional well-founded termination and soundness, plus Formalization Note #3 (`not_isLocallyCylindrical_maxSignInvariantCell_exterior`). |
| `QuantifierElim.lean` | Maximal quantifier-block peeling (`peelSameQuant`), Algorithm 7 (`nucadQuantifier`, Formalization Note #4), Algorithm 6 (`nucadRecurse`), Section 4 full prenex NuCAD (`nucadFullPrenex`, `nucadFullFreeSpace`), and headline decision & real quantifier elimination theorems. |
| `Postprocess.lean` | Appendix A.1 Algorithm 8 (`splitIntervalImproved`, `splitBoxImproved`), Appendix A.2 post-processing and dual-polarity encoding (`mergeAdjacent`, `collapseUniform`, `trueSet_eq_compl_falseSet`, `nucad_encode_true_and_neg_false`), and concrete non-degenerate witnesses. |

## Paper-to-Lean Inventory

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2508_00505` |
| :--- | :--- |
| Section 2.1 preliminaries, `C(P, s)`, partial eval (`main.tex:389-418`) | `evalQ`, `polyLevel`, `maxSignInvariantCell`, `QFFormula`, `PrenexFormula`, `QFFormula.partialEval`, `PrenexFormula.partialEval`, `TruthInvariant` |
| Definition 2.1: Implicant (`main.tex:422-428`) | `IsImplicant`, `IsImplicant.truthInvariant_maxSignInvariantCell` |
| Example 2.1 (`main.tex:430-436`) | `example_2_1_univariate`, `example_2_1_bivariate` |
| Definition 2.2: Cell, semialgebraic, decomposition, CAD (`main.tex:443-449`) | `IsCell`, `IsQSemialgebraic`, `IsDecompositionOf`, `IsCylindricalOver`, `IsPaperCAD`, `IsSignInvariantFor` |
| Definition 2.3: Covering, minimal covering, CAlC (`main.tex:498-503`) | `IsCovering`, `IsMinimalCovering`, `IsCylindricalCovering`, `IsCAlC`, `IsTruthInvariantFor`; note #1 `not_isMinimalCoveringLiteral` |
| Definition 2.4: Locally cylindrical (`main.tex:516-518`) | `IsSectionOrSector`, `IsLocallyCylindrical`, `IsLocallyCylindricalAbove` |
| Definition 2.5: Indexed root expressions & symbolic intervals (`main.tex:523-532`) | `IndexedRootExpr`, `LowerBound`, `UpperBound`, `SymbolicInterval`, `extSet`, `SymbolicBox`, `SymbolicBox.boxSet` |
| Algorithm 1: `construct_cell` (`main.tex:535-547`) | `constructCell`, `constructCell_spec`, `constructCellInBox`, `constructCellInBox_spec` |
| Algorithm 2: `choose_interval` (`main.tex:549-572`) | `chooseInterval`, `chooseInterval_fiber_eq_connectedComponent`, `chooseInterval_eq_maxSignInvariantCell_one`; note #2 `chooseInterval_literal_spec_false` |
| Algorithm 3: `compute_cell_projection` (`main.tex:574-580`) | `collinsCellProjection`, `collinsCellProjection_spec` |
| Definition 3.1: Non-uniform CAD (`main.tex:632-635`) | `IsNuCAD`, `IsNuCADAbove`, `example_nucad_noncylindrical_witness` |
| Definition 3.2: NuCAD data structure (`main.tex:651-653`) | `NuCADNode`, `NuCADBranches`, `NuCADTree`, `NuCADNode.denoteLabeledCells`, `NuCADNode.denoteCells`, `NuCADNode.trueSet`, `NuCADNode.falseSet`, `NuCADNode.RepresentsTruth` |
| Algorithm 4: `choose_enclosing_cell` (`main.tex:787-792`) | `canonicalImplicant`, `chooseEnclosingCell`, `chooseEnclosingCell_spec` |
| Algorithm 5 (Version A & B): `nucad_full` (`main.tex:799-856`) | `splitInterval`, `splitBox`, `splitBox_spec`, `nucadFullOver`, `nucadFullOver_spec`, `nucadFullOver_isNuCADOver`, `nucadFullQF`, `nucadFullQF_spec`; note #3 `not_isLocallyCylindrical_maxSignInvariantCell_exterior` |
| Algorithm 6: `nucad_recurse` (`main.tex:898-918`) | `peelSameQuant`, `nucadRecurse`, `nucadRecurse_spec` |
| Algorithm 7: `nucad_quantifier` (`main.tex:923-964`) | `QuantBoxOutcome`, `nucadQuantifier`, `nucadQuantifier_spec`, `quantBoxOutcome_univ_iff` |
| Definition 4.1: NuCAD over a cell (`main.tex:970-972`) | `IsNuCADOver`, `IsNuCADAboveOver`, `IsNuCADAboveOver.to_isNuCADOver`, `example_nucad_over_witness` |
| Section 4 main results: decision & quantifier elimination (`main.tex:966-979`) | `nucadFullPrenex`, `nucadFullFreeSpace`, `nucad_decide_sentence`, `nucad_decide_sat`, `nucad_quantifier_elimination`, `example_qe_parabola` |
| Appendix A.1 Algorithm 8: Improved splitting (`main.tex:1069-1100`) | `splitIntervalImproved`, `splitIntervalImproved_length_le`, `splitIntervalImproved_partition`, `splitBoxImproved`, `splitBoxImproved_length_le` |
| Appendix A.2: Post-processing & dual-polarity encoding (`main.tex:1103-1113`) | `mergeAdjacent`, `extSet_union_mergeAdjacent`, `NuCADNode.uniformLabel`, `NuCADNode.collapseUniform`, `collapse_uniform_preserves_semantics`, `trueSet_eq_compl_falseSet`, `nucad_encode_true_and_neg_false` |

## Formalization Notes

All five items below are minor presentation discrepancies in `arXiv:2508.00505` whose mathematical intent is clear and smoothly repaired; every repair is formally verified, and the three disprovable literal statements carry compiling counterexample theorems under standard Lean axioms.

1. **Definition 2.3 — non-strict subset in minimal covering (`main.tex:500`, `arXiv:2508.00505`)**:
   The text defines a covering $D$ to be minimal if there is no covering $D' \subseteq D$ (non-strict inclusion), which is vacuously unsatisfiable by taking $D' = D$. We formalize the literal statement as `IsMinimalCoveringLiteral`, prove `Papers.arxiv_2508_00505.not_isMinimalCoveringLiteral` (`∀ D, ¬ IsMinimalCoveringLiteral D`), and formalize the intended proper-subset definition `IsMinimalCovering` (`¬ ∃ D', D' ⊂ D ∧ IsCovering D'`) together with non-vacuity witnesses `isMinimalCovering_singleton_univ` and `isMinimalCovering_three_cells_real`.

2. **Algorithm 2 (`choose_interval`) — disconnected vertical fibers of `C(P, s)` (`main.tex:554`, `arXiv:2508.00505`)**:
   The output specification of Algorithm 2 writes $s_{[i-1]} \times I = s_{[i-1]} \times \{r \in \mathbb{R} \mid (s_{[i-1]}, r) \in C(P, s)\}$. For $i \ge 2$, the vertical slice of a connected sign-invariant cell $C(P, s)$ over $s_{[i-1]}$ can be disconnected: for $P = \{x_1^2 + x_2^2 - 1\}$ and $s = (0, 2)$, $C(P, s) = \{x_1^2 + x_2^2 > 1\}$ has vertical fiber $(-\infty, -1) \cup (1, \infty)$ over $x_1 = 0$, which cannot equal any single symbolic interval. We prove this obstruction in `Papers.arxiv_2508_00505.chooseInterval_literal_spec_false`, and prove the intended single-connected-component specification `chooseInterval_fiber_eq_connectedComponent` (together with `chooseInterval_eq_maxSignInvariantCell_one` at $i = 1$, where the literal equation holds).

3. **Algorithm 5 Version B & Definition 4.1 — local cylindricity of `C(P, s)` (`main.tex:807-809, 970-972`, `arXiv:2508.00505`)**:
   Algorithm 5 Version B states that its output represents a NuCAD of $C(P, s) \times I_{i+1} \times \cdots \times I_{i'}$ over $C(P, s)$, while Definition 3.1 requires every cell of a NuCAD to be locally cylindrical at all coordinates down to level $1$. Because $C(P, s)$ itself need not be locally cylindrical when $i \ge 2$ — proved for $P = \{x_1^2 + x_2^2 - 1\}, s = (0, 2)$ in `Papers.arxiv_2508_00505.not_isLocallyCylindrical_maxSignInvariantCell_exterior` — `nucadFullOver_spec` proves the exact base-relative invariant `IsNuCADAboveOver base h (box.boxSet B)` for *every* connected rational-semialgebraic $B \subseteq C(P, s)$ containing $s$, and `nucadFullOver_isNuCADOver` upgrades this directly to full Definition 4.1 `IsNuCADOver` whenever $B$ is locally cylindrical (in particular at $i = 0$ and $i = 1$, or on any cell of `towerCAD`).

4. **Algorithm 7 (`nucad_quantifier`) — specification header and identifier shadowing (`main.tex:928, 949`, `arXiv:2508.00505`)**:
   The `\Output` line of Algorithm 7 states $\varphi(s') \equiv t$ for $s' \in C(P, s)$, although $\varphi$ has $i'$ free variables while $s' \in \mathbb{R}^i$, and line 949 reuses the identifier $Q$ for the subbox worklist while $Q \in \{\exists, \forall\}$ is the input quantifier. We distinguish the quantifier `Q` from the subbox list `Q_sub` and prove the exact asymmetric recursive invariant `QuantBoxOutcome` (`nucadQuantifier_spec`): early exits (lines 939 and 956) yield a global witness/counterexample over every $s' \in C(P, s)$, while exhaustive returns (line 963) certify truth invariance over the entire input box $B \times I_{i+1} \times \cdots \times I_{i'}$; specializing to the unbounded box yields the exact quantifier-block equivalence on $C(P, s)$ (`quantBoxOutcome_univ_iff`).

5. **Algorithm 5 & Algorithm 8 — semantic root-value comparison during splitting (`main.tex:834, 840, 1078, 1087`, `arXiv:2508.00505`)**:
   When checking $I'_j.l \neq I_j.l$ and $I'_j.u \neq I_j.u$, distinct polynomials in $P$ may define the same real root over the delineated base cell (so syntactic inequality of indexed root expressions would emit empty/degenerate subintervals). Our `splitInterval` (`LowerBound.sameVal` / `UpperBound.sameVal`) and `splitIntervalImproved` (`LowerBound.sameBound` / `UpperBound.sameBound`) compare bounds semantically at the sample prefix $r_{[j-1]}$, guaranteeing nonempty, pairwise-disjoint subboxes over the entire delineated base cell (`splitBox_spec`, `splitIntervalImproved_partition`).
