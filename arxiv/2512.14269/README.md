# More is Less: Adding Polynomials for Faster Explanations in NLSAT

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Valentin Promies, Jasper Nalbach, Erika Ábrahám, and Paul Wagner, *More is Less: Adding Polynomials for Faster Explanations in NLSAT* (`arXiv:2512.14269`).

All definitions, algorithms, correctness and termination theorems, sharpness counterexamples, approximation variants, and concrete non-degenerate witnesses are formalized in `namespace Papers.arxiv_2512_14269` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on top of `Mathlib` and `TauCeti` semialgebraic/CAD carriers.

## Source & Attribution

- **Title**: *More is Less: Adding Polynomials for Faster Explanations in NLSAT*
- **Author(s)**: Valentin Promies, Jasper Nalbach, Erika Ábrahám, Paul Wagner
- **Copyright**: Copyright © 2025 Valentin Promies, Jasper Nalbach, Erika Ábrahám, Paul Wagner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.14269 (`arXiv:2512.14269v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2512_14269` | Top-level public re-export umbrella. |
| `Papers.arxiv_2512_14269.Defs` | Multivariate polynomials `Poly i := MvPolynomial (Fin i) ℚ`, indexed root expressions `IndexedRootExpr`, resultants, discriminants, Sylvester degree bounds, symbolic intervals and cells, Definition 1 (`IsSCCSolution`), Definition 2 (`IsDelineableOn`), and Definition 3 (`polyOrder`, `IsOrderInvariantOn`). |
| `Papers.arxiv_2512_14269.Delineability` | Variable-order bridge to `TauCeti` CAD lifting: truncation coefficients, analytic delineability from order-invariant discriminant/coefficients (`isDelineableOn_of_orderAt_discr_eq`), root-order invariance via resultants, and symbolic-interval lifting (`lift_symbolicInterval_correct`). |
| `Papers.arxiv_2512_14269.LevelwiseSCC` | Irreducible squarefree bases, interval selection, sound resultant selectors (`ResultantSelector`, `boundaryStarSelector`), Algorithm 1 (`levelwiseSCC` + `levelwiseSCC_correct`), Algorithm 2 (`apxSCC`), reduction `apxSCC_eq_levelwiseSCC_union`, Theorem 1 (`apxSCC_correct`), and maximal sign-invariant cell containment. |
| `Papers.arxiv_2512_14269.Termination` | NLSAT literals/clauses, cell negation clauses (`cellNegationLiterals_false_on_cell`), finite-basis fallback backends (`FiniteBasisBackend`, `IsLevelwiseExtension`, `levelwiseFiniteBasisBackendOne`), NLSAT transition system (`NLSATStep`, `NLSATRun`), Lemma 1 (`nlsat_apxSCC_terminates_iff`), and fixed-threshold termination (`terminates_of_fixedThreshold`). |
| `Papers.arxiv_2512_14269.Criteria` | Iterated Sylvester degree bounds (`levelDegreeBound`, `RespectsLevelDegreeAt`, `respectsLevelDegreeAt_apxSCC`), dynamic linear degree-threshold termination (`terminates_of_dynamicLinearCriteria`), Example 3 (`exists_nonterminating_apxSCC_run`), and unbounded-auxiliary-degree sharpness (`exists_nonterminating_unboundedAuxDeg_run`). |
| `Papers.arxiv_2512_14269.Variants` | Simple linear approach (`linearPoly`, resultant substitution identities, rational bit-size minimizer), first-order Taylor approximation (`taylorApproxReal`, `taylorApproxRat`), piecewise linear approximation (`pwlPiecePoly`, `pwlRootFn`), and roots outside the cell (`outsideRootSelector`, `outsideRootSelector_isSound`). |
| `Papers.arxiv_2512_14269.Examples` | Concrete non-degenerate 2D witnesses: two-way incomparability of `apx-scc` and `levelwise-scc` cells (`exists_apxSCC_not_subset_levelwiseSCC`), Examples 1–2 and strict under-approximation (`example_apxSCC_strict_underapprox`), and joint non-vacuity of the paper's `Dynamic` criterion `c = 1/5, d = 3` (`example_dynamicLinear_terminates`). |

Upstream `TauCeti` carriers and theorems reused directly include `TauCeti.SignInvariant`, `TauCeti.IsSemialgebraic`, `TauCeti.OrderAt`, `TauCeti.OrderInvariant`, `TauCeti.IsIrreducibleBasis`, `TauCeti.exists_analytic_delineation_of_orderAt_discr_eq`, `TauCeti.Delineation.ofProd`, `TauCeti.Delineation.isSemialgebraicStack`, and `TauCeti.isConnected_of_mem_stackCells`.

## Source-to-Lean Coverage

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2512_14269` |
| :--- | :--- |
| §2 Preliminaries: polynomials, real roots, indexed root expressions, resultants, discriminants, constraints (`main.tex:305–350`) | `Poly`, `realRoots`, `IsNullified`, `sortedRealRoots`, `IndexedRootExpr`, `irExp`, `polyResultant`, `polyDiscriminant`, `evalReal_polyResultant_eq_zero_of_common_root`, `RelOp`, `Constraint`, `QFNRAFormula`, `ExtendedConstraint` |
| §2.1 Definition 1 — Single Cell Construction (`main.tex:357–359`) & clause negation (`main.tex:355`) | `IsCell`, `IsSignInvariantOn`, `IsSignInvariantSet`, `IsSCCSolution`, `cellNegationLiterals_false_on_cell` |
| §2.1 Algorithm 1 — `levelwise-scc` (`algo:levelwise`, `main.tex:362–393`) | `squarefreeBasis`, `selectInterval`, `ResultantSelector`, `boundaryStarSelector`, `levelwiseProjection`, `levelwiseSCC`, `levelwiseSCC_correct` |
| §2.1 Definition 2 — Delineability (`main.tex:397–399`) | `IsDelineableOn`, `isDelineableOn_of_orderAt_discr_eq` |
| §2.1 Definition 3 — Order-invariance (`main.tex:401–404`) & McCallum lifting (`main.tex:405–410`) | `polyOrder`, `IsOrderInvariantOn`, `IsOrderInvariantOn.isSignInvariantOn`, `lift_symbolicInterval_correct` |
| §2.1 Example 1 (`ex:levelwise`, `main.tex:499–513`) & §3 Example 2 (`ex:apx`, `main.tex:627–641`) | `exPolyCircle`, `exPolyCubic`, `example_apxSCC_strict_underapprox` |
| §3 Sylvester degree bound (`main.tex:519`) & linear resultant substitution (`main.tex:525–527`) | `degreeOf_polyResultant_le`, `linearPoly`, `polyResultant_linearPoly_left`, `polyResultant_linearPoly_right`, `evalReal_polyResultant_linearPoly_left`, `degreeOf_polyResultant_linearPoly_le` |
| §3 Algorithm 2 — `apx-scc` (`algo:apx`, `main.tex:643–659`) | `ApxOracle`, `apxSCCWithQ`, `apxSCC`, `apxAddedPolys` |
| §3 Under-approximation & cell incomparability (`main.tex:661–663`, Fig. 2(c)) | `maximalSignInvariantCell`, `apxSCC_subset_maximalSignInvariantCell`, `apxSCC_ssubset_maximalSignInvariantCell`, `exists_apxSCC_not_subset_levelwiseSCC` |
| §3 Theorem 1 — Correctness (`main.tex:672–687`) | `apxSCC_eq_levelwiseSCC_union`, `apxSCC_correct` |
| §3.1 Example 3 — Non-Termination (`ex:incompleteness`, `main.tex:696–704, 778`) | `exists_nonterminating_apxSCC_run` |
| §3.1 Lemma 1 — Termination (`lem:termination`, `main.tex:785–787`) | `FiniteBasisBackend`, `IsLevelwiseExtension`, `NLSATState`, `NLSATStep`, `NLSATRun`, `nlsat_apxSCC_terminates_iff` |
| §3.1 Fixed-threshold termination (`main.tex:789–790`) | `terminates_of_fixedThreshold` |
| §3.1 Dynamic linear degree criterion (`main.tex:794–798`) & `Dynamic` parameters (`main.tex:978`) | `levelDegreeBound`, `RespectsLevelDegreeAt`, `respectsLevelDegreeAt_apxSCC`, `terminates_of_dynamicLinearCriteria`, `exists_nonterminating_unboundedAuxDeg_run`, `example_dynamicLinear_terminates` |
| §4 Simple Approach (`main.tex:807–814`) | `linearPoly`, `isDelineableOn_linearPoly`, `exists_rational_between_avoiding_roots`, `ratBitSize`, `exists_min_ratBitSize_between` |
| §4 Taylor Variant (`main.tex:817–837`) | `taylorApproxReal`, `eval_taylorApproxReal_at_shift`, `pderiv_taylorApproxReal_eq`, `taylorApproxRat`, `evalReal_taylorApproxRat_eq_zero`, `degInLast_taylorApproxRat`, `degreeOf_taylorApproxRat_le` |
| §4 Piecewise Linear Variant (`main.tex:838–862`) | `pwlPiecePoly`, `evalReal_pwlPiecePoly_left`, `evalReal_pwlPiecePoly_right`, `realRoots_pwlPiecePoly`, `degreeOf_pwlPiecePoly_le`, `pwlRootFn`, `continuous_pwlRootFn`, `evalReal_pwlPiecePoly_pwlRootFn` |
| §4 Roots Outside the Cell (`main.tex:936–942, 982`) | `outsideRootPairs`, `outsideRootSelector`, `outsideRootSelector_isSound`, `selectInterval_upper_preserved_of_outside_root` |

*(Section 5 `Experiments` evaluates empirical solver benchmarks on SMT-LIB `QF_NRA` and states no mathematical theorems; the mathematical specification of its `Dynamic` criterion `c = 1/5, d = 3` is witnessed in `example_dynamicLinear_terminates`.)*

## Formalization Notes

- **Positive slope in the dynamic linear degree criterion (`main.tex:794`, `arXiv:2512.14269`)**: Section 3.1 states the dynamic criterion *"we only add a polynomial if a cell boundary is defined by some $p \in P$ with $\operatorname{deg}_{x_j}[p] \geq c \cdot n_{\text{cells}} + d$, where $c, d \in \mathbb{Q}_{\geq 0}$"* and concludes that *"$c \cdot n_{\text{cells}} + d$ eventually exceeds the degree of the involved polynomials."* For $c = 0$, the threshold $c \cdot n_{\text{cells}} + d = d$ is constant rather than growing with $n_{\text{cells}}$, so termination does not follow at $c = 0$ (even with linear degree-1 auxiliary polynomials): `Papers.arxiv_2512_14269.exists_nonterminating_apxSCC_run` provides an explicit non-terminating NLSAT run under standard Lean axioms for $c = 0, d = 2$ (threshold $0 \cdot k + 2$), using `exPolyCircle` (degree $2 \ge 2$) at every approximated conflict while all inserted auxiliary polynomials have coordinatewise degree $\le 1$. Requiring strictly positive slope $0 < c$ together with a uniform degree bound $M$ on inserted auxiliary polynomials (explicitly noted at `main.tex:798`, with sharpness witnessed by `Papers.arxiv_2512_14269.exists_nonterminating_unboundedAuxDeg_run`) yields the sharp termination theorem `Papers.arxiv_2512_14269.terminates_of_dynamicLinearCriteria`, which covers the paper's `Dynamic` setting $c = 1/5, d = 3$ (`main.tex:978`, witnessed by `Papers.arxiv_2512_14269.example_dynamicLinear_terminates`).
