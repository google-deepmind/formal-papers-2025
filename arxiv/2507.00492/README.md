# Formalization of `arXiv:2507.00492`: Infinite-Dimensional Pre-Lie Bialgebras via Affinization of Pre-Novikov Bialgebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Infinite-dimensional pre-Lie bialgebras via affinization of pre-Novikov bialgebras*
- **Author(s)**: Yue Li, Yanyong Hong
- **Copyright**: Copyright © 2025 Yue Li, Yanyong Hong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.00492 (`arXiv:2507.00492v1`, `Aff-pre-Nov-bialgebra-Li-Hong-7-1.tex`); arXiv math.RA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, algebraic and coalgebraic constructions, bialgebra characterizations, Yang–Baxter and $S$-equation results, and finite- and infinite-dimensional witnesses from `Aff-pre-Nov-bialgebra-Li-Hong-7-1.tex` (`arXiv:2507.00492v1`) are formalized and proved in Lean 4 (`Papers.arxiv_2507_00492`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms. Every declaration lives in `namespace Papers.arxiv_2507_00492`, reusing canonical upstream carriers (`LeftPreLieRing`/`Algebra`, `LieAdmissibleRing`/`Algebra`, `LeftNovikovRing`/`Algebra`, `RightNovikovRing`/`Algebra`, `LinearMap.IsLeftSymmetric`, `LaurentPolynomial`, `DirectSum.Decomposition`, `SetLike.GradedMul`, `LinearMap.BilinForm`, `Module.Dual`).

## Formalization Notes

1. **Nontriviality hypothesis in Proposition 3.14**: In `isQuadraticPreLieMul_inducedPreLieMul_iff` and `isQuadraticPreLie_inducedPreLie_iff` (`QuadraticPreLie.lean`), we include the hypothesis `[Nontrivial A]`. When $A = 0$, the product bilinear form on $A \otimes B$ vanishes identically and is vacuously skew-symmetric and invariant even if the form on $B$ is not symmetric, so nontriviality of $A$ is required to exclude this degenerate counterexample to the converse direction.
2. **Completed right Novikov co-dialgebras and convergence (Definition 2.12, Theorem 2.17)**: In the third and fourth axioms of a completed right Novikov co-dialgebra (Definition 2.12), the source preprint has a typographical slip writing $(\mathrm{id}\mathbin{\widehat{\otimes}}\Delta_\alpha(b))$ with an unbound argument $b$; we formalize this as $(\mathrm{id}\mathbin{\widehat{\otimes}}\Delta_\alpha)$ (`IsCompletedRightNovikovCodialgebra` in `CompletedCoalgebra.lean`), matching the proof of Theorem 2.17. Furthermore, to ensure that iterated completed coproducts converge to finite sums in each homogeneous tridegree, we make explicit the row-and-column finiteness condition `IsRowColFinite` (`IsCompletedCoproduct`).
3. **Symmetry in Definition 3.15 and completed tensors in Proposition 4.6**: In `IsQuadraticRightNovikov` (`PreNovikovBialgebra.lean`, Definition 3.15), we explicitly include the symmetry condition `form.IsSymm` on the nondegenerate bilinear form, matching Remark 3.16 and Definition 3.17. In Proposition 4.6 (`CompletedSEquation.lean`), we formalize the coboundary construction in the completed setting using `CompletedTensor` ($r \in L \mathbin{\widehat{\otimes}} L$ and $\delta : L \to L \mathbin{\widehat{\otimes}} L$, `completedPreLieCoboundary` / `isCompletedPreLieBialgebra_completedPreLieCoboundary`), aligning with Proposition 4.7, together with the finite-dimensional specialization (`preLieCoboundary` / `isPreLieBialgebra_preLieCoboundary`).

## Module Architecture

The top-level entry module is [`Papers/arxiv_2507_00492.lean`](Papers/arxiv_2507_00492/), importing 15 leaf modules:

| Module | Source Coverage | Key Contents |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2507_00492/Defs.lean) | Sec. 2.1–2.2 (Def. 2.1–2.6, Prop. 2.2, Ex. 2.7, Def. 2.11–2.14) | `PreNovikovRing`, `PreNovikovAlgebra`, `AssocNovikov`, `RightNovikovDialgebraRing`, `DialgebraOfRightNovikov`, `tensorGrading`, `LaurentRightNovikov`, finite-dim coalgebra predicates |
| [`AlgebraAffinization.lean`](Papers/arxiv_2507_00492/AlgebraAffinization.lean) | Thm. 1.1, Thm. 2.8, Thm. 2.10 | Balinsky–Novikov Lie affinization, `InducedPreLie`, `InducedPreLieRightNovikov`, Laurent pre-Lie affinization `iff` characterization |
| [`PreNovikovBialgebra.lean`](Papers/arxiv_2507_00492/PreNovikovBialgebra.lean) | Sec. 3.1 (Def. 3.1–3.9, Ex. 3.2, Prop. 3.4, Prop. 3.8, Def. 3.15) | `IsPreNovikovBialgebra`, `TwoDimPreNovikov`, quasi-Frobenius/quadratic pre-Novikov algebras, double construction equivalence, `IsPreLieBialgebra`, `IsQuadraticRightNovikov` |
| [`CompletedCoalgebra.lean`](Papers/arxiv_2507_00492/CompletedCoalgebra.lean) | Sec. 2.2 (Def. 2.12–2.14, Ex. 2.16, Thm. 2.17, Thm. 2.18) | Coalgebra duality, `CompletedTensor`, `IsRowColFinite`, `bullet2`/`bullet3`, `laurentCompletedCoproduct`, `inducedCompletedCoproduct`, Laurent coalgebra affinization |
| [`QuadraticPreLie.lean`](Papers/arxiv_2507_00492/QuadraticPreLie.lean) | Sec. 3.1 (Prop. 3.10, Def. 3.11, Rem. 3.12, Prop. 3.13, Prop. 3.14, Rem. 3.16) | Symplectic & para-Kähler Lie algebras, quadratic pre-Lie algebras, para-Kähler double equivalence, tensor quadratic pre-Lie & dialgebra obstruction |
| [`QuadraticRightNovikov.lean`](Papers/arxiv_2507_00492/QuadraticRightNovikov.lean) | Sec. 3.2 (Def. 3.17, Ex. 3.18–3.19, Lem. 3.20) | `IsQuadraticGradedRightNovikov`, `completedPair2`/`completedPair3`, `laurentRightNovikovBilinForm`, `TwoDimQuadRightNovikov`, `dualCompletedCoproduct`, helper identities |
| [`CompletedPreLieBialgebra.lean`](Papers/arxiv_2507_00492/CompletedPreLieBialgebra.lean) | Sec. 3.2 (Def. 3.21, Thm. 3.22) | `IsCompletedPreLieBialgebra`, residual tensors `lfdRes1`–`lfdRes8`, tensor compatibility expansions |
| [`CompletedBialgebra.lean`](Papers/arxiv_2507_00492/CompletedBialgebra.lean) | Sec. 3.2 (Thm. 3.22, Ex. 3.23) | `inducedPreLieCompletedCoproduct`, general forward & Laurent `iff` pre-Lie bialgebra affinization, 2D Laurent & 4D finite-dim bialgebra witnesses |
| [`PreNovikovYangBaxter.lean`](Papers/arxiv_2507_00492/PreNovikovYangBaxter.lean) | Sec. 4 (Def. 4.1, Prop. 4.2, Ex. 4.5) | Tensor-leg operators, `IsPreNovikovYBESolution`, `coboundaryAlpha`/`coboundaryBeta`, `isPreNovikovBialgebra_coboundary`, `FourDimPreNovikov`, `fourDimR` |
| [`CompletedSlotOps.lean`](Papers/arxiv_2507_00492/CompletedSlotOps.lean) | Sec. 4 | `IsSymmCompletedTensor`, `IsShiftSupported`, graded-shift slot multiplications `completedSlot1OfShift`–`completedSlot3OfShift` and swap identities |
| [`CompletedSlots.lean`](Papers/arxiv_2507_00492/CompletedSlots.lean) | Sec. 4 (Def. 4.3) | `IsCompletedSEquationSolution`, `IsPreLieSEquationSolution`, transport equivalence, `bullet2`/`bullet3` slot factorization |
| [`CanonicalCasimir.lean`](Papers/arxiv_2507_00492/CanonicalCasimir.lean) | Sec. 4 (Thm. 4.4) | `dualBasisCasimir`, `canonicalCasimir`, concrete Laurent & 2D Casimirs, triple-tensor & coproduct Casimir identities |
| [`CompletedSEquation.lean`](Papers/arxiv_2507_00492/CompletedSEquation.lean) | Sec. 4 (Prop. 4.6) | `completedPreLieCoboundary`, `isCompletedPreLieBialgebra_completedPreLieCoboundary`, `preLieCoboundary`, `isPreLieBialgebra_preLieCoboundary` |
| [`AffineYangBaxter.lean`](Papers/arxiv_2507_00492/AffineYangBaxter.lean) | Sec. 4 (Thm. 4.4) | `inducedCasimirTensor`, `isCompletedSEquationSolution_inducedCasimirTensor`, `laurentInducedCasimir`, `isCompletedSEquationSolution_laurentInducedCasimir_iff` |
| [`CoboundarySquare.lean`](Papers/arxiv_2507_00492/CoboundarySquare.lean) | Sec. 4 (Ex. 4.5, Prop. 4.7) | `fourDimLaurentR`, `eightDimS`, `isPreLieBialgebra_eightDimS`, `completedPreLieCoboundary_inducedCasimirTensor_eq`, `prop_4_7_commutative_square` |

## Theorem-by-Theorem Mapping

| Paper Result | Source Location | Primary Lean Declarations |
| :--- | :--- | :--- |
| Thm. 1.1 (Balinsky–Novikov Lie affinization) | L293–303 | `isLieBracket_novikovAffineBracket_iff`, `isLieBracket_novikovAffineBracket_mul_iff` |
| Def. 2.1, Prop. 2.2 (Pre-Novikov & assoc. Novikov) | L373–391 | `PreNovikovRing`, `PreNovikovAlgebra`, `circ_assoc_symm`, `circ_right_comm`, `AssocNovikov` |
| Def. 2.3–2.4, Rem. 2.5, Def. 2.6, Ex. 2.7 (Dialgebras, gradings, Laurent) | L399–436 | `RightNovikovDialgebraRing`, `DialgebraOfRightNovikov`, `tensorGrading`, `LaurentRightNovikov` |
| Thm. 2.8 (Induced pre-Lie algebra on `A ⊗ B`) | L439–520 | `isLeftSymmetric_inducedPreLieMulOfMaps`, `InducedPreLie`, `InducedPreLieRightNovikov` |
| Thm. 2.10 (Laurent pre-Lie affinization characterization) | L526–618 | `isGradedPreLie_inducedPreLieMul_laurent_iff`, `isGradedPreLie_inducedPreLieMul_laurentRightNovikov_iff` |
| Def. 2.11–2.12, Rem. 2.13, Def. 2.14, Rem. 2.15 (Coalgebras) | L621–719 | `IsPreNovikovCoalgebra`, `IsCompletedRightNovikovCodialgebra`, `IsCompletedRightNovikovCoalgebra`, `IsCompletedPreLieCoalgebra`, `IsPreLieCoalgebra` |
| Ex. 2.16 (Laurent completed coproduct) | L721–728 | `laurentCompletedCoproduct`, `isCompletedRightNovikovCoalgebra_laurentCompletedCoproduct` |
| Thm. 2.17 (Induced completed pre-Lie coalgebra) | L737–816 | `inducedCompletedCoproduct`, `isCompletedPreLieCoalgebra_inducedCompletedCoproduct` |
| Thm. 2.18 (Laurent coalgebra affinization characterization) | L820–944 | `isCompletedPreLieCoalgebra_inducedCompletedCoproduct_laurent_iff`, `isCompletedPreLieCoalgebra_inducedCompletedCoproduct_laurentRightNovikov_iff` |
| Def. 3.1, Ex. 3.2 (Pre-Novikov bialgebras & 2D example) | L954–987 | `IsPreNovikovBialgebra`, `twoDimAlpha`, `twoDimBeta`, `isPreNovikovBialgebra_twoDim` |
| Def. 3.3, Prop. 3.4, Def. 3.5–3.6, Rem. 3.7, Prop. 3.8 (Double construction) | L989–1048 | `IsQuasiFrobeniusNovikov`, `IsQuadraticPreNovikov`, `IsDoubleQuasiFrobeniusNovikov`, `isLeftNovikovMul_doubleNovikovMul_iff`, `isPreNovikovBialgebra_iff_exists_doubleQuasiFrobeniusNovikov` |
| Def. 3.9, Prop. 3.10, Def. 3.11, Rem. 3.12, Prop. 3.13 | L1062–1122 | `IsPreLieBialgebra`, `LinearMap.IsSymplecticLieAlgebra`, `LinearMap.chuProduct`, `IsQuadraticPreLie`, `isPreLieBialgebra_iff_paraKahlerDouble`, `isPreLieBialgebra_iff_exists_paraKahlerBracket` |
| Prop. 3.14, Def. 3.15, Rem. 3.16 (Tensor quadratic pre-Lie) | L1128–1209 | `isQuadraticPreLie_inducedPreLie_iff`, `IsQuadraticRightNovikov`, `dialgebraFourEqs_iff_eq_and_quadratic`, `isQuadraticPreLie_inducedPreLieRightNovikov` |
| Def. 3.17, Ex. 3.18–3.19, Lem. 3.20 (Quadratic graded right Novikov) | L1239–1303 | `IsQuadraticGradedRightNovikov`, `isQuadraticGradedRightNovikov_laurentRightNovikov`, `isQuadraticRightNovikov_twoDimQuadBilinForm`, `dualCompletedCoproduct` |
| Def. 3.21, Thm. 3.22, Ex. 3.23 (Bialgebra affinization) | L1319–1524 | `IsCompletedPreLieBialgebra`, `isCompletedPreLieBialgebra_induced`, `isCompletedPreLieBialgebra_laurentRightNovikov_iff`, `isCompletedPreLieBialgebra_twoDim_laurentRightNovikov`, `isPreLieBialgebra_twoDim_twoDimQuad` |
| Def. 4.1, Prop. 4.2 (p-NYBE & coboundary pre-Novikov bialgebra) | L1539–1555 | `IsPreNovikovYBESolution`, `coboundaryAlpha`, `coboundaryBeta`, `isPreNovikovBialgebra_coboundary` |
| Def. 4.3, Thm. 4.4 (Completed `S`-equation & p-NYBE affinization) | L1566–1694 | `IsCompletedSEquationSolution`, `inducedCasimirTensor`, `isCompletedSEquationSolution_inducedCasimirTensor`, `isCompletedSEquationSolution_laurentInducedCasimir_iff` |
| Ex. 4.5 (4D pre-Novikov, Laurent & 8D `S`-equation witnesses) | L1696–1711 | `fourDimR`, `fourDimLaurentR`, `eightDimS`, `isPreLieBialgebra_eightDimS`, `preLieCoboundary_eightDimS_e₄_x` |
| Prop. 4.6 (Coboundary completed pre-Lie bialgebra) | L1716–1725 | `completedPreLieCoboundary`, `isCompletedPreLieBialgebra_completedPreLieCoboundary`, `isPreLieBialgebra_preLieCoboundary` |
| Prop. 4.7 (Commutative coboundary square) | L1730–1795 | `completedPreLieCoboundary_inducedCasimirTensor_eq`, `prop_4_7_commutative_square` |
