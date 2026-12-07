# A Cut-free Sequent Calculus for Basic Intuitionistic Dynamic Topological Logic

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2502.09456v1` by Amirhossein Akbar Tabatabai, Majid Alizadeh, and
Alireza Mahmoudian.

## Formalization Notes

- **Title**: *A Cut-free Sequent Calculus for Basic Intuitionistic Dynamic Topological Logic*
- **Author(s)**: Amirhossein Akbar Tabatabai, Majid Alizadeh, Alireza Mahmoudian
- **Version**: `arXiv:2502.09456v1` (2025-02-13)

None.

## Source & Attribution

- **Title**: *A Cut-free Sequent Calculus for Basic Intuitionistic Dynamic Topological Logic*
- **Author(s)**: Amirhossein Akbar Tabatabai, Majid Alizadeh, Alireza Mahmoudian
- **Copyright**: Copyright © 2025 Amirhossein Akbar Tabatabai, Majid Alizadeh, Alireza Mahmoudian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.09456 (`arXiv:2502.09456v1`); arXiv math.LO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, construction, lemma, theorem, corollary, and proof in `arXiv:2502.09456v1`
(Sections 1–6) is formalized in Lean 4 inside `namespace Papers.arxiv_2502_09456` and verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external
megatheorem axioms, no conditional conjecture hypotheses, and no formalization notes.

Algebraic and topological models are built directly on upstream `Mathlib` order and topology
structures (`SemilatticeInf`, `DistribLattice`, `BoundedOrder`, `HeytingAlgebra`, `Order.Frame`,
`FrameHom`, `GaloisConnection`, `TopologicalSpace`, `Continuous`, `TopologicalSpace.Opens`).

## Module Map & Results

| Module | Paper Section(s) | Main Formalized Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2502_09456/NablaAlgebra.lean` | Section 1 | `NablaAlgebra` ($\nabla$ monotone and preserving $\bot$ and $\vee$, adjoint to $\to$ via $\nabla c \wedge a \le b \iff c \le a \to b$), normality (`NablaAlgebra.IsNormal`), dynamic locales (`NablaAlgebra.ofFrameHom`), dynamic topological systems $(X, f)$ on `TopologicalSpace.Opens X` (`NablaAlgebra.ofContinuousMap`), Heyting/trivial examples, and `NablaAlgebra.boolNotNablaAlgebra`. |
| `Papers/arxiv_2502_09456/Syntax.lean` | Sections 2, 3.3, 4 | Formulas of $\mathcal{L}$ (`Formula`) and the Heyting-implication-free fragment $\mathcal{L}_*$ (`FormulaStar`), iterated $\nabla^n$, $\Box A := \top \to A$, finite/multiset conjunctions and disjunctions (`bigConj`, `multisetConj`), $\nabla$-subformulas (`Formula.IsNablaSubformula`), modal variants (`Formula.IsVariant`, `FormulaStar.IsVariant`), single-conclusion sequents (`Sequent`, `SequentStar`), and formula rank (`Formula.rank`). |
| `Papers/arxiv_2502_09456/Calculi.lean` | Sections 2, 3 | Proof trees and height-indexed/assumption-relative derivability for $\mathbf{STL(N, H)}$ (`STLNHTree`), $\mathbf{STL(N)}$ (`STLNTree`), cut-free $\mathbf{iK_d}$ (`IKdTree`) and $\mathbf{iK_{d*}}$ (`IKdStarTree`), cut-extended $\mathbf{iK_d^+}$ (`IKdPlusTree`) and $\mathbf{iK_{d*}^+}$ (`IKdStarPlusTree`), the logics $\mathsf{iK_d}$ (`ikdLogic`) and $\mathsf{iK_{d*}}$ (`ikdStarLogic`), and simulation with the modal calculus $\mathbf{STL(N, H)}_\Box$. |
| `Papers/arxiv_2502_09456/Semantics.lean` | Section 2 | Algebraic and dynamic-topological valuation semantics and soundness (`STLNHProves.sound`, `STLNProves.sound`, `IKdPlusProves.sound`, `IKdProves.sound`, `IKdStarPlusProves.sound`, `IKdStarProves.sound`), plus unprovability of $p \Rightarrow \nabla p$ (`not_ikdProves_atom_imp_nabla_atom`). |
| `Papers/arxiv_2502_09456/BasicProperties.lean` | Section 3, 3.1 | Lemma 1 (generalized identity, $\nabla$-modus ponens, $\nabla\Box$-left, $\Box$-monotonicity, $\Box$-right-implication), non-existence of a cut-free $\mathbf{STL(N, H)}$-proof of $\nabla(p \vee q) \Rightarrow \nabla p \vee \nabla q$ (`not_stlnhCutFree_nabla_or_distrib`), $\nabla$-analyticity (`IKdTree.memFormula_isNablaSubformula`), Lemma 2 (height-preserving conservativity `ikdStarProvesAt_iff_ikdProvesAt`), and Lemma 3 (`ikdProves_empty_imp_iff`, `not_ikdProves_imp_finset_none`). |
| `Papers/arxiv_2502_09456/InversionContraction.lean` | Section 3.1 | Lemma 4 (height-preserving inversion for $\wedge$, $\vee$, and $\supset$ on the left) and Theorem 5 (height-preserving admissibility of left contraction `ikdProvesAt_contract` and `ikdStarProvesAt_contract`). |
| `Papers/arxiv_2502_09456/CutElimination.lean` | Sections 4, 3.2 | Theorem 11 (generalized cut admissibility `ikdProves_genCut`), Theorem 6 (`ikdProves_cut`, `ikdStarProves_cut`), Lemma 7 ($\nabla^n$-distributivity in $\mathbf{STL(N, H)}$ and $\mathbf{STL(N)}$), Theorem 8 (`stlnhProves_iff_ikdProves`, `stlnProves_iff_ikdStarProves`), and Corollary 9 (`ikdLogic_eq_logicOf_ikdProves`, `ikdStarLogic_eq_setOf_ikdStarProves`, `mem_ikdStarLogic_iff_toFormula_mem_ikdLogic`). |
| `Papers/arxiv_2502_09456/DeductionTheorem.lean` | Section 3.3 | Theorem 10 (variant-based deduction theorem `ikdPlusProvesFrom_singleton_iff` and `ikdStarPlusProvesFrom_singleton_iff`, alongside multiset forms and `not_ikdStarProves_atom_imp_nabla_atom`). |
| `Papers/arxiv_2502_09456/VisserRules.lean` | Section 5 | Theorems 12–17: disjunctive Visser's rules (`disjunctive_visser_ikdLogic`, `disjunctive_visser_ikdStarLogic`), Theorem 14 disjunction property (`disjunction_property_ikdLogic`, `disjunction_property_ikdStarLogic`), implicative Visser's rules (`implicative_visser_ikdLogic`, `implicative_visser_ikdStarLogic`), and Heyting implicative Visser's rules (`heyting_implicative_visser_ikdLogic`). |
| `Papers/arxiv_2502_09456/Interpolation.lean` | Section 6 | Definition 5 (`HasCraigInterpolation`), Theorem 18 (Maehara-style sequent interpolation `ikdProves_craig_interpolation` and `hasCraigInterpolation_ikdLogic`), and Theorem 19 (deductive interpolation `ikdPlus_deductive_interpolation` for $\mathbf{iK_d^+}$). |
| `Papers/arxiv_2502_09456.lean` | All | Top-level umbrella module exporting `Papers.arxiv_2502_09456`. |
