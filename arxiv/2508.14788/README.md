# An explicit construction of the Weyl module as a quotient of symmetric tensors by dual Garnir relations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Eoghan McDowell, *An explicit construction of the Weyl module as a quotient of symmetric tensors by dual Garnir relations* (`arXiv:2508.14788`), proved in full under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) over an arbitrary unital commutative ring $R$.

## Scope

Every definition, construction, lemma, proposition, theorem, example, and remark in the paper is formalized inside `namespace Papers.arxiv_2508_14788` on canonical `Mathlib` and `TauCeti` carriers (`YoungDiagram`, `Nat.Partition`, `Representation`, `Subrepresentation`, `Representation.IntertwiningMap`, `Representation.Equiv`, `PiTensorProduct`, `SymmetricPower`, `exteriorPower`), with no external axiomatized theorems or open-conjecture hypotheses.

One statement in an auxiliary group-theoretic lemma (Lemma 5.1(iii)) requires an additional subgroup-splitting hypothesis that holds automatically in the paper's application; see [Formalization Notes](#formalization-notes) for the exact statement, counterexample, and repair.

## Module Overview and Source Mapping

| Module | Paper sections / results | Key declarations |
| :--- | :--- | :--- |
| [`Tableaux.lean`](Papers/arxiv_2508_14788/Tableaux.lean) | §2.1–2.2, §2.6 (Young diagrams, tableaux, place actions, orders) | `Cell`, `Tableau`, `placeAct`, `RPP`, `CPP`, `rstab`, `RSSYT`, `CSYT`, `SSYT`, `RowEquiv`, `ColEquiv`, `ColLt`, `RowLt`, `stab_inf_prod_rowPermsIn_eq` |
| [`CosetReps.lean`](Papers/arxiv_2508_14788/CosetReps.lean) | Lemma 5.1 (i)–(iii) + erratum counterexample & repair | `IsRightTransversalIn`, `IsDoubleTransversalIn`, `isRightTransversalIn_doubleCoset`, `isRightTransversalIn_mul_of_le`, `isRightTransversalIn_commuting_prod`, `split_of_isRightTransversalIn_commuting_prod`, `cosetRep_commuting_prod_counterexample` |
| [`MultilinearSpaces.lean`](Papers/arxiv_2508_14788/MultilinearSpaces.lean) | §2.3–2.5 (symmetric/exterior powers, tabloids, `e`, `∧`, `ψ`) | `TensorSpace`, `SymPowerSpace`, `ExtPowerSpace`, `LowerSymPowerSpace`, `lowerSymPowerSubrep`, `polytabloidMap`, `wedgeMap`, `rowTabloidBasis`, `rsymBasis`, `colTabloidBasis`, `extPowerDualEquiv` |
| [`SchurEndofunctor.lean`](Papers/arxiv_2508_14788/SchurEndofunctor.lean) | Definition 1.1, §3 (polytabloids, Garnir relations, `∇^λ`, `Δ^λ`) | `polytabloid`, `polytabSubrep`, `garnirRelation`, `garnirSubmodule_eq_ker_polytabloidMap`, `polytabloidBasis`, `schurEndofunctor`, `schur_shortExact`, `weylEndofunctor` |
| [`DualGarnir.lean`](Papers/arxiv_2508_14788/DualGarnir.lean) | §4 (copolytabloids, unitriangularity, dual Garnir & dual snake relations) | `copolytabloid`, `copolytabSubrep`, `copolytabloid_nonzero_with_repeated_col`, `copolytabloid_unitriangular`, `linearIndependent_copolytabloid_ssyt`, `dualGarnirCoeff`, `dualGarnirRel`, `dualSnakeRel` |
| [`DualGarnirExamples.lean`](Papers/arxiv_2508_14788/DualGarnirExamples.lean) | Example 4.6, Remark 4.7 | `example_dualGarnirRel_eq`, `example_wedgeMap_dualGarnirRel`, `example_naive_leftCoset_nonzero` |
| [`DualGarnirKernel.lean`](Papers/arxiv_2508_14788/DualGarnirKernel.lean) | Proposition 5.2 (`∧(GЯ) = 0`) | `wedgeMap_dualGarnirRel_eq_zero`, `dualGarnirSubmodule_le_ker_wedgeMap`, `dualSnakeSubmodule_le_ker_wedgeMap` |
| [`Straightening.lean`](Papers/arxiv_2508_14788/Straightening.lean) | Lemmas 5.3 & 5.4 (dual snake ordered expansion and straightening) | `dualGarnirCoeff_snake_eq_one`, `dualSnakeRel_ordered_expansion`, `exists_dualSnake_straightening`, `span_ssyt_sup_dualSnake_eq_top` |
| [`WeylDuality.lean`](Papers/arxiv_2508_14788/WeylDuality.lean) | Theorem 6.1, Remark 6.2 (`Δ^λ V ≅ copolytab^λ(V)`) | `polytabloidDualInj`, `weylToExtPower`, `weylToExtPower_rowTabloidDual_eq_copolytabloid`, `weylEndofunctorEquivCopolytab`, `copolytabloid_not_dual_to_polytabloidBasis` |
| [`MainResults.lean`](Papers/arxiv_2508_14788/MainResults.lean) | Propositions 5.5 & 5.7, Theorems 1.2 & 1.3, `GL_2(ℤ)` witness | `copolytabloidBasis`, `dualGarnirSubmodule_eq_ker_wedgeMap`, `dualGarnirSubrep`, `lowerSymQuotDualGarnirEquivCopolytab`, `copolytabloid_shortExact`, `copolytabloids_obey_dual_garnir`, `constructions_work`, `gl2_weyl_twoOne_nonvacuous` |
| [`../arxiv_2508_14788.lean`](Papers/arxiv_2508_14788/) | Top-level export umbrella | Re-exports all 10 modules |

## Source & Attribution

- **Title**: *An explicit construction of the Weyl module as a quotient of symmetric tensors by dual Garnir relations*
- **Author(s)**: Eoghan McDowell
- **Copyright**: Copyright © 2025 Eoghan McDowell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.14788v1 (`arXiv:2508.14788v1`); arXiv math.RT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Lemma 5.1(iii) (`lemma:coset_rep_expressions`, `eq:expand_product_of_commuting_subgroups`, `dual_Garnir_relations-arXiv.tex:1230-1246`, `arXiv:2508.14788`)**:
   - **Original statement**: For any group $\Gamma$ and subgroups $I, J, L \leq \Gamma$ such that $I$ and $J$ commute elementwise and are disjoint ($I \cap J = \{1\}$), the lemma asserts the coset-representative identity
     $$(L \cap (I \times J)) \backslash (I \times J) = ((L \cap I) \backslash I)((L \cap J) \backslash J).$$
   - **Discrepancy**: Assuming only that $I$ and $J$ commute elementwise and satisfy $I \cap J = \{1\}$, the identity does not hold for diagonal subgroups $L$ of $I \times J$ (where $L \cap (I \cdot J)$ is strictly larger than $(L \cap I) \cdot (L \cap J)$).
   - **Counterexample**: Formalized in [`cosetRep_commuting_prod_counterexample`](Papers/arxiv_2508_14788/CosetReps.lean) inside `Equiv.Perm (Fin 4)` with $I = \langle (0\ 1) \rangle$, $J = \langle (2\ 3) \rangle$, and $L = \langle (0\ 1)(2\ 3) \rangle$. Here $I$ and $J$ commute and $I \cap J = \{1\}$, while $L \cap I = L \cap J = \{1\}$ so any product of right transversals for $L \cap I$ in $I$ and $L \cap J$ in $J$ has cardinality $4$, whereas $L \cap (I \cdot J) = L$ has index $2$ in $I \cdot J$; hence the product set cannot be a right transversal of $L \cap (I \cdot J)$ in $I \cdot J$.
   - **Repair**: Adding the splitting condition $\forall x \in I,\, \forall y \in J,\, x y \in L \to x \in L \land y \in L$ (equivalently $L \cap (I \cdot J) = (L \cap I) \cdot (L \cap J)$) is both necessary ([`split_of_isRightTransversalIn_commuting_prod`](Papers/arxiv_2508_14788/CosetReps.lean)) and sufficient ([`isRightTransversalIn_commuting_prod`](Papers/arxiv_2508_14788/CosetReps.lean), [`sum_rightTransversal_eq_commuting_prod`](Papers/arxiv_2508_14788/CosetReps.lean)). In the paper's application inside the proof of Proposition 5.2 (`prop:row_Garnir_relations_evaluate_to_zero`), this splitting condition holds automatically because $L = \mathrm{stab}(t \cdot \tau)$ is a tableau stabilizer and the commuting subgroups $I = \mathrm{R}_C$ and $J = \mathrm{R}_Z$ act on disjoint sets of boxes $C = A \sqcup B$ and $Z = [\lambda] \setminus C$ (proved in [`stab_inf_prod_rowPermsIn_eq`](Papers/arxiv_2508_14788/Tableaux.lean) and applied in [`DualGarnirKernel.lean`](Papers/arxiv_2508_14788/DualGarnirKernel.lean)).
