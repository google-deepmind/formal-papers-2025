# Counting Answer Sets of Disjunctive Answer Set Programs (`arXiv:2507.11655`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, characterizations, counting theorems,
polynomial-time subtractive reduction, and running example from Mohimenul Kabir, Supratik
Chakraborty, and Kuldeep S Meel, *Counting Answer Sets of Disjunctive Answer Set Programs*
(`arXiv:2507.11655`). Every mathematical result (Propositions 1–2, Lemmas 1–4, Theorem 1,
Lee–Lifschitz Clark completion soundness, Fages' theorem for tight disjunctive programs, the
strong subtractive reduction, and Example 1 / Appendix A) is proved without `sorry` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The empirical solver
benchmarks and runtime plots in Section 5 and Appendix C (`main.tex` L714–880, L1031–1108)
evaluate external software systems and are outside mathematical proof scope.

## Source & Attribution

- **Title**: *Counting Answer Sets of Disjunctive Answer Set Programs*
- **Author(s)**: Mohimenul Kabir, Supratik Chakraborty, Kuldeep S Meel
- **Copyright**: Copyright © 2025 Mohimenul Kabir, Supratik Chakraborty, Kuldeep S Meel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.11655 (`arXiv:2507.11655v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

All declarations live in `namespace Papers.arxiv_2507_11655` and are re-exported by
`Papers/arxiv_2507_11655.lean`.

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Propositional formulas, CNF, unit propagation `φ|_{τ}`, `#φ`, `#∃ X φ` (Sec. 2, L237–291) | `unitPropagateUnder`, `eval_unitPropagateUnder`, `satisfiable_unitPropagateUnder_iff`, `propModelCount`, `projectedModelCount`, `projectedModelSet` | `Defs.lean` |
| Disjunctive ASP rules, Gelfond–Lifschitz reduct `P^M`, answer sets `AS(P)` (Sec. 2, L293–330) | `Rule`, `Program`, `Program.atoms`, `Program.IsDisjunctive`, `Program.IsModel`, `Program.reduct`, `Program.IsAnswerSet`, `Program.answerSets` | `Defs.lean` |
| Clark completion `Comp(P)` & soundness (Sec. 2, L333–347) | `Program.clarkCompletion`, `Program.eval_clarkCompletion_tauOf_iff`, `Program.eval_clarkCompletion_of_isAnswerSet` | `Defs.lean`, `Justification.lean` |
| Positive dependency graph `DG(P)`, loops, loop atoms `LA(P)`, tightness (Sec. 2, L349–355) | `Program.depGraph`, `Program.IsLoop`, `Program.IsLoopAtom`, `Program.loopAtoms`, `Program.IsTight`, `Program.isLoopAtom_iff_transGen_self`, `Program.isLoopAtomBool_eq_true_iff`, `Program.isAnswerSet_iff_eval_clarkCompletion_of_isTight` | `Defs.lean`, `Justification.lean` |
| **Proposition 1** (`prop:justification_all_atoms`, Sec. 3.1, L462–465) | `Program.proposition_justification_all_atoms`, `Program.satisfiable_allAtomCheckCNF_iff` | `Justification.lean` |
| **Proposition 2** (`prop:justification_loop_atoms`, Sec. 3.1, L492–498) | `Program.proposition_justification_loop_atoms`, `Program.satisfiable_loopAtomCheckCNF_iff` | `Justification.lean` |
| **Lemma 1** (`lemma:cyclic_atom_suffices`, Sec. 3.1, L517–522; App. B, L946–980) | `Program.lemma_cyclic_atom_suffices` | `Justification.lean` |
| Copy operation `Copy(P)` & **Lemma 2** (`lemma:copy_reduct_are_equal`, Sec. 3.2, L525–567; App. B, L982–1028) | `Program.copyCNF`, `Program.copyCNF_eq_nil_of_isTight`, `Program.lemma_copy_reduct_are_equal_part1`, `Program.lemma_copy_reduct_are_equal_part2`, `Program.lemma_copy_reduct_are_equal` | `Defs.lean`, `Justification.lean`, `CopyCharacterization.lean` |
| **Lemma 3** (`prop:definition`, Sec. 3.2, L571–575) | `Program.lemma_alternative_answer_set_def` | `CopyCharacterization.lean` |
| Overcount `φ₁`, surplus `φ₂`, & **Lemma 4** (`lemma:counting`, Sec. 4, L638–674) | `Program.phi1`, `Program.phi2`, `Program.projectionSet`, `Program.lemma_surplus_counting` | `Defs.lean`, `Counting.lean` |
| **Theorem 1** (`theorem:counting`, Sec. 4, L676–687) | `Program.theorem_answer_set_counting`, `Program.theorem_answer_set_counting_add`, `theorem_phi1_computableInPolyTime`, `theorem_phi2_computableInPolyTime`, `theorem_counting_full` | `Counting.lean`, `PolyTime.lean` |
| Strong Subtractive Reduction (Sec. 2, L367–376; Sec. 4, L690–693) | `IsSubtractiveReduction`, `Program.projectedModelSet_phi2_subset_phi1Lifted`, `theorem_subtractive_reduction` | `Counting.lean`, `PolyTime.lean` |
| **Example 1** & Appendix A continuations (Sec. 2, L356–365; App. A, L896–941) | `ExampleAtom`, `exampleProgram`, `exampleProgram_loopAtoms`, `exampleM1_isAnswerSet`, `exampleM1_copyCheckCNF_unsat`, `exampleM2_not_isAnswerSet`, `exampleM2_copyCheckCNF_sat`, `exampleProgram_counts`, `main_theorems_nonvacuous` | `Examples.lean` |

## Upstream Dependencies

- **Mathlib**: `Digraph` (`Mathlib.Combinatorics.Digraph.Basic`), `Relation.TransGen` /
  `Relation.ReflTransGen` (`Mathlib.Logic.Relation`), `Finset.powerset` and cardinality lemmas.
- **Cslib**: `Cslib.Logic.PL.Proposition` (`Cslib.Logics.Propositional.Defs`).
- **CslibFrontier**:
  - `Cslib.Logic.PL.Proposition.eval` (`CslibFrontier.Logics.Propositional.Semantics`),
  - `Cslib.Logic.PL.Literal`, `Clause`, `CNF`, `CNF.eval`, `CNF.Satisfiable`, `CNF.relabel`
    (`CslibFrontier.Logics.Propositional.CNF`),
  - `CNF.restrictBy` (`CslibFrontier.Logics.Propositional.CNF.Restrict`),
  - `CNF.unitPropagateWithTrail`, `CNF.eval_unitPropagate_iff`
    (`CslibFrontier.Logics.Propositional.CNF.UnitPropagation`),
  - `Cslib.Complexity.selectDistinct` (`CslibFrontier.Foundations.Data.List.SelectDistinct`),
  - `Turing.MultiTapeTM.ComputableInPolyTime`, `encList`, `encPair`, `encSum`, `encOption`,
    `encBool`, and `CNF.computableInPolyTime_relabel`
    (`CslibFrontier.Computability.Machines.Turing.MultiTape.*`,
    `CslibFrontier.Logics.Propositional.CNF.PolyTime`).

## Modeling Conventions

- **Unit propagation with retained unit clauses**: Section 2 (`main.tex` L267–283) defines
  `φ|_{τ}` so that forced unit literals remain present as unit clauses `{ℓ} ∈ φ|_{τ}`.
  Accordingly, `unitPropagateUnder φ τ` computes `(trail, rem) := (φ.restrictBy τ).unitPropagateWithTrail`
  via `CslibFrontier` and returns `(trail.map fun l => [l]) ++ rem`, preserving exact semantic
  equivalence with `φ.restrictBy τ` (`eval_unitPropagateUnder`).
- **Loops and self-loops**: Following Fages' tightness criterion and Example 1 (`main.tex`
  L352–365), paths in `Program.IsLoop` are nonempty directed paths (`Relation.TransGen`), so
  `x ∈ LA(P)` holds iff `x` lies on a nonempty directed cycle in `DG(P)`
  (`Program.isLoopAtom_iff_transGen_self`), including length-1 self-loops `a ← a`.
- **Lemma 1 proof structure**: While the paper's proof sketch in Appendix B invokes the converse of
  Proposition 2, `Program.lemma_cyclic_atom_suffices` proves the exact statement directly by taking
  a sink strongly connected component of `M \ M'` in `DG(P)` and removing its intersection with
  `M \ M'`, which is nonempty, contained in `M ∩ LA(P)`, and yields a reduct model keeping all
  non-loop atoms of `M`.
- **Polynomial-time computability**: Theorem 1's polynomial-time claim (`main.tex` L678–679) is
  proved directly for multi-tape Turing machines (`Turing.MultiTapeTM.ComputableInPolyTime`) over
  any variable encoding `encV : V ↪ List Bool`, using Polish prefix serialization (`encProposition`)
  for `Cslib.Logic.PL.Proposition` and bounded-length transitive-closure iteration for `LA(P)`.
