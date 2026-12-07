# Semantic Incompleteness of Liberman et al. (2020)'s Hilbert-style System for Term-modal Logic K with Equality and Non-rigid Terms

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Takahiro Sawasaki's paper showing that the Hilbert-style proof system $\mathsf{H}\mathbf{K}$ proposed in Liberman, Achen, and Rendsvig (2020) for two-sorted constant-domain normal term-modal logic $\mathbf{K}$ with equality and non-rigid terms is semantically incomplete over the class of all frames.

## Formalization Notes

Source version: `arXiv:2501.00486` (`Paper07-FinalVersion.tex`; EPTCS 415, 2024, pp. 66–76, DOI: `10.4204/EPTCS.415.9`).

### 1. Implicit Base-Sort Agreement $\mathtt{t}(x) = \mathtt{t}(c)$ in Axiom Schema $\exists\mathsf{Id}$

- **Source location**: Section 2, Table 1 (`table:logicK`, `Paper07-FinalVersion.tex`, line 249) and Section 3, Theorem 1 (`thm:soundness`, proof line 457) of `arXiv:2501.00486`.
- **Observation**: In Section 2, Definition 1 (`def:sig-type`, line 143) assigns the equality symbol $=$ the argument sort sequence $\langle \mathtt{agt\_or\_obj}, \mathtt{agt\_or\_obj} \rangle$, and Definition 3 (`def:language`, line 168) permits $P(t_1, \dots, t_n)$ whenever $\mathtt{t}(t_i) \preccurlyeq \tau_i$. Consequently, for any variable $x \in \mathtt{Var}$ and constant $c \in \mathtt{Cn}$, the formula $c = c \to \exists x (x = c)$ is syntactically well-formed even when $\mathtt{t}(x) \neq \mathtt{t}(c)$ (just as cross-sort inequalities $x \neq y$ are well-formed in $\mathsf{DD}$ on line 250). Unlike $\mathsf{UE}$ and $\mathsf{PS}$—whose variable sort-matching is supplied by the paper's explicit standing convention on substitutions $\varphi(s/x)$ (line 174)—and unlike $\mathsf{DD}$, which writes the side condition `if` $\mathtt{t}(x) \neq \mathtt{t}(y)$ on line 250, Table 1 line 249 states $\exists\mathsf{Id}$ as $c = c \to \exists x (x = c)$ without writing $\mathtt{t}(x) = \mathtt{t}(c)$. In the proof of Theorem 1 (`thm:soundness`, line 457), the soundness argument forms the updated valuation $v[x \mapsto J(c, w, J(=, w))]$, which by Definition 6 (`def:valuation`, line 205) requires $J(c, w, J(=, w)) \in D_{\mathtt{t}(x)}$; since $J(c, w, J(=, w)) \in D_{\mathtt{t}(c)}$ and the base-sort domains $D_{\mathtt{agt}}$ and $D_{\mathtt{obj}}$ are non-empty and disjoint (Definition 4, line 184), $c = c \to \exists x (x = c)$ is false at every world and valuation in both standard TML models and non-standard models whenever $\mathtt{t}(x) \neq \mathtt{t}(c)$.
- **Lean counterexamples on genuine carriers**:
  - Standard TML models (`Papers/arxiv_2501_00486/Semantics.lean`): `Papers.arxiv_2501_00486.Model.not_satisfies_eid_of_varSort_ne`, `Papers.arxiv_2501_00486.not_isValid_eid_of_varSort_ne`, and the concrete inhabited signature witness `Papers.arxiv_2501_00486.exists_canonical_eid_counterexample`.
  - Non-standard models (`Papers/arxiv_2501_00486/Incompleteness.lean`): `Papers.arxiv_2501_00486.NonStandardModel.not_satisfies_eid_of_varSort_ne`, `Papers.arxiv_2501_00486.not_isNonStandardValid_eid_of_varSort_ne`, and `Papers.arxiv_2501_00486.exists_canonical_nonStandard_eid_counterexample`.
- **Formalized statement**: `Papers.arxiv_2501_00486.Provable.eid` includes the intended sort-matching hypothesis `hsort : S.varSort x = S.constSort c`, under which Theorem 1 (`Provable.isNonStandardValid`), standard TML soundness (`Provable.isValid`), Theorem 2 (`not_provable_eqImpRelImpRel`), and Corollary 1 (`exists_isValid_and_not_provable`, `exists_isValid_and_not_provable_of_const_rel`) all hold unconditionally.

## Source & Attribution

- **Title**: *Semantic Incompleteness of Liberman et al. (2020)'s Hilbert-style System for Term-modal Logic K with Equality and Non-rigid Terms*
- **Author(s)**: Takahiro Sawasaki
- **Copyright**: Copyright © 2024 Takahiro Sawasaki (`© T. Sawasaki`, retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.00486 (`arXiv:2501.00486v1`); DOI: https://doi.org/10.4204/EPTCS.415.9; *Electronic Proceedings in Theoretical Computer Science* (EPTCS) 415, 2024, pp. 66–76 (Non-Classical Logics: Theory and Applications, NCL'24).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2501_00486/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All definitions, examples, propositions, theorems, and corollaries of `arXiv:2501.00486` (`Paper07-FinalVersion.tex`, Sections 2–3) are formalized completely and unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized theorems or conditional hypotheses. All paper-specific declarations reside inside `namespace Papers.arxiv_2501_00486`.

## Mathematical Architecture & Source Correspondence

| Source item (`arXiv:2501.00486`) | Module | Principal Lean declarations |
|:--- |:--- |:--- |
| Section 2, Definition 1 (`def:sig-type`): Sorts $\mathtt{TYPE}$, subtyping $\preccurlyeq$, two-sorted signatures | `Syntax.lean` | `SortType`, `SortType.IsBase`, `Signature`, `canonicalSignature` |
| Section 2, Definition 2 (`def:term`): Well-typed terms, sort assignment, variables, length, substitution | `Syntax.lean` | `Term`, `Term.sort`, `Term.vars`, `Term.length`, `Term.subst` |
| Section 2, Definition 3 (`def:language`): Formulas, derived connectives, free/bound variables, substitution | `Syntax.lean` | `Formula`, `Formula.eqTerm`, `Formula.neTerm`, `Formula.imp`, `Formula.ex`, `Formula.freeVars`, `Formula.boundVars`, `Formula.subst`, `Formula.eqImpRelImpRel` |
| Section 2, Table 1 (`table:logicK`): Propositional tautologies and skeleton equivalence | `Syntax.lean` | `Formula.evalProp`, `Formula.IsPropTautology`, `PropForm`, `Formula.isPropTautology_iff_exists_propForm` |
| Section 2, Definitions 4–8 (`def:frame`, `def:model`, `def:valuation`, `def:satisfaction`, `def:validity`) & Remark 1 | `Semantics.lean` | `Frame`, `Valuation`, `Model`, `Model.evalTerm`, `Model.Satisfies`, `Model.satisfies_all_iff_xVariant`, `Formula.IsValid` |
| Section 2, Table 1 (`table:logicK`): Hilbert-style system $\mathsf{H}\mathbf{K}$ and standard TML soundness | `Semantics.lean` | `Provable`, `Provable.isValid` |
| Section 3, Proposition 1 (`prop:validity-of-unprovable-formula`): TML validity of $x = c \to (P(x) \to P(c))$ | `Semantics.lean` | `Formula.isValid_eqImpRelImpRel` |
| Section 3, Definitions 9–10 (`def:col-model`, `def:col-satisfaction`): Non-standard models, satisfaction, and validity | `Incompleteness.lean` | `Frame.RelExtension`, `NonStandardModel`, `NonStandardModel.evalTerm`, `NonStandardModel.Satisfies`, `Formula.IsNonStandardValid`, `Model.toNonStandardModel` |
| Section 3, Example 1 (`ex:lewis`): Relation-context-dependent denotation of a constant | `Incompleteness.lean` | `lewisSignature`, `lewisModel`, `lewisModel_denotation_ne`, `lewisNonMemberModel`, `lewisNonMemberModel_not_satisfies_sl` |
| Section 3, Proposition 2 (`prop:invalidity-of-unprovable-formula`): Invalidity of $x = c \to (P(x) \to P(c))$ in non-standard semantics | `Incompleteness.lean` | `Formula.not_isNonStandardValid_eqImpRelImpRel`, `Formula.isNonStandardValid_eqImpRelImpRel_of_varSort_ne` |
| Section 3, Proposition 3 (`prop:valuation`): Variable substitution lemma for terms in non-standard models | `Incompleteness.lean` | `NonStandardModel.evalTerm_substVar` |
| Section 3, Proposition 4 (`prop:forall`): Variable substitution lemma for formulas in non-standard models | `Incompleteness.lean` | `NonStandardModel.satisfies_substVar` |
| Section 3, Theorem 1 (`thm:soundness`): Soundness of $\mathsf{H}\mathbf{K}$ with respect to non-standard semantics | `Incompleteness.lean` | `Provable.isNonStandardValid` |
| Section 3, Theorem 2 (`thm:unprovability`): Unprovability of $x = c \to (P(x) \to P(c))$ in $\mathsf{H}\mathbf{K}$ | `Incompleteness.lean` | `not_provable_eqImpRelImpRel` |
| Section 3, Corollary 1 (`cor:semantic-incompleteness`): Semantic incompleteness of $\mathsf{H}\mathbf{K}$ | `Incompleteness.lean` | `exists_isValid_and_not_provable`, `exists_isValid_and_not_provable_of_const_rel` |
