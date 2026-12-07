# Many-Valued Modal Logic (`arXiv:2501.00489`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Amir Karniel and Michael Kaminski, *"Many-Valued Modal Logic"*, EPTCS 415 (2024), pp. 121–137 (`arXiv:2501.00489`, DOI `10.4204/EPTCS.415.13`), from the compiled LaTeX source `11.tex` (up to `\end{document}`). All formalized results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

## Formalization Notes

None. See `## Formalization Notes`.

## Source & Attribution

- **Title**: *Many-Valued Modal Logic*
- **Author(s)**: Amir Karniel, Michael Kaminski
- **Copyright**: Copyright © 2024 Amir Karniel, Michael Kaminski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.00489 (`arXiv:2501.00489v1`); DOI: https://doi.org/10.4204/EPTCS.415.13; EPTCS 415, 2024, pp. 121-137
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Highlights

All paper-specific definitions, lemmas, theorems, and local instances live inside `namespace Papers.arxiv_2501_00489`. The formalization covers Sections 2–7 of `11.tex` (Definitions, Examples, Lemmas, Theorems, Corollaries, and Remarks 1–33):

- **Arbitrary finite linear truth-value sets and connective signatures**: $\mathbf{V}$ is modeled as `[LinearOrder V] [Fintype V] [BoundedOrder V]`, with propositional connectives given by an arbitrary signature `PropSignature V` of finite-arity truth tables (specialization to `Fin n` for `n ≥ 2` and three-valued Łukasiewicz signatures included as concrete benchmarks).
- **Kripke semantics & Gentzen labelled sequent calculus (`mv-K`)**: Kripke models (`[Nonempty World]`), totalized finite `sInf`/`sSup` semantics for $\Box$ and $\Diamond$, labelled sequents $\Gamma \rightarrow \Delta$, cut and resolution mutual derivability, derived `multiShift` and generalized `superMultiShift` rules, all worked examples, and soundness (`Derivable.sound`).
- **Canonical model & strong completeness without countability assumptions**: Infinite-antecedent derivability, Lindenbaum-style Zorn extensions, canonical models $M_{Ax,Th}$, and a Truth Lemma proved via Tychonoff compactness on finite discrete truth-value sets, establishing strong completeness (`mvkDerivable_iff_semanticallyEntails_ulift`) for arbitrary (possibly uncountable) variable sets and signatures.
- **Modal extensions (`mv-D`, `mv-T`, `mv-K4`, `mv-S4`, `mv-B`, `mv-S5`)**: Extension axioms (25)–(33), canonical frame properties, and strong completeness (`logicDerivable_iff_semanticallyEntailsIn_ulift`).
- **Filtrations & finite model property**: Subformula filtrations preserving model classes with explicit world bound $|\mathbf{V}|^{|\Phi|}$ (`card_filtrationWorld_le`) and the finite model property (`hasFiniteModelProperty`).
- **Strong decidability (`ComputablePred`)**: Prefix-token `Primcodable` encodings of formulas and sequents, linear proof-trace RE semi-decision procedures, variable-support coincidence (`kripkeModel_eval_eq_of_eq_on_varsList`) supporting infinite primcodable variable types, finite Kripke countermodel RE semi-decision procedures, and Post's theorem yielding `ComputablePred` strong decidability (`computablePred_logicDerivable_listSequent`, `computablePred_semanticallyEntailsIn_listSequent`).
- **De Morgan duality via negation**: Uniqueness of the order-reversing involution `orderDualNeg`, `mv-K` derivability characterization of the duality sequents (`duality_derivable_iff_neg_eq`), redundancy of rule `(mvk2)`, and inter-derivability of paired extension axioms.
- **Embedding `mvIL` into `mv-S4`**: Preordered monotonic Kripke models (`IntuitionisticModel`), hereditary monotonicity (`IntuitionisticModel.eval_mono`), Gödel box translation (`boxTranslate`), semantic embedding (`intuitionisticEntails_iff_semanticallyEntailsIn_mvs4`), `ComputablePred` strong decidability (`computablePred_intuitionisticEntails_listPropSequent`), and monotonic-connective optimization (`boxTranslateMod`, `computablePred_intuitionisticEntails_of_monotone`).

## Module Structure & Source Mapping

| Module | Source Sections & Items (`11.tex`) | Key Declarations |
|:--- |:--- |:--- |
| [Papers/arxiv_2501_00489.lean](Papers/arxiv_2501_00489/) | Umbrella re-export | Public imports of all 11 submodules |
| [Syntax.lean](Papers/arxiv_2501_00489/Syntax.lean) | Sec. 2 (Def. 1 `\label{d: x}`), Sec. 5 (Footnote 11), Sec. 7 | `finInf`, `finSup`, `PropSignature`, `Formula`, `PropFormula`, `subformulaClosure`, `crossSet`, `Sequent` |
| [SyntaxSemantics.lean](Papers/arxiv_2501_00489/SyntaxSemantics.lean) | Sec. 2, Sec. 4 (Defs. 17–18 `\label{d: serial-eucledian}`), Sec. 5 | `KripkeModel`, `KripkeModel.eval`, `SemanticallyEntails`, `LogicKind`, `KripkeModel.InClass`, `SemanticallyEntailsIn` |
| [ProofSystem.lean](Papers/arxiv_2501_00489/ProofSystem.lean) | Sec. 2 (eqs. 3–14, Exs. 2–5, Thm. 6 `\label{t: main}` soundness), Sec. 4 (eqs. 25–33, Def. 20 `\label{d: extensions}`, Thm. 21 soundness) | `Derivable`, `MVKDerivable`, `derivable_iff_derivableNoCut`, `Derivable.multiShift`, `Derivable.superMultiShift`, `example1_box_le_dia`–`example4_lukasiewicz3_modal_k`, `Derivable.sound`, `LogicDerivable`, `LogicDerivable.sound` |
| [CanonicalModel.lean](Papers/arxiv_2501_00489/CanonicalModel.lean) | Sec. 2 (Thm. 6 completeness), Sec. 3 (Footnote 7 `\label{f: equivalent}`, Lems. 7–8, Thm. 9, Lem. 10, Cor. 11), Sec. 4 (Defs. 12–13, Lems. 14–15, Cor. 16, Thms. 19, 21) | `InfDerivable`, `IsConsistentSet`, `IsConsistentTheory`, `exists_isMaximalUnprovable`, `canonicalModel`, `canonicalModel_truth`, `mvkDerivable_iff_semanticallyEntails_ulift`, `canonicalModel_inClass`, `logicDerivable_iff_semanticallyEntailsIn_ulift` |
| [Filtration.lean](Papers/arxiv_2501_00489/Filtration.lean) | Sec. 5 (Thm. 22 `\label{t: filtration}`, Def. 23 `\label{d: fmp}`, Thm. 24 `\label{t: fmp}`) | `filtrationSetoid`, `FiltrationWorld`, `filtrationModel`, `filtration_inClass`, `filtration_eval_eq`, `card_filtrationWorld_le`, `HasFiniteModelProperty`, `hasFiniteModelProperty` |
| [Duality.lean](Papers/arxiv_2501_00489/Duality.lean) | Sec. 6 (eqs. 34–37, Ex. 26 `\label{e: neg}`, Rem. 27 `\label{r: reversal}`, Thm. 28 `\label{t: negation}`, Rem. 29 `\label{r: redandant}`) | `orderDualNeg`, `eq_orderDualNeg_of_involutive_antitone`, `example23_neg_symm`, `duality_derivable_iff_neg_eq`, `DerivableNoMvk2`, `derivable_iff_derivableNoMvk2_of_duality₁`, `modelsTheory_extReflAxioms₁_iff_extReflAxioms₂` |
| [Intuitionistic.lean](Papers/arxiv_2501_00489/Intuitionistic.lean) | Sec. 7 (eq. 38, Def. 30 `\label{d: translation}`, Lem. 31 `\label{l: intuitionistic lemma}`, Thm. 32, Rem. 33 `\label{r: monotonic connective}`) | `PropSequent`, `IntuitionisticModel`, `IntuitionisticModel.eval_mono`, `PropFormula.boxTranslate`, `inducedIntuitionisticModel_eval_eq_boxTranslate`, `intuitionisticEntails_iff_semanticallyEntailsIn_mvs4`, `PropSignature.IsMonotoneConn`, `PropFormula.boxTranslateMod`, `intuitionisticEntails_iff_semanticallyEntailsIn_mvs4_mod` |
| [DecidabilityCoding.lean](Papers/arxiv_2501_00489/DecidabilityCoding.lean) | Sec. 2, Sec. 5 (Cor. 25), Sec. 7 (Def. 30, Rem. 33) | `ListSequent`, `ListPropSequent`, `FormulaToken`, `primcodableFormula`, `primcodablePropFormula` |
| [DecidabilityHelpers.lean](Papers/arxiv_2501_00489/DecidabilityHelpers.lean) | Secs. 2, 4, 5 | `evalTableList`, `rePred_exists_primcodable`, `listExtAxiom`, primitive-recursive list helpers |
| [DecidabilityProofs.lean](Papers/arxiv_2501_00489/DecidabilityProofs.lean) | Secs. 2, 4, 5 (Cor. 25) | `ProofStep`, `evalTrace`, `evalTrace_sound`, `evalTrace_complete`, `rePred_logicDerivable_listSequent` |
| [Decidability.lean](Papers/arxiv_2501_00489/Decidability.lean) | Sec. 5 (Cor. 25 `\label{c: decidability}`), Sec. 7 (strong decidability prose following Thm. 32; Rem. 33) | `kripkeModel_eval_eq_of_eq_on_varsList`, `FinKripkeWitness`, `checkCountermodel`, `rePred_not_logicDerivable_listSequent`, `computablePred_logicDerivable_listSequent`, `computablePred_semanticallyEntailsIn_listSequent`, `computablePred_intuitionisticEntails_listPropSequent`, `computablePred_intuitionisticEntails_of_monotone` |
