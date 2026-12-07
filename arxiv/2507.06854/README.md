# Proof-Theoretic Functional Completeness for the Connexive Logic `C` (`arXiv:2507.06854v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Proof-Theoretic Functional Completeness for the Connexive Logic C*
- **Author(s)**: Sara Ayhan, Hrafn Valtýr Oddsson
- **Copyright**: Copyright © 2025 Sara Ayhan, Hrafn Valtýr Oddsson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.06854 (`arXiv:2507.06854v1`); DOI: https://doi.org/10.1007/s11225-025-10200-1; Studia Logica (Published Online: 08 July 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, calculi, theorems, lemmas, and examples of Sara Ayhan and Hrafn Valtýr Oddsson's *"Proof-Theoretic Functional Completeness for the Connexive Logic `C`"* (`arXiv:2507.06854v1`) in Lean 4 with zero `sorry`s.

## Module Overview & Source Correspondence

| Source Section | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 2 (natural deduction & semantics) | [ConnexiveLogic.lean](Papers/arxiv_2507_06854/ConnexiveLogic.lean) | `CFormula`, `NCDeriv`, `CVal`, `NCDeriv.sound`, `IsConnexiveLogic`, `nc_isConnexive`, `nc_contradiction_1`, `nc_contradiction_2`, `nc_paraconsistent`, `nc_nonTrivial` |
| Appendix (sequent calculus $\mathtt{G3C}$) | [G3C.lean](Papers/arxiv_2507_06854/G3C.lean) | `G3CDeriv`, `G3CProves`, `G3CDeriv.perm`, `G3CDeriv.weaken_cons`, `G3CProves.contract`, `G3CProves.weaken` |
| Section 2 & Appendix (cut elimination & equivalence with $\mathtt{NC}$) | [G3CCut.lean](Papers/arxiv_2507_06854/G3CCut.lean) | `G3CDeriv.id`, `G3CDeriv.cut`, `G3CProves.cut`, `G3CDeriv.sound`, `ncProves_iff_g3cProves`, `g3c_isConnexive` |
| Sections 3 & 5 (syntax & schemata) | [RExpr.lean](Papers/arxiv_2507_06854/RExpr.lean) | `Polarity`, `RExpr`, `RExpr.refute`, `RExpr.rDegree`, `RExpr.IsSequent`, `IsRSubformula`, `IsFormulaComponent`, `RExpr.exists_map_of_isFormulaComponent_mem_range`, `RExprCtx`, `FormulaCtx`, `RExprFormulaCtx`, `ConnectiveSchema`, `branchChoices`, `KutscheraLanguage`, `Formula`, `HasConnexiveBase`, `baseLanguage`, `WithBase`, `cFormulaEquivBaseFormula` |
| Sections 4–5 (calculus $\texttt{SC}_\infty$ & substitution theorems) | [HigherOrderCalculus.lean](Papers/arxiv_2507_06854/HigherOrderCalculus.lean) | `SCInfDerives`, `SCInfProves`, `SCInfProvesList`, `SCInfProves.weaken`, `SCInfProves.cut_list`, `StrictEntailsIn`, `StrictEquivIn`, `StrictEquiv`, `theorem_substitution`, `theorem_substitution2`, `theorem_substitution3`, `impRStar_iff`, `impL_iff`, `negImpRStar_iff`, `negImpL_iff`, `strictEquiv_imp`, `strictEquiv_neg` |
| Section 6 (functional completeness) | [FunctionalCompleteness.lean](Papers/arxiv_2507_06854/FunctionalCompleteness.lean) | `seqToFormula`, `rexprToFormula`, `branchFormula`, `schemaDefiningFormula`, `connDefiningFormula`, `connDefiningFormula_isCFragment`, `theorem_substitution4`, `theorem_substitution5`, `theorem_substitution5_ctx`, `theorem_substitution5_rexprCtx` |
| Section 6 (star translation & conservative extension) | [SequentTranslation.lean](Papers/arxiv_2507_06854/SequentTranslation.lean) | `CFormula.subst`, `formulaStar`, `rexprStar`, `strictEquiv_formulaStar`, `strictEquiv_rexprStar`, `lemma_scInf_iff_g3c`, `theorem_scInf_iff_g3c_cFormula`, `theorem_scInf_iff_g3c_cFragment`, `higherOrderLanguage`, `higherOrderCondOr`, `higherOrderCondOr_strictEquiv`, `higherOrderCondOr_scInf_iff_g3c` |
| Top-level umbrella | [arxiv-2507.06854.lean](Papers/arxiv_2507_06854/) | Re-exports all seven modules under `Papers.arxiv_2507_06854` |

## Highlights of the Formalization

1. **Connexive Logic `C`, Cut Elimination, and Calculus Equivalence**: Formalizes Wansing's natural deduction system $\mathtt{NC}$ and four-valued support semantics, proves soundness, verifies Aristotle's theses (`AT`, `AT'`), Boethius' theses (`BT`, `BT'`), non-symmetry of implication, provable contradictions (`(A ∧ ~A) → A` and `~((A ∧ ~A) → A)`), and non-triviality, gives a constructive proof of cut elimination in $\mathtt{G3C}$, and establishes $\vdash_{\mathtt{NC}} \Gamma \Rightarrow A \iff \vdash_{\mathtt{G3C}} \Gamma \Rightarrow A$.
2. **Bilateral Higher-Order Calculus $\texttt{SC}_\infty$**: Models $R$-expressions of arbitrary $R$-degree with involutive meta-refutation `--S = S`, connexive introduction/elimination rules $RI^+, LI^+, RI^-, LI^-$ for higher-order sequents and their refutations, and generalized von Kutschera schemata (I)–(IV) parameterized by `ConnectiveSchema n`. Proves full structural admissibility and the three congruence theorems (`theorem_substitution`, `theorem_substitution2`, `theorem_substitution3`) for strict equivalence $\Leftrightarrow^s$.
3. **Proof-Theoretic Functional Completeness & Conservative Extension**: Defines the formula translation $S \mapsto \overline{S}$ and proves $\vdash \overline{S} \Leftrightarrow^s S$ (`theorem_substitution4`) and $\vdash F(A_1, \dots, A_n) \Leftrightarrow^s \mathrm{def}(F)(A_1, \dots, A_n)$ (`theorem_substitution5`) together with arbitrary context replacement. Defines the recursive star translation $(\cdot)^*$ and proves $\vdash_{\texttt{SC}_\infty} \Delta \Rightarrow S \iff \vdash_{\mathtt{G3C}} \Delta^* \Rightarrow S^*$ (`lemma_scInf_iff_g3c`) and conservative extension on the $\{{\sim}, \wedge, \vee, \rightarrow\}$-fragment (`theorem_scInf_iff_g3c_cFragment`), instantiated on a concrete ternary higher-order connective `higherOrderCondOr`.

## Formalization Notes

None.
