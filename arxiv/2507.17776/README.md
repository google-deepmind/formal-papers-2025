# Axiomatizing Rumsfeld Ignorance (`arXiv:2507.17776v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *Axiomatizing Rumsfeld Ignorance*
- **Author(s)**: Jie Fan
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2507.17776 (`arXiv:2507.17776v1`); DOI: https://doi.org/10.1007/s10992-023-09725-4; Journal of Philosophical Logic 53(1), 79-97, February 2024
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Foundations

This directory contains a complete, `sorry`-free Lean 4 formalization of `arXiv:2507.17776v1`
(`Axiomatizing_Rumsfeld_Ignorance.tex`), strictly isolated inside
`namespace Papers.arxiv_2507_17776`. Every compiled definition, proposition, remark, lemma, and
theorem in Sections 2–5 of the paper is formalized over universe-polymorphic propositional-variable
and state-space types using Mathlib's `SetRel`, `PaperLib.Logic.Modal.Contingency`, and
`PaperLib.Logic.Propositional.Basic`.

## Mathematical Overview

1. **Syntax, Single-Relation Semantics, and Bi-Relational Semantics**:
   The modal language $\mathbf{IRI}$ (`IRIFormula`) extends propositional logic with first-order
   ignorance whether ($\mathit{I}\varphi$) and Rumsfeld ignorance ($\mathit{I}^R\varphi$), embedding
   the first-order ignorance / contingency fragment $\mathcal{L}(\mathit{I})$ (`ContingencyFormula`)
   via `toIRIFormula`. Over single-relation Kripke frames $(W, R)$, Rumsfeld ignorance collapses into
   $\mathcal{L}(\mathit{I})$ via Yanjing Wang's equivalence
   $\models \mathit{I}^R\varphi \leftrightarrow \mathit{I}\varphi \land (\mathit{I}\mathit{I}\varphi \lor \mathit{I}(\varphi \to \mathit{I}\varphi))$.
   Under Fan's bi-semantics on bi-models $(W, R, R^\bullet, V)$, $\Delta$-bisimulation invariance
   shows that $\mathit{I}^R$ is undefinable in $\mathcal{L}(\mathit{I})$ over proper bi-frames
   ($R \subseteq R^\bullet$), reverse-proper bi-frames ($R^\bullet \subseteq R$), and their
   reflexive subclasses.
2. **Minimal Logic $\mathbb{IRIK}$ and $<^S_d$-Completeness**:
   The infinitary Hilbert system $\mathbb{IRIK}$ (`IRIFormula.IRIKDerivable`, `IRIFormula.IRIKProves`),
   equipped with the interaction axiom $\mathrm{MIX}$ and rule $\mathrm{R\text{-}MIX}$, is sound
   and strongly complete with respect to the class of all proper bi-frames. Because
   $\mathit{I}\varphi$ is not a syntactic subformula of $\mathit{I}^R\varphi$, the canonical Truth
   Lemma is proved by well-founded induction along the lexicographic
   $(\text{$\mathit{I}^R$-depth}, \text{size})$ strict order $<^S_d$ (`IRIFormula.LtDepthSize`).
3. **Serial and Reflexive ($\mathbb{IRIT}$) Extensions**:
   Applying Humberstone's endpoint reflexivization (`SetRel.reflexivizeEndpoints`) to the canonical
   relation $R^c$ while keeping the reflexive canonical relation $R^{\bullet c}$ intact establishes
   strong completeness of $\mathbb{IRIK}$ over serial proper bi-frames (even though seriality itself
   is undefinable in $\mathbf{IRI}$). Extending $\mathbb{IRIK}$ with axiom $(\mathrm{I\text{-}T})$
   ($\varphi \land \mathit{I}(\varphi \lor \psi) \to \mathit{I}\varphi$) yields $\mathbb{IRIT}$,
   whose reflexive-closure canonical model $\mathcal{M}^{\mathbf{T}}$ proves soundness and strong
   completeness over reflexive proper bi-frames.
4. **Applications to Kit Fine's Modal Ignorance Principles**:
   First-order plus second-order ignorance provably entails Rumsfeld ignorance in $\mathbb{IRIK}$,
   and second-order ignorance alone entails Rumsfeld ignorance in
   $\mathbb{IRIK} + \mathrm{wI\text{-}4}$, whereas the converse $\mathit{I}^R\varphi \to
   \mathit{I}\mathit{I}\varphi$ fails even over $\mathbf{S4}$ proper bi-frames. Augmenting
   $\mathbf{IRI}$ with the $R^\bullet$-necessity ("knowing that") operator $\Box$ (`IRIBoxFormula`)
   establishes the $\mathbf{S4}$ proper bi-frame unboxability of Rumsfeld ignorance
   ($\neg\Box\mathit{I}^R\varphi$), second-order ignorance ($\neg\Box\mathit{I}\mathit{I}\varphi$),
   and finite Boolean combinations of first- and second-order ignorances, higher-order ignorance
   collapse $\mathit{I}^m\varphi \leftrightarrow \mathit{I}^n\varphi$ ($m, n > 1$), and
   undefinability of $\Box$ in $\mathbf{IRI}$ over $\mathbf{S4}$ proper bi-frames.

## Section-to-Module Mapping

All paper-specific declarations live inside `namespace Papers.arxiv_2507_17776`.

| Paper section (`Axiomatizing_Rumsfeld_Ignorance.tex`) | Lean module | Main results |
|:--- |:--- |:--- |
| Section 2 (Definitions 1, 2, 5) | `Papers/arxiv_2507_17776/Defs.lean` | `rumsfeldIgnorant`, `IRIFormula`, `toIRIFormula`, bi-relational and single-relation satisfaction, validity, and consequence |
| Section 2 (Propositions 3, 4, 6, 8, 9; Remark 7) | `Papers/arxiv_2507_17776/Definability.lean` | Single-relation definability (`rumsIgnDef`), bi-frame validities and countermodels, and $\Delta$-bisimulation undefinability over (reflexive) proper and reverse-proper bi-frames |
| Section 3 (Definitions 10, 12–14, 16; Propositions 11, 15, 17; Lemmas 18–19; Theorem 20) | `Papers/arxiv_2507_17776/MinimalLogic.lean` | Minimal system $\mathbb{IRIK}$, soundness, well-founded $<^S_d$-order, Lindenbaum's Lemma, canonical proper bi-model, Truth Lemma, and strong completeness |
| Section 4 (Theorem 21 & Footnote 12; Proposition 22; Definition 23; Lemma 24; Theorem 25) | `Papers/arxiv_2507_17776/Extensions.lean` | Serial proper bi-frame strong completeness, undefinability of seriality, reflexive system $\mathbb{IRIT}$, canonical model $\mathcal{M}^{\mathbf{T}}$, and reflexive proper bi-frame strong completeness |
| Section 5 (Propositions 26–32; Line 1013 Remark & Footnotes 13–14) | `Papers/arxiv_2507_17776/Applications.lean` | Derivations in $\mathbb{IRIK}$ and $\mathbb{IRIK}+\mathrm{wI\text{-}4}$, $\mathbf{S4}$ countermodel to $\mathit{I}^R\varphi \to \mathit{I}\mathit{I}\varphi$, `IRIBoxFormula`, $\mathbf{S4}$ unboxability theorems, $\Box$-undefinability, and higher-order ignorance collapse |
| Umbrella export | `Papers/arxiv_2507_17776.lean` | Re-exports all modules of `Papers/arxiv_2507_17776/` |
