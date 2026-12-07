# The Disjunction-Free Fragment of $\mathbf{D}_2$ is Three-Valued (`arXiv:2501.00501v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- In Section 5.2 (negation-conditional fragment of $\mathcal{L}$ without conjunction), `(Ax8)` ($\sim\sim A \leftrightarrow_d A$, originally abbreviated via $\land_d^r$) is represented directly by its two conjunction-free directional implications `ax8_left` ($\sim\sim A \to_d A$) and `ax8_right` ($A \to_d \sim\sim A$) alongside `(Ax10.1)`–`(Ax10.3)`.
- In proof text (Section 3, Lemma 17, Case 3, line 352; Section 4, Lemma 18, line 404; Section 5.1, line 501), minor typographical label/connective slips in intermediate display lines (`(Ax10)` cited where `(Ax9)` applies, and `and`/`or` transposed in truth-table prose) do not affect any theorem statement; the Lean proofs establish the exact stated lemmas directly from the truth tables and axiom schemas.

## Source & Attribution

- **Title**: *The Disjunction-Free Fragment of $\mathbf{D}_2$ is Three-Valued*
- **Author**: Hitoshi Omori (Graduate School of Information Sciences, Tohoku University, Sendai, Japan)
- **Copyright**: Copyright © 2024 H. Omori (retained from the source publication under the license below)
- **Source**: [https://arxiv.org/abs/2501.00501v1](https://arxiv.org/abs/2501.00501v1) (`arXiv:2501.00501v1`); published in A. Indrzejczak and M. Zawidzki (Eds.), *Non-Classical Logics. Theory and Applications (NCL'24)*, Electronic Proceedings in Theoretical Computer Science (EPTCS) 415, 2024, pp. 257–270, DOI: [10.4204/EPTCS.415.22](https://doi.org/10.4204/EPTCS.415.22)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work is licensed without warranties of any kind, as set forth in Section 5 of the CC BY 4.0 Legal Code ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2501_00501.lean` and `Papers/arxiv_2501_00501/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from the preprint `arXiv:2501.00501v1`, translating its definitions, lemmas, propositions, theorems, and proofs into machine-checked Lean 4 code. No endorsement by, or affiliation with, Hitoshi Omori or the editors/publishers of EPTCS is implied.

## Mathematical Scope

This directory provides a complete, `sorry`-free formalization of `arXiv:2501.00501v1` in namespace `Papers.arxiv_2501_00501` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no extra axioms or unproved assumptions. Every formalizable definition, proposition, lemma, theorem, corollary, and variation in Sections 2–5 is formalized across arbitrary universe-polymorphic propositional variable types `α : Type u` and arbitrary non-empty Kripke world types `W : Type v` (using Zorn's lemma for Schumm's maximal non-triviality extension so no countability restriction on `α` is needed):

1. **Core Disjunction-Free System $\mathbf{D}_2^-$ (Sections 2–4)**:
   - Language $\mathcal{L}_r^-$ (`Formula α`), Ciuciura's non-modal Kripke models (Definition 1: `D2Model`, `SemConsequenceD`), four-valued matrix semantics (Definition 3: `FourVal`, `SemConsequence4`) obtained from two-world Kripke models (Remark 4: `D2Model.ofFourVal`, `semConsequence4_of_semConsequenceD`), three-valued matrix semantics (Definition 5: `ThreeVal`, `SemConsequence3`), and the Hilbert system $\mathbf{D}_2^-$ (Definition 8: `D2Minus.IsAxiom`, `D2Minus.Provable`, sequence derivations `D2Minus.IsDerivation`, and Proposition 10: deduction theorem `D2Minus.provable_insert_iff`).
   - Three-valued soundness (Proposition 11: `D2Minus.Provable.semConsequence3`), Schumm's maximally non-trivial sets and Lindenbaum extension (Definition 12, Lemma 14: `D2Minus.IsMaxNonTrivial`, `D2Minus.exists_isMaxNonTrivial_superset`), implication characterization (Lemma 15: `D2Minus.IsMaxNonTrivial.provable_imp_iff`), canonical valuation characterization (Definition 16, Lemma 17: `D2Minus.IsMaxNonTrivial.eval3_canonVal_iff`), and strong three-valued completeness (Theorem 1: `D2Minus.provable_iff_semConsequence3`).
   - Four-to-three reduction (Lemma 18: `semConsequence3_of_semConsequence4`), Kripke soundness (`D2Minus.Provable.semConsequenceD`), and the main equivalences (Theorem 2: `semConsequence3_iff_semConsequenceD`, `semConsequence4_iff_semConsequenceD`; Corollary 19: `D2Minus.provable_iff_semConsequenceD`), alongside paraconsistency (`not_semConsequenceD_explosion`).
2. **Variants of Discussive Connectives (Sections 5.1–5.3)**:
   - Left discussive conjunction $\land_d^l$ in $\mathcal{L}_l^-$ with `(Ax9')` (`LeftD2Minus.semConsequence3_iff_semConsequenceD`, `LeftD2Minus.provable_iff_semConsequenceD`).
   - The negation-conditional fragment of $\mathcal{L}$ axiomatized without conjunction via `(Ax10.1)`–`(Ax10.3)` and directional double-negation laws (`NegImp.semConsequence3_iff_semConsequenceD`, `NegImp.provable_iff_semConsequenceD`).
   - Perzanowski–Ciuciura discussive negation $\sim_d$ with Ciuciura's double-negation lemma (Lemma 20: `DiscussiveNeg.IsMaxNonTrivial.provable_neg_neg_iff`) and the full four-way equivalence (`DiscussiveNeg.semConsequence3_iff_semConsequenceD`, `DiscussiveNeg.provable_iff_semConsequenceD`).
3. **Three-Valued Disjunction Expansion $\mathbf{D}_2^+$ (Section 5.4)**:
   - Expansion of $\mathbf{D}_2^-$ to $\mathcal{L}_r$ by `(Ax13)`–`(Ax16)` (`D2Plus.Provable`), disjunction primality on maximally non-trivial sets (Lemma 21: `D2Plus.IsMaxNonTrivial.provable_or_iff`), strong completeness for $\models_3^+$ (`D2Plus.provable_iff_semConsequence3`), conservativity over $\mathbf{D}_2^-$ (`D2Plus.provable_toPlus_iff`), and mutual incomparability of $\mathbf{D}_2$ and $\mathbf{D}_2^+$ (`D2Plus.incomparable_d2_d2Plus`).
4. **Belnap–Dunn Logics and Routley Star Semantics (Section 5.5)**:
   - Four-valued Belnap–Dunn semantics (Definition 22: `BelnapVal`, `EntailsETL`, `EntailsFDE`, `EntailsNFL`), Routley star models (Definition 23: `RoutleyModel`) with global (`EntailsRoutleyForall`), pointed (`EntailsRoutleyPoint`), and existential (`EntailsRoutleyExists`) consequence relations (Definition 24), and the three equivalences (Theorem 3: `entailsRoutleyForall_iff_entailsETL`, `entailsRoutleyPoint_iff_entailsFDE`, `entailsRoutleyExists_iff_entailsNFL`, `routley_iff_belnapDunn`) together with pairwise separation witnesses.

## Module Map

| Paper section | Lean module | Key declarations |
|:--- |:--- |:--- |
| §2 Semantics and proof theory | `Papers/arxiv_2501_00501/Defs.lean` | `Formula`, `D2Model`, `SemConsequenceD`, `FourVal`, `SemConsequence4`, `ThreeVal`, `SemConsequence3`, `D2Minus.IsAxiom`, `D2Minus.Provable`, `D2Minus.IsDerivation`, `D2Minus.provable_insert_iff` |
| §3 Soundness & completeness; §4 Main result | `Papers/arxiv_2501_00501/Completeness.lean` | `D2Minus.IsMaxNonTrivial`, `D2Minus.exists_isMaxNonTrivial_superset`, `D2Minus.IsMaxNonTrivial.eval3_canonVal_iff`, `D2Minus.provable_iff_semConsequence3`, `semConsequence3_of_semConsequence4`, `semConsequence3_iff_semConsequenceD`, `D2Minus.provable_iff_semConsequenceD` |
| §5.1 Language $\mathcal{L}_l^-$; §5.2 Language $\mathcal{L}$ | `Papers/arxiv_2501_00501/Variants.lean` | `LeftD2Minus.semConsequence3_iff_semConsequenceD`, `LeftD2Minus.provable_iff_semConsequenceD`, `NegImp.Provable.neg_imp_iff`, `NegImp.semConsequence3_iff_semConsequenceD`, `NegImp.provable_iff_semConsequenceD` |
| §5.3 Discussive negation | `Papers/arxiv_2501_00501/DiscussiveNegation.lean` | `FourVal.negD`, `ThreeVal.negD`, `DiscussiveNeg.IsMaxNonTrivial.provable_neg_neg_iff`, `DiscussiveNeg.semConsequence3_iff_semConsequenceD`, `DiscussiveNeg.provable_iff_semConsequenceD` |
| §5.4 Disjunction ($\mathbf{D}_2^+$) | `Papers/arxiv_2501_00501/Disjunction.lean` | `FormulaPlus`, `ThreeVal.or`, `D2Plus.Provable`, `D2Plus.IsMaxNonTrivial.provable_or_iff`, `D2Plus.provable_iff_semConsequence3`, `D2Plus.provable_toPlus_iff`, `D2Plus.incomparable_d2_d2Plus` |
| §5.5 Belnap–Dunn & Routley semantics | `Papers/arxiv_2501_00501/RoutleyFDE.lean` | `FDE.BelnapVal`, `FDE.RoutleyModel`, `FDE.entailsRoutleyForall_iff_entailsETL`, `FDE.entailsRoutleyPoint_iff_entailsFDE`, `FDE.entailsRoutleyExists_iff_entailsNFL`, `FDE.routley_iff_belnapDunn` |
| Umbrella | `Papers/arxiv_2501_00501.lean` | Re-exports all six modules above |
